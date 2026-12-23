# SPDX-License-Identifier: Apache-2.0
"""N3x quote extraction, branch coverage and execution against the reference quotes."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeQuoteEval
open SoraSwap SoraSwap.CodeQuoteIR SoraSwap.CodeQuoteMachine
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
"""

EXECUTION = MODEL + """
open SoraSwap.CodeQuoteEval
open SoraSwap.N3xExecution.Projection (Config Context Book emptyBook quoteMint quoteAssets quoteRedeem)

-- Evaluate only the expected table here. Extraction from instructions is
-- checked independently. Four levels cover the longest public call chain.
def tableRun (e : Inputs) : Nat → Call
  | 0,_,_ => none
  | depth+1,pc,args => do
    let f ← shape pc
    guard (args.length = f.args)
    execute e (tableRun e depth) args (CodeQuoteTable.program pc) e.scratch

def cfg : Config 2 :=
  ⟨⟨⟨1,10,100,10,by decide⟩,1,2,3,4,0,fun _ => 0⟩,
    1,⟨5000,3000,2000,by decide⟩,1000,2500,by decide,by decide⟩

def available (missing : Nat) : Context 2 :=
  ⟨1,true,false,fun asset => asset != missing,fun _ _ => false⟩
def ready := available 0
def cold := { ready with initialized := false }

-- The first leg takes the default scale of 28. The other legs and token
-- have explicitly different scales. Nonzero scratch exposes stale reads.
def precision : Nat → Option Nat
  | 2 | 4 => some 27
  | 3 => some 26
  | _ => none

def env (ctx : Context 2) (s : Book) := context cfg ctx s precision (fun pc i => pc + i + 1)
example : Scales cfg precision := by constructor <;> decide +kernel

def full : Book :=
  ⟨⟨⟨4500,500,5000⟩,⟨2700,300,3000⟩,⟨1800,200,2000⟩,9000⟩,1000,0,0⟩
def skew : Book := { full with basket := ⟨⟨9000,0,9000⟩,⟨0,0,0⟩,⟨0,0,0⟩,9000⟩ }
def tolerant (bps : Nat) := { emptyBook with tolerance := bps }
def capped : Book :=
  ⟨⟨⟨N3x.cap,0,N3x.cap⟩,⟨0,0,0⟩,⟨0,0,0⟩,N3x.cap⟩,0,0,10000⟩

def mintCase (ctx : Context 2) (s : Book) (x y z : Nat) (expected : Option Nat) :=
  quoteMint cfg ctx s x y z == expected &&
  tableRun (env ctx s) 4 2664 [x,y,z] == expected.map (fun q => [q])

def burnCase (ctx : Context 2) (s : Book) (q : Nat) (expected : Option (Nat × Nat × Nat)) :=
  let total := expected.map fun (a,b,c) => a+b+c
  quoteAssets cfg ctx s q == expected && quoteRedeem cfg ctx s q == total &&
  tableRun (env ctx s) 4 2724 [q] == expected.map (fun (a,b,c) => [a,b,c]) &&
  tableRun (env ctx s) 4 2690 [q] == total.map (fun n => [n])
"""

# Copy the saved output pointer (r20) and return one value in a 48-byte frame.
RETURN = [0x200A1400, 0x200B0001, 0x201F1F30, 0x48000100]


def _extract(pc, words, malformed, changed):
    # Synthetic instruction bytes exercise the per-function test in
    # CodeQuoteTable.check. A valid but different program must also fail it.
    cases = [("good", {}, "expected")]
    cases.extend((key, edits, "none") for key, edits in malformed.items())
    cases.extend((key, edits, "changed") for key, edits in changed.items())
    lines = [f"def expected := some (CodeQuoteTable.program {pc})"]
    for name, edits, outcome in cases:
        stream = list(words)
        for index, word in edits.items():
            stream[index] = word
        raw = sum(word << (32 * i) for i, word in enumerate(stream))
        lines.append(f'def {name} : CodeImage.File := ⟨"sample",{4 * (pc + len(stream))},'
                     f'{raw:#x} <<< {32 * pc},0⟩')
        trace = f"extract {name} {pc}"
        claim = (f"{trace} ≠ none ∧ {trace} ≠ expected" if outcome == "changed"
                 else f"{trace} = {outcome}")
        lines.append(f"example : {claim} := by decide +kernel")
    check_bundle(MODEL + "\n".join(lines), ROOT / "formal")


class CodeQuotesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBasketEval")

    def test_initialization_guard_and_both_branches(self):
        words = [
            0x201F1FD0, 0x20140C00,
            0x340A0004, 0x60000050, 0x200B0A00,  # read HubInitialized
            0x340A0005, 0x62010036, 0x300A0A08,  # unpack integer payload
            0x340B0006, 0x6201010A, 0x400A0006,  # compare to 1 and abort on zero
            0x31140000, *RETURN, 0x60000004,
        ]
        _extract(26, words, {
            "wrongSchema": {5: 0x340A0003},
            "quantityAsZero": {8: 0x340B0014},
            "quantityEqual": {9: 0x6201014A},
            "sumAsCondition": {9: 0x62010105},
            "xorPayload": {9: 0x230A0A01},
            "headerAsValue": {7: 0x300A0A00},
            "badExit": {-1: 0x49000000},
            "writeOnFailure": {-1: 0x6000002C},
            "badFrame": {0: 0x201F1FD8, -3: 0x201F1F28},
        }, {
            "feeAsFlag": {2: 0x340A0032},
            "invertBranch": {10: 0x410A0006},
            "compareToZero": {8: 0x340B0037},
        })

    def test_fee_mode_divisor_and_argument_order(self):
        words = [
            0x201F1FD0, 0x20140C00, 0x20150A00,
            0x300A1508, 0x62010120, 0x200B0A00,  # rate converted to decimal
            0x300A1500, 0x340C0033, 0x300D1510,  # quantity, 10000, scale
            0x200E0002, 0x200F0000, 0x62010150,
            0x31140A00, *RETURN,
        ]
        _extract(1304, words, {
            "wrongDivisor": {7: 0x340C0035},
            "wrongRounding": {9: 0x200E0001},
            "wrongFlags": {10: 0x200F0001},
            "pastTable": {8: 0x300D1518},
            "badOutput": {12: 0x31140A08},
        }, {
            "rateAsScale": {8: 0x300D1508},
            "wrongRate": {3: 0x300A1510},
        })

    def test_public_mint_call_and_result(self):
        words = [
            0x201F1FB0, 0x311F0100, 0x311F0C20,  # save continuation and output
            0x30140A00, 0x311F1408, 0x30140A08, 0x311F1410, 0x30140A10, 0x311F1418,
            0x200A1F08, 0x200B0003, 0x200C1F28, 0x200D0004, 0x201F1F00,
            0x46010000 + (2038 - 2678) % 65536,  # three args and four results
            0x201F1F00, 0x30011F00, 0x30141F20, 0x300A1F28,
            0x31140A00, 0x200A1400, 0x200B0001, 0x201F1F50, 0x48000100,
        ]
        _extract(2664, words, {
            "missingArg": {10: 0x200B0002},
            "outsideFrame": {11: 0x200C1F38},
            "unaligned": {9: 0x200A1F09},
            "missingResult": {12: 0x200D0003},
            "shiftedStack": {13: 0x201F1FF8, 15: 0x201F1F08},
            "lostContinuation": {16: 0x30011F08},
            "unknownChild": {14: 0x46010001},
        }, {
            "duplicateAsset": {5: 0x30140A00},
            "feeInsteadOfNet": {18: 0x300A1F30},
        })

    def test_mint_target_fees_and_limits(self):
        check_bundle(EXECUTION + """
example : mintCase ready emptyBook 5000 3000 2000 (some 9000) = true := by decide +kernel
example : mintCase ready emptyBook 0 0 0 (some 0) = true := by decide +kernel
-- After fees the largest gap is 756000 on 9122 units. The first passing
-- tolerance is 83 bps. Minting floors those units to a multiple of ten.
example : mintCase ready (tolerant 82) 5013 3010 2100 none = true := by decide +kernel
example : mintCase ready (tolerant 83) 5013 3010 2100 (some 9120) = true := by decide +kernel
example : tableRun (env ready (tolerant 83)) 3 2038 [5013,3010,2100] =
    some [9120,501,300,200] := by decide +kernel
-- Off-target growth must preserve or improve the relative distance.
example : mintCase ready skew 0 3000 2000 (some 4500) = true := by decide +kernel
example : mintCase ready full 0 3000 2000 none = true := by decide +kernel
example : mintCase ready (tolerant 10000) (N3x.cap+1) 0 0 none = true := by decide +kernel
example : mintCase ready capped 1 0 0 none = true := by decide +kernel
example : mintCase ready (tolerant 10000) 5000 3001 2000 none = true := by decide +kernel
""", ROOT / "formal")

    def test_burn_rounding_and_bounds(self):
        check_bundle(EXECUTION + """
-- Round each gross leg to its tick, then floor its own fee to that tick.
example : burnCase ready full 3370 (some (1264,760,500)) = true := by decide +kernel
example : tableRun (env ready full) 3 2821 [3370] =
    some [1264,760,500,421,250,100] := by decide +kernel
example : burnCase ready full 9000 (some (3375,2030,1400)) = true := by decide +kernel
example : burnCase ready full 10 (some (4,0,0)) = true := by decide +kernel
example : burnCase ready full 3371 none = true := by decide +kernel
example : burnCase ready full 9010 none = true := by decide +kernel
example : burnCase ready full 0 none = true := by decide +kernel
example : burnCase ready emptyBook 10 none = true := by decide +kernel
""", ROOT / "formal")

    def test_readability_initialization_and_call_boundaries(self):
        check_bundle(EXECUTION + """
example : [cold,available 1,available 2,available 3,available 4].all (fun ctx =>
    mintCase ctx emptyBook 5000 3000 2000 none && burnCase ctx full 3370 none) =
    true := by decide +kernel
example : tableRun (env ready full) 3 2690 [3370] = none := by decide +kernel
example : tableRun (env ready full) 4 2690 [] = none := by decide +kernel
example : tableRun (env ready full) 4 2664 [5000,3000,2000,0] = none := by decide +kernel
-- Missing fees cannot be replaced by preexisting scratch values.
example : execute (env ready full) (fun _ _ => some [1264,760,500]) [3370]
    CodeQuoteTable.quoteAssets (env ready full).scratch = none := by decide +kernel
""", ROOT / "formal")

    def test_writer_receipts_and_admin_guards(self):
        check_bundle("import SoraSwap.CodeBasketEval\n" + EXECUTION + """
open SoraSwap.CodeBasketEval (Receipt method arguments extended guardCall)
open SoraSwap.N3xExecution.Projection (Input)
def approved := { ready with assetOps := true }
def vault := { approved with actor := 0 }

-- Execute table bodies with the same extracted shapes as the image gate.
def writer (ctx : Context 2) (s : Book) (k : Input 2) : Option (Receipt 2) :=
  let base := env ctx s
  let e := extended base cfg ctx s
  let child := fun pc args =>
    if pc = 63 ∨ pc = 100 then guardCall e args (CodeBasketTable.program pc)
    else tableRun base 3 pc args
  if ctx.assetOps then CodeBasketEval.execute e (arguments k) child
    (CodeBasketTable.program (method k).pc) e.scratch else none

example : writer approved emptyBook (.deposit 5000 3000 2000) =
    some ⟨[(27,4500),(28,2700),(29,1800),(30,500),(31,300),(32,200),(2,9000),(47,1000)],
      [⟨1,.transfer 1 0 5000⟩,⟨2,.transfer 1 0 3000⟩,⟨3,.transfer 1 0 2000⟩,
       ⟨4,.mint 1 9000⟩],9000⟩ := by rfl
-- Two zero legs disappear, the burn precedes the first payout.
example : writer approved full (.burn 10) =
    some ⟨[(27,4495),(28,2700),(29,1800),(30,501),(31,300),(32,200),(33,1),(2,8990)],
      [⟨4,.burn 1 10⟩,⟨1,.transfer 0 1 4⟩],4⟩ := by rfl
example : writer approved full (.claimFees 1) =
    some ⟨[(30,0),(31,0),(32,0)],
      [⟨1,.transfer 0 1 500⟩,⟨2,.transfer 0 1 300⟩,⟨3,.transfer 0 1 200⟩],1000⟩ := by rfl
example : writer approved full (.tolerance 10000) = some ⟨[(66,10000)],[],0⟩ := by rfl
example : writer approved full (.tolerance (-1)) = none := by rfl
example : writer approved full (.tolerance 10001) = none := by rfl
example : writer vault full (.tolerance 1) = none := by rfl
example : writer vault full (.claimFees 1) = none := by rfl
example : writer approved full (.claimFees 0) = none := by rfl
example : writer approved emptyBook (.claimFees 1) = none := by rfl
example : writer ready full (.burn 10) = none := by rfl
example : writer vault full (.burn 10) = none := by rfl
example : writer approved emptyBook (.deposit 0 0 0) = none := by rfl
""", ROOT / "formal")
