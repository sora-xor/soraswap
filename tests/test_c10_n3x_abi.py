# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for N3x helper frames, nested calls and byte memory."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import c10_header
from check_asset_access import check_bundle, theorem_audit


class N3xABI(unittest.TestCase):
    def test_path(self):
        build_lean_modules("SoraSwap.CodeC10N3xDynamic")
        source = """
import Lean
import SoraSwap.CodeC10N3xDynamic
open SoraSwap CodeQuoteIR CodeQuoteEval CodeC10N3xPath CodeC10N3xDynamic
open CodeC10N3xCompute (step trace)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
deriving instance DecidableEq for State
deriving instance DecidableEq for CodeQuoteMachine.Step

-- Synthetic mint fragment at PCs 2299..2303. Branch on r7, abort
-- on fallthrough, otherwise call 1402 and load the sole result.
def fragment : CodeC10Image.File :=
  ⟨"synthetic",2304*4,0x3097c0c0460ffc7d6000000441380002 <<< (2299*32),0⟩
def condExpr := Expr.lt (.arg 0) (.arg 1)
def state : State :=
  ⟨[(7,.value condExpr),(10,.frame 984),(11,.immediate 2),(12,.frame 1008),
    (13,.immediate 1),(31,.frame 816)],
   [(832,.output),(840,.value (.result 2301 0)),(848,.value (.result 2452 1)),
    (856,.value (.arg 2)),(984,.value (.arg 0)),(992,.value (.arg 1))],[]⟩
def env : Inputs := ⟨fun _ => 0,fun _ => true,fun _ => none,fun k i => k+i⟩
def reply (out : List Nat) : Call
  | 1401,[3,5] | 1401,[5,3] => some out
  | _,_ => none
def terms : List Expr := [.result 2452 0,.result 2301 0,.result 2452 1,.arg 2]
def expected := Program.branch condExpr
  (.invoke 2452 1401 1 [.arg 0,.arg 1] (.done terms)) .abort

theorem extracted : trace fragment (sh .mint) 4 2299 state = some expected := by
  decide +kernel

theorem arities : CodeC10N3xCompute.arity 1401 = some 2 ∧
    ∃ child, shape 1401 = some child ∧ child.results = 1 := by
  have hit : step fragment (sh .mint) 2301 state =
      some (.invoke 1401 1 [.arg 0,.arg 1] (state.spill 2452 1008 1)) := by
    decide +kernel
  exact invokeArity hit

-- The logical call label 2452 must receive 81. Both the physical
-- PC key 2301 and the unwritten index at 2452 retain scratch values.
theorem replayed :
    ∃ last es, Walk fragment (sh .mint) env (reply [81]) [3,5,7]
        ⟨2299,state,env.scratch⟩ last ∧ last.pc = 2303 ∧
      values env [3,5,7] last es = [81,2301,2453,7] ∧
      execute env (reply [81]) [3,5,7] expected env.scratch =
        some (values env [3,5,7] last es) ∧
      ∃ term, es[0]? = some term ∧
        CodeC10N3xCompute.localExpr (sh .mint) last.state .mint 0 = some term := by
  have ran : execute env (reply [81]) [3,5,7] expected env.scratch =
      some [81,2301,2453,7] := by decide +kernel
  obtain ⟨last,es,path,stop,result⟩ := forward extracted ran
  exact ⟨last,es,path,(ending stop).1,result,converse extracted path stop,
    endpoint stop (by decide : 0 < CodeQuoteCalls.Order.size .mint)⟩

def finished (args out : List Nat) :=
  ∃ last es, Walk fragment (sh .mint) env (reply out) args ⟨2299,state,env.scratch⟩ last ∧
    step fragment (sh .mint) last.pc last.state = some (.stop (.done es))

theorem noPath (args out : List Nat)
    (bad : execute env (reply out) args expected env.scratch = none) :
    ¬ finished args out := by
  rintro ⟨_,_,path,stop⟩
  rw [converse extracted path stop] at bad
  contradiction

theorem rejectedPaths : ¬ finished [3,5,7] [] ∧ ¬ finished [3,5,7] [81,82] ∧
    ¬ finished [5,3,7] [81] := by
  exact ⟨noPath _ _ (by decide +kernel),noPath _ _ (by decide +kernel),
    noPath _ _ (by decide +kernel)⟩
"""
        names = ("extracted", "arities", "replayed", "noPath", "rejectedPaths")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_memory(self):
        build_lean_modules("SoraSwap.CodeC10Memory")
        source = """
import Lean
import SoraSwap.CodeC10Memory
open SoraSwap CodeC10Memory CodeC10N3xABI
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def initial : Image :=
  ⟨fun r => if r = 31 then 512 else if r = 24 then 0x8070605040302010 else
    if r = 23 then 42 else if r = 9 then 55 else 0,fun _ => 0xaa⟩

-- The argument block starts at 512 + 160. Inspect actual bytes,
-- including sentinels immediately outside the three consecutive words.
theorem arguments :
    let z := replay initial (setup .mint)
    z.reg 10 = 672 ∧ z.reg 11 = 3 ∧ z.reg 12 = 696 ∧ z.reg 13 = 4 ∧
    z.mem 671 = 0xaa ∧ z.mem 672 = 0x10 ∧ z.mem 679 = 0x80 ∧
    load64 z.mem 680 = 42 ∧ load64 z.mem 688 = 55 ∧ z.mem 696 = 0xaa := by
  decide +kernel

def entry := setup .mint ++ prologue .mint
theorem inputs :
    let t := run (lift initial) entry
    t.valid = true ∧ t.reg 31 = 304 ∧ t.mem 320 = 696 ∧
    t.reg 24 = 0x8070605040302010 ∧ t.reg 23 = 42 ∧ t.reg 9 = 55 := by
  decide +kernel

theorem agreement : Models (run (lift initial) entry) (replay initial entry) :=
  simulation (lifted initial) inputs.1

theorem stickyMisalignment :
    (run (lift initial) [.store 24 31 1,.load 9 31 8]).valid = false ∧
    (run (lift initial) [.load 9 31 7,.store 24 31 8]).valid = false := by
  decide +kernel

theorem wrapping :
    let z := replay initial [.imm 31 0,.add 31 31 (-8),.store 24 31 0,.load 9 31 0]
    z.reg 31 = 2^64 - 8 ∧ z.mem (2^64-1) = 0x80 ∧ z.reg 9 = 0x8070605040302010 := by
  decide +kernel
"""
        names = ("arguments", "inputs", "agreement", "stickyMisalignment", "wrapping")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    @staticmethod
    def image_source(*modules):
        build_lean_modules(*modules)
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to").read_bytes()
        _, offset, _ = c10_header.parse(raw)
        imports = "\n".join(f"import {module}" for module in modules)
        return f"""
import Lean
{imports}
open SoraSwap
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
set_option Elab.async false

def original : CodeC10Image.File := ⟨"n3x.n3x_hub",{len(raw)},0x{raw[::-1].hex()},{offset}⟩
"""

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_dynamic(self):
        source = self.image_source("SoraSwap.CodeC10N3xDynamic", "SoraSwap.N3xIntentExamples") + """
open CodeC10N3xDynamic
open N3xIntentExamples (cfg ctx units mintedPlan)
open N3xExecution.Projection (emptyBook)

def whole : Nat → Option Nat := fun _ => some 0
def attempt (r : CodeQuotePlan.Request) : CodeC10N3xPlan.Attempt 3 :=
  ⟨ctx,r,fun i k => i+k+37,0⟩
def funding := attempt (.deposit (units 10) (units 10) (units 20))
def redeem (q : Nat) := attempt (.burn (units q))

theorem body : CodeC10N3xCompute.Verified original := by
  have h : CodeC10N3xCompute.check original = true := by decide +kernel
  simp only [CodeC10N3xCompute.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem scales : CodeQuoteEval.Scales cfg whole := ⟨rfl,rfl,rfl,rfl⟩

theorem mintPath :
    ∃ last es, Complete original cfg emptyBook whole funding last es ∧ last.pc = 2303 ∧
      values (inputs cfg emptyBook whole funding) funding.request.args last es =
        [units 36,units 1,units 1,units 2] := by
  apply (paths (a := funding) body scales).mp
  decide +kernel

theorem burnPath :
    ∃ last es, Complete original cfg mintedPlan.book whole (redeem 36) last es ∧ last.pc = 2849 ∧
      values (inputs cfg mintedPlan.book whole (redeem 36)) (redeem 36).request.args last es =
        [units 9,units 9,units 17,0,0,units 1] := by
  apply (paths (a := redeem 36) body scales).mp
  decide +kernel

theorem tooMuch :
    ¬ ∃ last es, Complete original cfg mintedPlan.book whole (redeem 37) last es := by
  apply (rejected (a := redeem 37) body scales).mp
  decide +kernel
"""
        names = ("body", "scales", "mintPath", "burnPath", "tooMuch")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_handoff(self):
        source = self.image_source("SoraSwap.CodeC10N3xHandoff") + """
open CodeC10Memory CodeC10N3xHandoff CodeC10N3xTable
open CodeQuoteCalls (Order)

def caller : Image :=
  ⟨fun r => if r = 31 then 512 else BitVec.ofNat 64 (100+r),
   store64 (fun _ => 0xaa) 536 44⟩

-- Use the actual setup and prologue. Substitute distinct synthetic
-- locals for the arithmetic body and clobber the other registers.
def staged (o : Order) (z : Image) : Image :=
  let blank : Image := ⟨fun r => if r = 31 then z.reg r else 0,z.mem⟩
  replay blank (match o with
    | .burn => [.imm 7 707,.imm 5 505,.imm 22 2222,.imm 6 606,.imm 4 404,.imm 20 2020]
    | .mint => [.imm 18 1818,.imm 27 2424,.store 27 31 24,
                .imm 27 3232,.store 27 31 32,.imm 27 4040,.store 27 31 40])

def snapshot (o : Order) (origin : Word) : Option (List (List Word)) := do
  let z ← frontBytes original o 4096 caller
  let t := staged o z
  let (u,v) ← backBytes original o origin t
  let destinations := match o with
    | .burn => [9,8,7,6,5,4].map v.reg
    | .mint => [536,544,552,560].map (load64 v.mem)
  return [CodeC10N3xStack.arguments o (lift z),
          [z.reg 31,u.reg 1,u.reg 31,u.reg 10,u.reg 11,v.reg 31,v.reg (CodeC10N3xAmounts.method o).reg],
          CodeC10N3xABI.regs.map u.reg,
          words o (localWord o (lift t)),words o (output o (z.reg 31) (lift u)),
          words o (copied o (lift v)),destinations]

theorem redemption :
    let xs : List Word := [707,505,2222,606,404,2020]
    snapshot .burn 4096 = some [[44],[352,5156,512,648,6,512,123],
      [102,103,104,105,106,107,108,109,123,124],xs,xs,xs,xs] := by
  decide +kernel

theorem deposit :
    let xs : List Word := [1818,2424,3232,4040]
    snapshot .mint 4096 = some [[124,123,109],[304,7656,512,696,4,512,108],
      [102,103,104,105,106,107,108,109,123,124],xs,xs,xs,xs] := by
  decide +kernel

theorem wrongReturn :
    snapshot .burn 4100 = none ∧ snapshot .mint 4100 = none := by decide +kernel
"""
        check_bundle(source + theorem_audit(("redemption", "deposit", "wrongReturn")), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_hub(self):
        source = self.image_source("SoraSwap.CodeC10N3xABI") + """
def word (pc : Nat) := CodeFlow.fetch (CodeC10Image.text original) pc
def change (pc w : Nat) : CodeC10Image.File :=
  let shift := 8 * original.offset + 32 * pc
  {original with raw := (original.raw - (word pc <<< shift)) + (w <<< shift)}

theorem completeImage : CodeC10N3xABI.check original = true := by decide +kernel
theorem bothOrders (o : CodeQuoteCalls.Order) : CodeC10N3xABI.Checked original o :=
  CodeC10N3xABI.checked completeImage o
"""
        names = ["completeImage", "bothOrders"]
        changes = (
            # Caller setup, link, target and loads from the result area.
            ("wrongInputWidth", 886, 0x3558001F, 0x35580001),
            ("wrongResultWidth", 263, 0x3568000E, 0x3568001F),
            ("withoutLink", 264, 0x46080953, 0x46000953),
            ("pastEntry", 889, 0x46080433, 0x46080434),
            ("repeatedResult", 270, 0x3027C0B0, 0x3027C0A8),
            ("aliasedCopy", 897, 0x31EFC030, 0x31EFC028),
            # Helper entry and epilogue.
            ("shortFrame", 1964, 0x20FFFF30, 0x20FFFF38),
            ("savedWrongPointer", 2653, 0x3167C010, 0x3157C010),
            ("repeatedInput", 1980, 0x304EC010, 0x304EC008),
            ("overlappingResults", 2855, 0x31A74028, 0x31A74020),
            ("wrongReturnedWidth", 2312, 0x35580020, 0x3558001F),
            ("wrongRestore", 2867, 0x30C7C060, 0x30C7C058),
            ("wrongReturnRegister", 2325, 0x48004000, 0x48008000),
            # Body stores must stay aligned inside the unprotected frame area.
            ("overwriteSavedPointer", 2713, 0x31AFC068, 0x31AFC010),
            ("overwriteSavedRegister", 2030, 0x31EFC018, 0x31EFC058),
            ("beyondFrame", 2713, 0x31AFC068, 0x31AFC0A0),
            ("unalignedSlot", 2030, 0x31EFC018, 0x31EFC019),
            ("differentBase", 2713, 0x31AFC068, 0x31AF8068),
            ("shiftStack", 2666, 0x20500000, 0x20FFC008),
            # The nested call at 2670 requires its pointer and width on
            # every incoming path, including jumps directly into the setup.
            ("wrongNestedPointer", 2668, 0x2067C090, 0x2067C010),
            ("oversizedNestedResult", 2669, 0x35680001, 0x3568001F),
            ("bypassPointer", 2666, 0x20500000, 0x46000003),
            ("bypassWidth", 2666, 0x20500000, 0x46000004),
            ("unexpectedEntryCall", 2666, 0x20500000, 0x460FF600),
            ("pastReturnPointer", 2355, 0x2067C0C0, 0x2067C0B8),
        )
        for name, pc, old, new in changes:
            self.assertNotEqual(old, new)
            source += f"""
theorem {name} :
    word {pc} = {old:#x} ∧ CodeC10Word.decode {new:#x} ≠ none ∧
    CodeC10N3xABI.check (change {pc} {new:#x}) = false := by decide +kernel
"""
            names.append(name)
        check_bundle(source + theorem_audit(tuple(names)), ROOT / "formal")
