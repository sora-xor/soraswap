# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for bounded N3x quote replay, failed calls and table consumers."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules
import test_c10_n3x_abi

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


HEADER = """
import Lean
import SoraSwap.CodeC10N3xSettlement
import SoraSwap.N3xIntentExamples
open SoraSwap CodeC10Memory CodeC10N3xReplay CodeC10N3xSettlement
open CodeC10N3xRuntime (Host)
open CodeC10N3xDynamic (sh)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option Elab.async false
"""


def fragment():
    """Synthetic instructions at mint call and return PCs, independent of hub certification."""
    words = [0x20108000] * 2326  # ADDI r2,r2,0 pads the unused windows
    words[889] = 0x46080000 + (1964 - 889)
    for i in range(4):  # Copy four words from SP+184..208 to SP+24..48.
        words[890 + 2*i] = 0x30EFC000 + 184 + 8*i
        words[891 + 2*i] = 0x31EFC000 + 24 + 8*i
    words[1981] = 0x46000000 + (2299 - 1981)
    words[2299:2303] = [
        0x41380002, 0x60000004,  # Skip panic for nonzero r7.
        0x460FFC7D, 0x3097C0C0,  # Call PC 1402, then read its single reply into r18.
    ]
    words[2303:2309] = [
        0x3197C0B8, 0x20480001, 0x314FC0C0, 0x314FC0C8, 0x204A4001, 0x314FC0D0,
    ]  # Output r18, 1, 1 and 2.
    words[2325] = 0x48004000  # Return to r1.
    raw = "".join(f"{word:08x}" for word in reversed(words))
    return f'def fragment : CodeC10Image.File := ⟨"synthetic",2326*4,0x{raw},0⟩\n'


class N3xReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10N3xSettlement", "SoraSwap.N3xIntentExamples")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_compiled_history(self):
        source = test_c10_n3x_abi.N3xABI.image_source(
            "SoraSwap.CodeC10N3xHistory", "SoraSwap.N3xIntentExamples"
        ) + """
open CodeC10Memory (Image Word store64 ptr move)
open CodeC10N3xRuntime (Host)
open CodeC10N3xSettlement (observe)

-- Synthetic service responses exercise the real image's guards.
-- Each nested return word has a distinct marker, unrelated to pricing.
def init : Image :=
  ⟨fun r => if r = 31 then 1024 else BitVec.ofNat 64 r,
   store64 (fun _ => 0) 1048 48⟩

def host (fail : Nat) : Host where
  literal := fun k => BitVec.ofNat 64 k
  service := fun pc id z => move z 10 (if pc = fail then 0 else if id = 0x10036 then 4096 else 1)
  resume := fun pc dst z => do
    guard (pc ≠ fail)
    let out := z.reg 12
    let mem := store64 z.mem out (BitVec.ofNat 64 pc)
    if dst = 2580 then
      guard (z.reg 13 = 2)
      return {z with mem := store64 mem (ptr out 8) (BitVec.ofNat 64 (pc+1))}
    guard (z.reg 13 = 1)
    return {z with mem := mem}

def actual (fail : Nat) (o : CodeQuoteCalls.Order) :=
  observe (host fail) original o 2048 (fun v => some v.toNat) init

theorem mintSlots : actual 0 .mint = some [2301,2028,2043,2058] := by decide +kernel
theorem burnSlots : actual 0 .burn = some [2772,2809,2846,2773,2810,2847] := by decide +kernel
theorem failure : actual 2679 .burn = none ∧ actual 2081 .mint = none ∧
    actual 2846 .burn = none ∧ actual 2301 .mint = none := by decide +kernel

open N3xIntentExamples (cfg ctx units opening mintedPlan mintedLedger burnedPlan burnedLedger)
open N3xExecution.Projection (emptyBook)
open CodeC10N3xHistory (run Call)

-- Assign example quantities to the distinct reply markers. This tests
-- the consumer and ordering independently of the host's arithmetic.
def decode (v : Word) := match v.toNat with
  | 24 | 23 => some (units 10)
  | 9 => some (units 20)
  | 48 | 2301 => some (units 36)
  | 2028 | 2043 | 2847 => some (units 1)
  | 2058 => some (units 2)
  | 2772 | 2809 => some (units 9)
  | 2846 => some (units 17)
  | 2773 | 2810 => some 0
  | _ => none

def trade (fail : Nat) (req : N3xExecution.Projection.Input 3) : Call 3 :=
  ⟨⟨ctx,req,fun _ _ => 0,0⟩,host fail,2048,decode,init⟩
def mint := trade 0 (.deposit (units 10) (units 10) (units 20))
def redeem := trade 0 (.burn (units 36))
def denied := trade 2846 (.burn (units 36))

theorem inputs :
    CodeC10N3xHandoff.supplied (.deposit (units 10) (units 10) (units 20)) init decode ∧
    CodeC10N3xHandoff.supplied (.burn (units 36)) init decode := by
  constructor <;> rfl

theorem decoded :
    observe (host 0) original .mint 2048 decode init =
      some [units 36,units 1,units 1,units 2] ∧
    observe (host 0) original .burn 2048 decode init =
      some [units 9,units 9,units 17,0,0,units 1] ∧
    observe (host 2846) original .burn 2048 decode init = none := by decide +kernel

theorem history :
    run original cfg ⟨emptyBook,opening,0⟩ [mint,denied,redeem] =
      ⟨⟨burnedPlan.book,burnedLedger,0⟩,mintedPlan.ops ++ burnedPlan.ops,[true,false,true]⟩ := by
  simp only [run,CodeC10N3xHistory.apply,CodeC10N3xHistory.request,CodeC10N3xHistory.trade,
    CodeC10N3xSettlement.settle,trade,mint,redeem,denied,CodeQuotePlan.Request.order,
    decoded.1,decoded.2.1,decoded.2.2]
  rfl
"""
        names = ("mintSlots", "burnSlots", "failure", "inputs", "decoded", "history")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_replay(self):
        source = HEADER + fragment() + """
open N3xIntentExamples (cfg ctx units opening mintedPlan mintedLedger denyMint)
open N3xExecution.Projection (emptyBook)

def initial (flag : Word) : Image :=
  ⟨fun r => if r = 31 then 256 else if r = 7 then flag else 0,fun _ => 0xaa⟩
def host (reply : Option (List Word)) : Host :=
  ⟨fun _ => 0,fun _ _ z => z,fun pc dst z => do
    guard (pc = 2301 ∧ dst = 1402)
    let [v] ← reply | none
    return {z with mem := store64 z.mem (ptr (z.reg 31) 192) v}⟩
def good := host (some [36])
def bodyValue (fuel : Nat) :=
  (drive good fragment .mint fuel 2299 (initial 1)).map fun z => z.reg 18
def scaled (v : Word) := some (units v.toNat)
def invalid (v : Word) := if v = 2 then none else scaled v

-- One remaining unit of fuel is needed to recognize the return boundary.
theorem fuelLimit :
    (drive good fragment .mint 0 2303 (initial 1)).isNone = true ∧
    (drive good fragment .mint 1 2303 (initial 1)).isSome = true ∧
    bodyValue 3 = none ∧ bodyValue 4 = some 36 ∧ bodyValue 5 = some 36 := by
  decide +kernel

theorem propagation :
    (quote good fragment .mint 4096 (initial 0)).isNone = true ∧
    (quote (host none) fragment .mint 4096 (initial 1)).isNone = true ∧
    (quote (host (some [])) fragment .mint 4096 (initial 1)).isNone = true ∧
    (quote (host (some [36,37])) fragment .mint 4096 (initial 1)).isNone = true := by
  decide +kernel

-- Decoding the final slot can fail even after the byte machine returns.
theorem decodedMint :
    (quote good fragment .mint 4096 (initial 1)).isSome = true ∧
    observe good fragment .mint 4096 scaled (initial 1) =
      some [units 36,units 1,units 1,units 2] ∧
    observe good fragment .mint 4096 invalid (initial 1) = none := by decide +kernel

def attempt : CodeC10N3xPlan.Attempt 3 :=
  ⟨ctx,.deposit (units 10) (units 10) (units 20),fun _ _ => 0,0⟩
def post (a : CodeC10N3xPlan.Attempt 3) (decode : Word → Option Nat) :=
  settle good fragment cfg emptyBook opening a 4096 decode (initial 1)

theorem settlement :
    post attempt scaled = some (mintedPlan,mintedLedger) ∧
    post attempt invalid = none ∧ post {attempt with ctx := denyMint} scaled = none ∧
    post {attempt with ctx := {ctx with assetOps := false}} scaled = none ∧
    post {attempt with ctx := {ctx with actor := cfg.hub.vault}} scaled = none := by
  simp only [post,settle,attempt,CodeQuotePlan.Request.order,decodedMint.2.1,decodedMint.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
"""
        names = ("fuelLimit", "propagation", "decodedMint", "settlement")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_failure(self):
        source = HEADER + fragment() + """
open CodeC10N3xCompute (trace step)
open CodeC10N3xFailure (Failed dispatch failure)
open CodeC10N3xPath (Walk Node)
open CodeQuoteEval (Inputs Call execute)
open CodeC10Control (instruction)
open CodeC10Image (text)
deriving instance DecidableEq for CodeQuoteIR.State
deriving instance DecidableEq for CodeQuoteMachine.Step

def test := CodeQuoteIR.Expr.lt (.arg 0) (.arg 1)
def frame : CodeQuoteIR.State :=
  ⟨[(7,.value test),(10,.frame 984),(11,.immediate 2),(12,.frame 1008),
    (13,.immediate 1),(31,.frame 816)],
   [(832,.output),(840,.value (.num 1)),(848,.value (.num 1)),(856,.value (.num 2)),
    (984,.value (.arg 0)),(992,.value (.arg 1))],[]⟩
def env : Inputs := ⟨fun _ => 0,fun _ => true,fun _ => none,fun _ _ => 0⟩
def nested (out : Option (List Nat)) : Call
  | 1401,[3,5] => out
  | _,_ => none
def program := CodeQuoteIR.Program.branch test
  (.invoke 2452 1401 1 [.arg 0,.arg 1]
    (.done [.result 2452 0,.num 1,.num 1,.num 2])) .abort

theorem extracted : trace fragment (sh .mint) 4 2299 frame = some program := by
  decide +kernel

def stops (args : List Nat) (out : Option (List Nat)) :=
  ∃ p, Walk fragment (sh .mint) env (nested out) args ⟨2299,frame,env.scratch⟩ p ∧
    Failed fragment (sh .mint) env (nested out) args p ∧ p.pc ≠ 2303 ∧
    (instruction (text fragment) p.pc = .host 4 ∨ ∃ j, instruction (text fragment) p.pc = .call j)

theorem rejected {args : List Nat} {out : Option (List Nat)}
    (no : execute env (nested out) args program env.scratch = none) : stops args out := by
  obtain ⟨p,path,bad⟩ := failure extracted no
  exact ⟨p,path,bad,dispatch bad⟩

theorem failureCases :
    stops [5,3,7] (some [36]) ∧ stops [3,5,7] none ∧
    stops [3,5,7] (some []) ∧ stops [3,5,7] (some [36,37]) ∧
    execute env (nested (some [36])) [3,5,7] program env.scratch = some [36,1,1,2] := by
  exact ⟨rejected rfl,rejected rfl,rejected rfl,rejected rfl,rfl⟩

theorem badArity (vs : List Nat) (wrong : vs.length ≠ 1) :
    Failed fragment (sh .mint) env (nested (some vs)) [3,5,7] ⟨2301,frame,env.scratch⟩ := by
  have call : step fragment (sh .mint) 2301 frame =
      some (.invoke 1401 1 [.arg 0,.arg 1] (frame.spill 2452 1008 1)) := by decide +kernel
  refine .inr ⟨_,_,_,_,call,?_⟩
  rintro ⟨xs,h,width⟩
  change some vs = some xs at h
  exact wrong ((congrArg List.length (Option.some.inj h)).trans width)
"""
        names = ("extracted", "rejected", "failureCases", "badArity")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_readback(self):
        source = HEADER + """
def raw (w : Word) := some w.toNat
def burn (m : CodeC10Memory.Bytes) : Image := ⟨fun k => BitVec.ofNat 64 (10*k+1),m⟩

-- Redemption reads r9 down to r4 and ignores every byte of memory.
theorem descending (m : CodeC10Memory.Bytes) :
    readback .burn raw (burn m) = some [91,81,71,61,51,41] ∧
    readback .burn raw (burn m) ≠ some [41,51,61,71,81,91] ∧
    readback .burn (fun w => if w = 71 then none else raw w) (burn m) = none := by
  have ignore (decode : Word → Option Nat) :
      readback .burn decode (burn m) = readback .burn decode (burn (fun _ => 0)) := by
    simp only [readback,CodeC10N3xTable.copied,lift,burn]
  rw [ignore raw,ignore]
  decide +kernel

def slots (m : CodeC10Memory.Bytes) : Image :=
  ⟨fun _ => 256,
    store64 (store64 (store64 (store64 m 280 0x8877665544332211) 288 1) 296 2) 304 3⟩

-- Mint reads four consecutive little-endian words from SP+24, with
-- arbitrary memory before and after. Include a high-bit-set first word.
theorem consecutive (m : CodeC10Memory.Bytes) :
    readback .mint raw (slots m) = some [0x8877665544332211,1,2,3] := by
  have rep : Represents (load64 m) m := fun _ _ => rfl
  have a := store_preserves (a := 280) (v := 0x8877665544332211) rep (by decide)
  have b := store_preserves (a := 288) (v := 1) a (by decide)
  have c := store_preserves (a := 296) (v := 2) b (by decide)
  have d := store_preserves (a := 304) (v := 3) c (by decide)
  apply decoded rfl
  intro i lt
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    change i < 4 at lt
    omega
  simp only [CodeC10N3xTable.copied,lift,slots]
  rcases index with rfl|rfl|rfl|rfl <;> rw [d _ (by decide)] <;>
    simp +ground only [put,ptr] <;> rfl
"""
        check_bundle(source + theorem_audit(("descending", "consecutive")), ROOT / "formal")
