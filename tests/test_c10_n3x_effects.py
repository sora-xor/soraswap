# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for C10 N3x branch, frame and nested call correspondence."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules
import test_c10_n3x_abi

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


class N3xEffects(unittest.TestCase):
    def test_machine(self):
        build_lean_modules("SoraSwap.CodeC10N3xRuntime")
        source = """
import Lean
import SoraSwap.CodeC10N3xRuntime
open SoraSwap.CodeC10Memory (Image Word move load64)
open SoraSwap.CodeC10N3xMachine (Event advance run)
open SoraSwap.CodeC10N3xRuntime (Host event tick)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- PCs 0..4 save r7 at SP+64, clear r7, load r9, branch on zero,
-- then XOR r9 with 1 on fallthrough. PCs 5..7 consume literal,
-- service and call events. The jump at 8 skips a panic at 9.
def code : SoraSwap.CodeC10Image.File :=
  ⟨"synthetic",44,
   0x41483fff6000000446000002460ffff96000005034500000234a400140480002304fc04020380000313fc040,0⟩
def initial (value : Word) : Image :=
  ⟨fun r => if r = 31 then 256 else if r = 7 then value else 0,fun _ => 0xaa⟩
def save : List Event := [.localStep,.localStep,.localStep,.localStep]
def inspect (value : Word) (events : List Event) :=
  (run code 0 (initial value) events).map fun (pc,z) =>
    [pc,(z.reg 7).toNat,(z.reg 9).toNat,(load64 z.mem 320).toNat,
     (z.mem 319).toNat,(z.mem 320).toNat,(z.mem 327).toNat,(z.mem 328).toNat]

theorem savedFrame :
    inspect 0 save = some [5,0,0,0,0xaa,0,0,0xaa] ∧
    inspect 0x8877665544332211 save =
      some [4,0,0x8877665544332211,0x8877665544332211,0xaa,0x11,0x88,0xaa] ∧
    inspect 0x8877665544332211 (save ++ [.localStep]) =
      some [5,0,0x8877665544332210,0x8877665544332211,0xaa,0x11,0x88,0xaa] := by
  decide +kernel

-- Here service and private replies are explicit synthetic observations.
-- Check the event kinds and replay order separately from reply validity.
def start := initial 0
def served := move start 10 41
def resumed := move (move served 10 42) 9 1
def events : List Event := [.literal 40,.service served,.resume resumed,.localStep,.localStep]
def view (events : List Event) :=
  (run code 5 start events).map fun (pc,z) => (pc,z.reg 10,z.reg 9)

theorem externalSteps :
    view (events.take 1) = some (6,40,0) ∧ view (events.take 2) = some (7,41,0) ∧
    view (events.take 3) = some (8,42,1) ∧ view (events.take 4) = some (10,42,1) ∧
    view events = some (9,42,1) ∧ (advance code 10 start .localStep).map Prod.fst = some 11 := by
  decide +kernel

theorem eventMismatch :
    (advance code 0 start (.literal 40)).isNone = true ∧
    (advance code 3 start (.service served)).isNone = true ∧
    (advance code 5 start .localStep).isNone = true ∧
    (advance code 6 start (.resume served)).isNone = true ∧
    (advance code 7 start (.service resumed)).isNone = true ∧
    (advance code 8 start (.resume resumed)).isNone = true ∧
    (view [.literal 40,.resume served,.service resumed]).isNone = true ∧
    (view [.literal 40,.service served,.localStep]).isNone = true ∧
    (view (events ++ [.service served])).isNone = true := by
  decide +kernel

-- The runtime dispatches the decoded PC, literal index, service ID and
-- actual target to the host. A missing nested response stops this tick.
def host : Host :=
  ⟨fun k => if k = 0 then 40 else 0,
   fun i id z => if i = 6 ∧ id = 0x50 then move z 10 (z.reg 10 + 1) else z,
   fun i j z => if i = 7 ∧ j = 0 then some (move (move z 10 (z.reg 10 + 1)) 9 1) else none⟩
def absent : Host := {host with resume := fun _ _ _ => none}
def viewTick (h : Host) (i : Nat) (z : Image) :=
  (tick h code i z).map fun (pc,y) => (pc,y.reg 10,y.reg 9)

theorem selected :
    viewTick host 5 start = some (6,40,0) ∧
    viewTick host 6 (move start 10 40) = some (7,41,0) ∧
    viewTick host 7 served = some (8,42,1) ∧
    viewTick host 10 resumed = some (9,42,1) := by decide +kernel

theorem noResume :
    (event absent code 7 served).isNone = true ∧
    (tick absent code 7 served).isNone = true ∧
    viewTick absent 6 (move start 10 40) = some (7,41,0) ∧
    viewTick absent 8 served = some (10,41,0) := by decide +kernel
"""
        names = ("savedFrame", "externalSteps", "eventMismatch", "selected", "noResume")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_sites(self):
        source = test_c10_n3x_abi.N3xABI.image_source("SoraSwap.CodeC10N3xChecks") + """
open CodeC10N3xSites

def word (pc : Nat) := CodeFlow.fetch (CodeC10Image.text original) pc
def change (pc w : Nat) : CodeC10Image.File :=
  let shift := 8 * original.offset + 32 * pc
  {original with raw := (original.raw - (word pc <<< shift)) + (w <<< shift)}

theorem bothOrders : audit original .burn = true ∧ audit original .mint = true := by
  decide +kernel

theorem conditions : CodeC10N3xCondition.check original = true := by decide +kernel

theorem scanned {x : CodeC10Policy.Loaded} (same : x.file = original) :
    CodeC10N3xChecks.review x = true := by
  simp only [CodeC10N3xChecks.review,same,conditions,Bool.or_true]

theorem combined {x : CodeC10Policy.Loaded} (same : x.file = original)
    (prior : Certified x) : CodeC10N3xChecks.Covered [x] := by
  have owner : x.file.owner = CodeRecipes.hub := by rw [same]; rfl
  exact CodeC10N3xChecks.covered ⟨x,by simp,owner,prior⟩ (by simp [scanned same])

-- BEQ r0 instead of r6 at 1992 still decodes. The condition scan
-- tracks r6 there, so r0 is missing provenance for this branch.
theorem wrongRegister :
    let f := change 1992 0x40000004
    word 1992 = 0x40300004 ∧
    CodeC10N3xABI.read f 1992 = some (.branch 0x40 0 0 4) ∧
    CodeC10N3xCondition.audit f .mint = false := by decide +kernel

-- PC 2084 expects r22 to contain a bit from the preceding ADDI.
theorem wrongBit :
    let f := change 2083 0x20b00002
    word 2083 = 0x20b00000 ∧
    CodeC10N3xABI.read f 2083 = some (.immediate 0x20 22 0 2) ∧
    CodeC10N3xCondition.audit f .mint = false := by decide +kernel

-- PC 1981 is after the mint prologue. The argument table is still in
-- r27. Reloading an argument is symbolically possible here but violates
-- the body's stricter rule for the base register of a load.
theorem unexpectedArgumentLoad :
    let f := change 1981 0x3056c000
    let s := CodeC10N3xEntry.stage .mint 17
    word 1981 = 0x20500000 ∧
    CodeC10N3xABI.simple f 1981 = some (.load 10 27 0) ∧
    (CodeC10N3xCompute.step f (CodeC10N3xDynamic.sh .mint) 1981 s).isSome = true ∧
    memory .mint s (CodeC10N3xABI.simple f 1981) = false ∧
    audit f .mint = false := by decide +kernel

-- The redemption helper must read the unpacked field at byte 8.
theorem shiftedField :
    let f := change 2676 0x30ba8010
    word 2676 = 0x30ba8008 ∧
    CodeC10N3xABI.simple f 2676 = some (.load 23 10 16) ∧
    audit f .burn = false := by decide +kernel
"""
        names = ("bothOrders", "conditions", "scanned", "combined", "wrongRegister", "wrongBit",
                 "unexpectedArgumentLoad", "shiftedField")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_entry(self):
        source = test_c10_n3x_abi.N3xABI.image_source("SoraSwap.CodeC10N3xEntry") + """
open CodeC10N3xEntry CodeC10N3xLineage CodeC10N3xStack

def callerState : CodeC10Memory.State :=
  ⟨fun i => if i = 31 then 512 else BitVec.ofNat 64 (i+100),
   fun a => if a = 536 then 44 else 0,true⟩
def env : CodeQuoteEval.Inputs := ⟨fun _ => 0,fun _ => true,fun _ => some 0,fun k i => k+i⟩
def asNat (x : CodeC10Memory.Word) := some x.toNat
def nested := CodeC10N3xCompute.run original env 2

theorem loaded : CodeC10N3xCompute.Verified original := by
  have check : CodeC10N3xCompute.check original = true := by decide +kernel
  simp only [CodeC10N3xCompute.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at check
  exact ⟨check.1.1.1,check.1.1.2,check.1.2,check.2⟩
theorem readyABI : CodeC10N3xABI.check original = true := by decide +kernel

theorem deposit :
    Replay original env (.deposit 124 123 109) nested 304 4096 asNat callerState env.scratch
      (arrived .mint env.scratch) (enter .mint 4096 callerState) := by
  exact replay (CodeC10N3xABI.checked readyABI _) loaded rfl

theorem redemption :
    Replay original env (.burn 44) nested 352 4096 asNat callerState env.scratch
      (arrived .burn env.scratch) (enter .burn 4096 callerState) := by
  exact replay (CodeC10N3xABI.checked readyABI _) loaded rfl

theorem inputCells :
    (arrived .mint env.scratch).pc = 1981 ∧ (arrived .burn env.scratch).pc = 2666 ∧
    arguments .mint (enter .mint 4096 callerState) = [124,123,109] ∧
    arguments .burn (enter .burn 4096 callerState) = [44] := by decide +kernel
"""
        names = ("loaded", "readyABI", "deposit", "redemption", "inputCells")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_edges(self):
        build_lean_modules("SoraSwap.CodeC10N3xChecks")
        source = """
import Lean
import SoraSwap.CodeC10N3xChecks
open SoraSwap CodeC10Memory CodeC10N3xPath CodeC10N3xLineage
open CodeC10N3xDynamic (sh)
open CodeC10N3xCompute (step)
open CodeC10N3xBody (Effect)
open CodeC10N3xSpill (Returned Returns)
open CodeC10N3xCondition (Canonical Tracked Visited available)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
deriving instance DecidableEq for CodeQuoteIR.State
deriving instance DecidableEq for CodeQuoteMachine.Step

-- Synthetic block at PCs 2297..2302. The two branches compare r8 and
-- r7 with zero. The call targets PC 1402 and writes one result at SP+192.
def file : CodeC10Image.File :=
  ⟨"synthetic",2303*4,0x3097c0c0460ffc7d460000014138000240400003313fc018 <<< (2297*32),0⟩
def test := CodeQuoteIR.Expr.lt (.arg 0) (.arg 1)
def symbolic : CodeQuoteIR.State :=
  ⟨[(7,.value test),(8,.negated test),(10,.frame 984),(11,.immediate 2),
    (12,.frame 1008),(13,.immediate 1),(31,.frame 816)],
   [(832,.output),(840,.value (.result 2452 1)),(984,.value (.arg 0)),(992,.value (.arg 1))],[]⟩
def env : CodeQuoteEval.Inputs := ⟨fun _ => 0,fun _ => true,fun _ => none,fun k i => k+i⟩
def request := CodeQuotePlan.Request.deposit 3 5 7
def nested : CodeQuoteEval.Call
  | 1401,[3,5] => some [81]
  | _,_ => none
def point (pc : Nat) : Node := ⟨pc,symbolic,env.scratch⟩
def regs (r : Nat) : Word :=
  match r with
  | 31 => 256
  | 10 => 424
  | 11 => 2
  | 12 => 448
  | 13 | 7 => 1
  | _ => 0
def machine : State :=
  ⟨regs,fun a => if a = 424 then 3 else if a = 432 then 5 else if a = 280 then 2453 else 77,true⟩
def afterCall : State := {machine with mem := put machine.mem 448 81}
def asNat (x : Word) := some x.toNat
def path := Edge file (sh .mint) env nested request.args
def flow (i : Nat) := CodeC10Control.instruction (CodeC10Image.text file) i

theorem canonical {s : State} (p : Node) (zero : s.reg 0 = 0) : Canonical asNat p s := by
  refine ⟨zero,?_⟩
  intro x _ _ _ _ n _ decoded
  have equal : (s.reg x).toNat = n := Option.some.inj decoded
  rw [← equal,BitVec.ofNat_toNat,BitVec.setWidth_eq]

-- This decoder aliases 2 to true, but XOR 1 leaves 2 nonzero.
def nonBit := setReg machine 7 2
def aliasNat (w : Word) := if w = 2 then some 1 else asNat w

theorem unboxed :
    aliasNat (nonBit.reg 7) = some 1 ∧ (nonBit.reg 7 ^^^ 1) ≠ 0 ∧
    ¬ Canonical aliasNat (point 2299) nonBit := by
  refine ⟨by decide +kernel,by decide +kernel,fun h => ?_⟩
  have bad := h.bit 7 (by decide) test rfl rfl 1 (by decide) (by decide +kernel)
  exact (by decide +kernel : nonBit.reg 7 ≠ BitVec.ofNat 64 1) bad

-- These two branch instructions admit a symbolic step. Only the direct
-- scalar at 2299 is eligible without a watch on the condition register.
theorem needsHint :
    available file 2298 symbolic = false ∧ available file 2299 symbolic = true := by
  decide +kernel

-- A separate block at the watched PC 1992 first computes XORI r6,r7,1,
-- then BEQ r6,zero,+2. Both successors are terminal aborts.
def guardFile : CodeC10Image.File :=
  ⟨"synthetic",1995*4,0x6000000460000004403000022331c001 <<< (1991*32),0⟩
def img : Image := ⟨regs,fun _ => 0⟩
def p : Node := ⟨1991,⟨[(7,.value test)],[],[]⟩,env.scratch⟩
def u : Node := ⟨1992,p.state.set 6 (.negated test),env.scratch⟩
def inverted := setReg (lift img) 6 (img.reg 7 ^^^ 1)

theorem agreesAt {a : Node} {s : State} (empty : a.state.stack = []) (one : s.reg 7 = 1)
    (only : ∀ i < 32, quantity env request a (.reg i) = if i = 7 then some 1 else none) :
    Agrees env request 256 asNat a s := by
  intro loc q found
  cases loc with
  | reg i =>
    by_cases small : i < 32
    · rw [only i small] at found
      split at found
      · subst i
        cases found
        rw [handle,one]
        rfl
      · contradiction
    · simp [quantity,valueAt,small,CodeQuoteIR.Word.expr] at found
  | stack k =>
    simp [quantity,valueAt,empty,CodeQuoteIR.get,CodeQuoteIR.Word.expr] at found

theorem guarded :
    CodeC10N3xControl.Condition env request.args u inverted 6 ∧ inverted.reg 6 = 0 := by
  have fresh : Visited guardFile .mint p := ⟨3,by decide +kernel⟩
  have marked : Tracked env request p (lift img) := by intro _ miss; contradiction
  have source : Agrees env request 256 asNat p (lift img) := agreesAt rfl rfl (by decide +kernel)
  have invert : Edge guardFile (sh .mint) env nested request.args p u := by
    exact .next (by decide +kernel)
  have act : CodeC10N3xMachine.Action guardFile env request nested 256 asNat machine p u
      (lift img) img .localStep inverted (move img 6 (img.reg 7 ^^^ 1)) := by
    exact .negate (d := 6) (x := 7) (by decide +kernel)
  have pair := CodeC10N3xCondition.advance fresh marked (canonical p rfl)
    source invert act (lifted img) rfl
  have prior : Agrees env request 256 asNat u inverted := agreesAt rfl rfl (by decide +kernel)
  have fork : step guardFile (sh .mint) u.pc u.state =
      some (.fork test 1994 1993 u.state) := by decide +kernel
  have branch : Edge guardFile (sh .mint) env nested request.args u ⟨1994,u.state,u.table⟩ :=
    .branch fork
  exact ⟨CodeC10N3xCondition.condition pair.1 pair.2 (canonical u rfl) prior branch
    (op := 0x40) (j := 1994) (delta := 2) (by decide +kernel) (by decide +kernel),rfl⟩

theorem stored :
    let img : Image := ⟨regs,fun _ => 0xaa⟩
    let op := CodeC10N3xABI.Op.store 7 31 24
    Effect file .mint 256 2297 (lift img) (exec (lift img) op) ∧
    Models (exec (lift img) op) (tick img op) ∧
    (tick img op).mem 279 = 0xaa ∧ load64 (tick img op).mem 280 = 1 ∧
      (tick img op).mem 288 = 0xaa := by
  intro img op
  have decoded : CodeC10N3xABI.simple file 2297 = some (.store 7 31 24) := by decide +kernel
  have facts := CodeC10N3xEffects.bytes (z := img) .mint 256 decoded (by decide +kernel)
  exact ⟨facts.1,facts.2,by decide +kernel⟩

theorem branches :
    path (point 2298) (point 2301) ∧ path (point 2299) (point 2301) ∧
    path (point 2300) (point 2301) := by
  have zero : step file (sh .mint) 2298 symbolic =
      some (.fork test 2301 2299 symbolic) := by decide +kernel
  have nonzero : step file (sh .mint) 2299 symbolic =
      some (.fork test 2301 2300 symbolic) := by decide +kernel
  have jump : step file (sh .mint) 2300 symbolic = some (.next 2301 symbolic) := by decide +kernel
  exact ⟨.branch zero,.branch nonzero,.next jump⟩

theorem negated {u : Node} (hit : path (point 2298) u) :
    u.pc = 2301 ∧ Effect file .mint 256 2298 machine machine := by
  have projected : flow 2298 = .branch 2301 := by decide +kernel
  have taken := CodeC10N3xControl.branch hit
    (by decide +kernel : CodeC10N3xABI.read file (point 2298).pc =
      some (.branch 0x40 8 0 3)) projected (s := machine) (by exact iff_of_false (by decide) (by decide))
  exact ⟨(taken.resolve_right (by simp)).2,CodeC10N3xEffects.branch .mint 256 projected rfl⟩

theorem direct {u : Node} (hit : path (point 2299) u) :
    u.pc = 2301 ∧ u.pc ∈ CodeC10Authority.next (CodeC10Image.text file) (point 2299).pc := by
  have projected : flow 2299 = .branch 2301 := by decide +kernel
  have taken := CodeC10N3xControl.branch hit
    (by decide +kernel : CodeC10N3xABI.read file (point 2299).pc =
      some (.branch 0x41 7 0 2)) projected (s := machine) (by exact iff_of_true (by decide) (by decide))
  exact ⟨(taken.resolve_left (by simp)).2,CodeC10N3xControl.successor hit⟩

theorem fallthrough :
    Edge file (sh .mint) env nested [5,3,7] (point 2299) (point 2300) ∧
    Effect file .mint 256 2300 machine machine := by
  have fork : step file (sh .mint) 2299 symbolic =
      some (.fork test 2301 2300 symbolic) := by decide +kernel
  have skip : flow 2300 = .jump 2301 := by decide +kernel
  exact ⟨.branch fork,CodeC10N3xEffects.jump .mint 256 skip rfl⟩

def before := point 2301
def resumed := CodeC10N3xSpill.next .mint before 2452 192 [81]

theorem callEdge : path before resumed := by
  have invoke : step file (sh .mint) 2301 symbolic =
      some (.invoke 1401 1 [.arg 0,.arg 1] (symbolic.spill 2452 1008 1)) := by decide +kernel
  exact .invoke (site := 2452) (values := [81]) invoke (by decide +kernel) rfl rfl

theorem returned : Returned .mint 256 asNat machine afterCall 192 [81] := by
  refine ⟨rfl,rfl,fun _ _ => rfl,rfl,rfl,?_,?_⟩
  · intro i hi
    have zero : i = 0 := by simp at hi; exact hi
    subst i
    decide +kernel
  · intro k _ limit miss
    have bound : CodeC10N3xBody.span .mint < 2^64 := by decide +kernel
    have ne : ptr 256 k ≠ ptr 256 192 :=
      fun eq => miss 0 (by decide) ((sameOffset 256 (by omega) (by decide)).mp eq)
    change put machine.mem (ptr 256 192) 81 (ptr 256 k) = _
    rw [put,ite_eq_right ne]

-- The retained stack word refers to index 1 at the same call label.
-- A one-word reply writes only index 0.
def clean (loc : Cell) :=
  ((valueAt .mint before loc).expr.map (CodeC10N3xSpill.fresh 2452 1)).getD true

theorem stable : CodeC10N3xSpill.Stable env request before 2452 192 [81] := by
  apply CodeC10N3xSpill.stable
  intro loc term retained old
  have safe : clean loc = true := by
    cases loc with
    | reg i =>
      have all : ∀ x ∈ CodeQuoteIR.saved.tail, clean (.reg x) = true := by decide +kernel
      exact all i retained
    | stack k =>
      have all : ∀ x < 208, clean (.stack x) = true := by decide +kernel
      have small : k+8 ≤ 208 := retained.1.2
      exact all k (by omega)
  change (valueAt .mint before loc).expr = some term at old
  unfold clean at safe
  rw [old] at safe
  exact safe

theorem responds :
    Returns file env request nested 256 asNat before resumed machine afterCall 1402 := by
  intro site off values h
  have same : site = 2452 :=
    Option.some.inj (h.label.symm.trans (by decide +kernel))
  have base := h.pointer
  change CodeQuoteIR.Word.frame 1008 = .frame (816+off) at base
  have address : off = 192 := by injection base; omega
  obtain ⟨dst,params,_,_,result⟩ := h.called
  have reply : values = [81] := by unfold nested at result; split at result <;> cases result; rfl
  subst site off values
  exact ⟨returned,stable⟩

theorem provenance :
    Sources file env request 256 asNat machine before machine resumed afterCall ∧
      Effect file .mint 256 before.pc machine afterCall := by
  have projected : flow before.pc = .call 1402 := by decide +kernel
  exact ⟨CodeC10N3xSpill.sources callEdge projected responds,
    CodeC10N3xSpill.effect (r := request) callEdge projected responds⟩

theorem resultCells :
    quantity env request resumed (.stack 192) = some 81 ∧
    quantity env request resumed (.stack 24) = some 2453 ∧
    quantity env request resumed (.reg 7) = some 1 ∧
    machine.mem 448 = 77 ∧ afterCall.mem 448 = 81 ∧ afterCall.mem 280 = 2453 ∧
    (exec afterCall (.load 18 31 192)).reg 18 = 81 ∧
    CodeC10N3xSpill.fresh 2452 1 (.add (.result 2452 0) (.arg 1)) = false ∧
    CodeC10N3xSpill.fresh 2452 1 (.add (.result 2452 1) (.arg 1)) = true := by
  decide +kernel

theorem loadedResult : Effect file .mint 256 2302 afterCall (exec afterCall (.load 18 31 192)) := by
  exact CodeC10N3xEffects.effect .mint 256 (by decide +kernel) (by decide +kernel)

theorem missingReply :
    ¬ Returned .mint 256 asNat machine machine 192 [81] := by
  intro stale
  have wrong := stale.cells 0 (by decide)
  exact (by decide +kernel : asNat (machine.mem (ptr (machine.reg 12) (8*0))) ≠ [81][0]?) wrong

open CodeC10N3xSites (table noUse inspect memory)
def stale := symbolic.set 23 (.value (.add (.arg 1) (.result 2452 0)))

theorem reusedLabel :
    noUse 2452 1 (.value (.add (.arg 1) (.result 2452 0))) = false ∧
    noUse 2452 1 (.value (.result 2452 1)) = true ∧
    noUse 2452 1 (.value (.result 2301 0)) = true ∧
    table symbolic 2452 1 = true ∧ table symbolic 2452 2 = false ∧
    table stale 2452 1 = false ∧
    (step file (sh .mint) 2301 symbolic).map (inspect file .mint 2301 symbolic) = some true ∧
    (step file (sh .mint) 2301 stale).map (inspect file .mint 2301 stale) = some false := by
  decide +kernel

theorem frameLimits :
    memory .mint symbolic (some (.load 10 31 200)) = true ∧
    memory .mint symbolic (some (.load 10 31 208)) = false ∧
    memory .mint symbolic (some (.store 7 31 25)) = false ∧
    memory .mint symbolic (some (.load 10 12 0)) = false := by decide +kernel

theorem branchExecution :
    let img : Image := ⟨regs,fun _ => 0⟩
    CodeC10N3xMachine.advance file 2299 img .localStep = some (2301,img) := by
  intro img
  have action : CodeC10N3xMachine.Action file env request nested 256 asNat machine
      (point 2299) (point 2301) (lift img) img .localStep (lift img) img := by
    apply CodeC10N3xMachine.Action.branch (j := 2301) (op := 0x41) (x := 7) (delta := 2)
    · decide +kernel
    · decide +kernel
    · exact iff_of_true (by decide) (by decide)
  have proved := CodeC10N3xMachine.advanceStep (r := request) branches.2.1 (lifted img) action
  simpa only [point] using proved
"""
        names = ("canonical", "unboxed", "needsHint", "agreesAt", "guarded",
                 "stored", "branches", "negated", "direct", "fallthrough", "callEdge", "returned", "stable",
                 "responds", "provenance", "resultCells", "loadedResult", "missingReply", "reusedLabel",
                 "frameLimits", "branchExecution")
        check_bundle(source + theorem_audit(names), ROOT / "formal")
