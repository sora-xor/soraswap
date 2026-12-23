# SPDX-License-Identifier: Apache-2.0
"""Run the DLMM read, post, credit and payment sequence on synthetic state."""
import unittest

from lean_test_support import build_lean_modules
from test_code_pool_fills import MODEL, ROOT, check_bundle

LOOP = """
import SoraSwap.CodeFillCommit
import SoraSwap.CodeFillBounds
""" + MODEL + """
open CodeFillRun (execute Result)
open CodeFillBounds (relative)
open SwapExecution (Write)
set_option maxRecDepth 70000
set_option maxHeartbeats 18000000

def first : Write := ⟨0,199,10,1⟩
def second : Write := ⟨1,278,221,2⟩
def placed (b : Nat) (old : Heap) :=
  (FillHeap.publish b (FillHeap.init b old) [first,second]).getD old
def memory := placed edge dirty

theorem represented (b : Nat) (old : Heap) : FillHeap.Represents b (placed b old) [first,second] := by
  obtain ⟨m,published,rep,_⟩ :=
    FillHeap.stores (FillHeap.empty b old) [first,second] (by decide)
  rw [placed,published]
  exact rep

def unfunded : SwapFees.Inventory :=
  fun k d => if k = 1 then BinLedger.empty else stock k d

def observeBin (z : Result) (k : Int) :=
  let a := z.inventory k true
  let b := z.inventory k false
  [a.reserve,b.reserve,a.pot,b.pot,a.growth,b.growth]

def summary (z : Result) :=
  (z.cursor,z.rows.map Write.key,z.addresses,[0,1,2].map (observeBin z))
"""

LINKED = LOOP + """
theorem owned (q : Nat) : BinLedger.Valid ⟨q,0,0,1,[⟨1,0,0⟩]⟩ := by
  refine ⟨rfl,?_,by simp⟩
  have seed := BinFees.Reachable.change (l := []) (p := ⟨0,0,0⟩) (r := [])
    1 0 (.register .empty)
  simpa [BinFees.replace,BinFees.settle,BinFees.scale_value] using seed

theorem linked : SwapFees.Linked pool stock := by
  intro k hk
  simp only [SwapFees.Matches,stock,ite_eq_left hk]
  exact ⟨owned _,owned _,trivial,rfl,rfl⟩
"""


class FillLoopTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinExample", "SoraSwap.CodePoolRouter",
                           "SoraSwap.CodeFillStop", "SoraSwap.CodeFillIsolation")

    def test_interleaved_reads_reserves_and_fees(self):
        check_bundle(LOOP + """
-- Evaluate the decoded loop itself, with the list at the highest valid address.
example (ok : Checked x) :
    (execute x.file true memory regs 0 stock).map summary =
      some (1,[0,1],[edge+16,edge+24,edge+32,edge+40,edge+48,edge+56,edge+64,edge+72],
        [[199,10,1,0,10^28,0],[278,221,2,0,2 * 10^28,0],[80,400,0,0,0,0]]) := by
  simp only [execute,ok.posting.loop,ok.posting.calls]
  decide +kernel

-- Two visits to one key must see each other's pot and growth but replace reserves.
def repeatKey := FillHeap.commit edge memory 1 ⟨0,206,4,3⟩
example (ok : Checked x) :
    (execute x.file true repeatKey regs 0 stock).map (fun z => observeBin z 0) =
      some [206,4,4,0,4 * 10^28,0] := by
  simp only [execute,ok.posting.loop,ok.posting.calls]
  decide +kernel
""", ROOT / "formal")

    def test_malformed_and_truncated_records(self):
        check_bundle(LOOP + """
-- Wrong count type, wrong key type, missing final fee and count beyond the live rows.
def damaged : List Heap :=
  [FillHeap.store memory edge (.quantity 2),
   FillHeap.store memory (addr edge 0 0) (.quantity 0),
   FillHeap.store memory (addr edge 1 3) .unused,
   FillHeap.store memory edge (.raw 3)]

example (ok : Checked x) :
    damaged.all (fun m => (execute x.file true m regs 0 stock).isNone) = true := by
  simp only [execute,ok.posting.loop,ok.posting.calls]
  decide +kernel

-- Fuel expires between the first and second rows.
example :
    let a := CodeFillBlocks.expected
    ((CodeFillRead.start a memory regs).bind fun r =>
      CodeFillRun.scan a CodeFillImage.helpers true memory r 0 stock 1).isNone := by
  decide +kernel
""", ROOT / "formal")

    def test_relocation_and_live_read_bounds(self):
        check_bundle(LOOP + """
def lowRegs : FillReader.Reg := fun i => if i = 6 then .raw 8 else .unused
theorem low : Allocated 8 := by unfold Allocated; decide
example (ok : Checked x) :
    (execute x.file true memory regs 0 stock).map (relative edge) =
      (execute x.file true (placed 8 blank) lowRegs 0 stock).map (relative 8) :=
  CodeFillBounds.relocated ok.posting ok.posting allocated low rfl rfl
    (represented edge dirty) (represented 8 blank) true 0 stock

example (ok : Checked x) :
    ∃ z, execute x.file true memory regs 0 stock = some z ∧ z.addresses.Nodup ∧
      addr edge 2 0 ∉ z.addresses ∧ (relative edge z).addresses = [16,24,32,40,48,56,64,72] := by
  have funds : CodeFillResult.Funded true stock [first,second] := by
    intro w mem
    simp at mem
    rcases mem with rfl | rfl <;> decide +kernel
  have run := (CodeFillResult.accepted ok.posting allocated (r := regs) rfl
    (represented edge dirty) 0).mpr ⟨funds,rfl⟩
  have safe := CodeFillBounds.bounds ok.posting allocated rfl (represented edge dirty) run
  exact ⟨_,run,safe.unique,by rw [safe.live 2 0 (by decide)]; decide,CodeFillBounds.offsets safe⟩

-- Obtain the boundary result by the traversal proof, without unfolding 64 fee calls.
example (ok : Checked x) :
    ∃ m z, execute x.file true m regs 0 stock = some z ∧
      z.addresses.length = 256 ∧ 2^64 - 8 ∈ z.addresses := by
  let ws := List.replicate 64 first
  obtain ⟨m,_,rep,_⟩ := FillHeap.stores (FillHeap.empty edge dirty) ws (by decide)
  have funds : CodeFillResult.Funded true stock ws := by
    intro w mem
    have eq : w = first := (List.mem_replicate.mp mem).2
    rw [eq]
    decide
  obtain ⟨z,run,_,len,last,_⟩ := CodeFillBounds.full ok.posting allocated (r := regs)
    rfl rep (by decide) funds 0
  exact ⟨m,z,run,len,last⟩
""", ROOT / "formal")

    def test_late_zero_shares_abort_before_payment(self):
        check_bundle(LOOP + """
def one := FillHeap.store memory edge (.raw 1)
example (ok : Checked x) :
    (execute x.file true one regs 0 unfunded).map (fun z => observeBin z 0) =
      some [199,10,1,0,10^28,0] ∧
    (execute x.file true memory regs 0 unfunded).isNone := by
  simp only [execute,ok.posting.loop,ok.posting.calls]
  decide +kernel

example (ok : Checked x) :
    CodeFillPlan.run x.file (env 0) (venue pool) handle 300 278 true dirty regs unfunded = none ∧
    FillRoute.commit allow (FillRoute.opening pool unfunded opening)
      (CodeFillCommit.prepare x.file (env 0) (venue pool) 0 handle 300 278 true dirty regs unfunded) =
      FillRoute.opening pool unfunded opening := by
  apply CodeFillCommit.uncharged ok trader handle dirty regs allocated CodeBinExample.full
  exact ⟨second,List.mem_cons_of_mem _ (List.mem_cons_self ..),by decide,rfl⟩
""", ROOT / "formal")

    def test_refused_row_is_last_read(self):
        check_bundle("import SoraSwap.CodeFillStop\n" + LOOP + """
def three := (FillHeap.publish edge (FillHeap.init edge dirty) [first,second,first]).getD dirty
def logOf (o : Option CodeFillAttempt.Observation) :=
  o.map fun z => (z.1.map (fun a => a - edge), z.2.isSome)

-- The third row reuses a funded key. A refusal on row two must stop before it.
example (ok : Checked x) :
    logOf (CodeFillAttempt.observe x.file true three regs 0 unfunded) =
      some ([16,24,32,40,48,56,64,72],false) ∧
    logOf (CodeFillAttempt.observe x.file true three regs 0 stock) =
      some ([16,24,32,40,48,56,64,72,80,88,96,104],true) ∧
    logOf (CodeFillAttempt.observe x.file true three regs 0 (fun _ _ => BinLedger.empty)) =
      some ([16,24,32,40],false) := by
  simp only [CodeFillAttempt.observe,ok.posting.loop,ok.posting.calls]
  decide +kernel

-- Malformed fields fail decoding rather than producing a refusal trace.
example (ok : Checked x) :
    (CodeFillAttempt.observe x.file true (FillHeap.store three (edge+16) .unused) regs 0 unfunded).isNone := by
  simp only [CodeFillAttempt.observe,ok.posting.loop,ok.posting.calls]
  decide +kernel

example (m : Heap) (bad : FillReader.Reg) :
    (CodeFillAttempt.observe x.file true m bad 0 unfunded).bind Prod.snd =
      execute x.file true m bad 0 unfunded :=
  CodeFillAttempt.erased _ _ _ _ _ _
""", ROOT / "formal")

    def test_changed_scratch_cannot_affect_admission(self):
        check_bundle("import SoraSwap.CodeFillIsolation\n" + LOOP + """
def low (_ : CodeBinWalk.Trace) := 8
def otherRegs : FillReader.Reg := fun _ => .unused
theorem lowRegion : Allocated 8 := by unfold Allocated; decide

example {y : CodePolicy.Loaded} (a : Checked x) (b : Checked y)
    (q m : Nat) (full : Bool) (s : SwapFees.Inventory) (auth : Ledger.Admit 3) :
    let before := FillRoute.opening pool s opening
    FillRoute.commit auth before
        (CodeFillCommit.prepare x.file (env 0) (venue pool) 0 handle q m full dirty regs s) =
      FillRoute.commit auth before
        (CodeFillCommit.prepare y.file (env 0) (venue pool) 0 low q m full blank otherRegs s) :=
  CodeFillIsolation.committed a b trader trader handle low q m full dirty blank regs otherRegs
    s allocated lowRegion auth _
""", ROOT / "formal")

    def test_planned_handle_and_atomic_payment(self):
        check_bundle(LINKED + """
-- The planner must replace a stale register 6 with the receipt's list address.
def stale : FillReader.Reg := fun _ => .raw 8
example (ok : Checked x) :
    (CodeFillPlan.run x.file (env 0) (venue pool) handle 300 278 true dirty stale stock).map
      (fun (r,z) => (r,z.addresses,observeBin z 1)) =
      some (⟨[278],[.fills edge,.transfer 4310 0 1 10 300,.transfer 4310 1 0 11 278]⟩,
        [edge+16,edge+24,edge+32,edge+40,edge+48,edge+56,edge+64,edge+72],
        [278,221,2,0,2 * 10^28,0]) := by
  rw [CodeFillPlan.complete ok trader handle _ _ _ dirty stale linked allocated]
  rfl

example (ok : Checked x) :
    (CodeFillCommit.prepare x.file (env 0) (venue limited) 0 handle 300 215 false dirty stale stock).map
      (fun a => (a.used,a.paid,row (a.reads 1))) = some (230,215,some (1,208,284,2,0,2 * 10^28)) := by
  rw [CodeFillCommit.prepared ok capped handle _ _ _ dirty stale linked allocated,prepared ok capped]
  rfl

def before := FillRoute.opening pool stock opening
def denial : Ledger.Admit 3 := fun _ op => op.asset != 11
def draft (f : CodeImage.File) :=
  CodeFillCommit.prepare f (env 0) (venue pool) 0 handle 300 278 true dirty stale stock

example (ok : Checked x) :
    let z := FillRoute.commit allow before (draft x.file)
    z.ledger.balance 10 0 = 0 ∧ z.ledger.balance 10 1 = 560 ∧
    z.ledger.balance 11 0 = 278 ∧ z.ledger.balance 11 1 = 631 ∧
    row (z.views 0) = some (1,199,10,1,0,10^28) ∧
    row (z.views 1) = some (1,278,221,2,0,2 * 10^28) := by
  have eq : FillRoute.commit allow before (draft x.file) = _ :=
    CodeFillCommit.committed ok trader handle 300 278 true dirty stale linked allocated
      allow opening prior
  rw [eq,ready ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : (Ledger.run denial opening (fullPlan.ops.take 1)).isSome ∧
    (Ledger.run denial opening fullPlan.ops).isNone := by decide +kernel
example (ok : Checked x) : FillRoute.commit denial before (draft x.file) = before := by
  have eq : FillRoute.commit denial before (draft x.file) = _ :=
    CodeFillCommit.committed ok trader handle 300 278 true dirty stale linked allocated
      denial opening prior
  rw [eq,ready ok]
  rfl
""", ROOT / "formal")
