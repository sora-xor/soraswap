# SPDX-License-Identifier: Apache-2.0
"""Kernel regressions for the checked pool's allocated fill list and LP inventory."""
import unittest

from lean_test_support import build_lean_modules
from test_code_pool_settlement import LEDGER, ROOT, check_bundle

MODEL = "import SoraSwap.CodePoolFills\n" + LEDGER + """
open CodePoolFills (caller selector stage agree ordered committed)
open FillHeap (Allocated Heap addr)

def edge := 2^64 - FillHeap.bytes
def handle (_ : CodeBinWalk.Trace) := edge
def regs : FillReader.Reg := fun i => if i = 6 then .raw edge else .raw 999
def blank : Heap := fun _ => .unused
def dirty : Heap := fun k => if k = edge then .raw 64 else .quantity 733
theorem allocated : Allocated edge := by unfold Allocated; decide +kernel

def stock : SwapFees.Inventory := fun k side =>
  let b := pool.read k
  if k ∈ pool.ids then ⟨if side then b.base else b.quoteReserve,0,0,1,[⟨1,0,0⟩]⟩
  else BinLedger.empty

def row (v : Option (Int × SwapFees.Sides)) :=
  v.map fun (cursor,s) => (cursor,(s true).reserve,(s false).reserve,
    (s true).pot,(s false).pot,(s true).growth)

def fullPlan := CodePoolLedger.plan (venue pool) 0 300 (300,278)
theorem ready (ok : Checked x) :
    prepare x.file (env 0) (venue pool) handle 300 278 true = some fullPlan := by
  rw [prepared ok trader]
  rfl
"""


class PoolFillsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinExample", "SoraSwap.CodePoolRouter",
                           "SoraSwap.CodePoolFills")

    def test_allocation_bounds_and_handle_alignment(self):
        check_bundle(MODEL + """
example : Allocated 8 ∧ Allocated edge ∧ ¬ Allocated 0 ∧ ¬ Allocated 9 ∧
    ¬ Allocated (edge + 8) ∧ addr edge 63 3 + 8 = 2^64 := by
  unfold Allocated
  decide +kernel

-- An opaque list marker adequate for receipt matching need not be an address.
example : marker (trace limited 300) = 217 ∧ ¬ Allocated (marker (trace limited 300)) := by
  unfold Allocated
  decide +kernel
""", ROOT / "formal")

    def test_ordered_readback_and_frame_on_dirty_heap(self):
        check_bundle(MODEL + """
example (ok : Checked x) :
    ∃ memory, FillHeap.publish edge (FillHeap.init edge dirty) fullPlan.writes = some memory ∧
      FillReader.collect memory regs = some [⟨0,199,10,1⟩,⟨1,278,221,2⟩] ∧
      row (FillPosting.project memory regs pool stock 1) = some (1,278,221,2,0,2 * 10^28) ∧
      memory (edge-8) = .quantity 733 ∧ memory (addr edge 2 0) = .quantity 733 := by
  obtain ⟨_,memory,published,frame,read⟩ :=
    ordered ok trader handle 300 278 true stock dirty allocated (ready ok)
  obtain ⟨collected,projected⟩ := read regs rfl
  refine ⟨memory,published,collected,?_,?_,?_⟩
  · exact congrArg row (congrFun projected 1)
  · exact frame (edge-8) (Or.inl (by decide +kernel))
  · exact frame (addr edge 2 0) (Or.inr (by decide +kernel))
""", ROOT / "formal")

    def test_partial_debit_and_independence_from_stale_rows(self):
        check_bundle(MODEL + """
def partialDraft (old : Heap) (full : Bool) :=
  FillRoute.prepare limited (caller (venue limited) 0) (selector (venue limited) full)
    300 215 edge stock old

example (ok : Checked x) :
    partialDraft blank false = partialDraft dirty false ∧
    partialDraft dirty false = some (stage (venue limited) 0 stock
      (CodePoolLedger.plan (venue limited) 0 300 (230,215))) ∧
    partialDraft dirty true = none := by
  have clean := agree ok capped handle 300 215 false stock blank allocated
  have stale := agree ok capped handle 300 215 false stock dirty allocated
  have denied := agree ok capped handle 300 215 true stock dirty allocated
  refine ⟨clean.symm.trans stale,stale.symm.trans ?_,denied.symm.trans ?_⟩
  all_goals rw [prepared ok capped]; rfl

example (ok : Checked x) :
    (partialDraft dirty false).map (fun d => (d.used,d.paid,d.ops,row (d.reads 1))) =
      some (230,215,[⟨10,.transfer 0 1 230⟩,⟨11,.transfer 1 0 215⟩],
        some (1,208,284,2,0,2 * 10^28)) := by
  have same : partialDraft dirty false = _ :=
    (agree ok capped handle 300 215 false stock dirty allocated).symm
  rw [same,prepared ok capped]
  rfl
""", ROOT / "formal")

    def test_atomic_commit_and_payout_denial(self):
        check_bundle(MODEL + """
def draft := FillRoute.prepare pool (caller (venue pool) 0) (selector (venue pool) true)
  300 278 edge stock dirty
def start := FillRoute.opening pool stock opening
def denyPayout : Ledger.Admit 3 := fun _ op => op.asset != 11

-- An old write must never be applied a second time. Its fee distinguishes
-- replay of the whole log from replay of the newly appended suffix.
def history : List SwapExecution.Write := [⟨2,80,400,19⟩]
example (ok : Checked x) :
    let z := FillRoute.commit allow start draft
    z.ledger.balance 10 0 = 0 ∧ z.ledger.balance 11 0 = 278 ∧
    row (z.views 0) = some (1,199,10,1,0,10^28) ∧
    row (z.views 1) = some (1,278,221,2,0,2 * 10^28) ∧
    row (z.views 2) = some (1,80,400,0,0,0) := by
  have same : FillRoute.commit allow start draft = _ :=
    committed ok trader handle 300 278 true stock dirty allocated allow opening history
  rw [same,ready ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example : (Ledger.run denyPayout opening (fullPlan.ops.take 1)).isSome ∧
    (Ledger.run denyPayout opening fullPlan.ops).isNone := by decide +kernel
example (ok : Checked x) : FillRoute.commit denyPayout start draft = start := by
  have same : FillRoute.commit denyPayout start draft = _ :=
    committed ok trader handle 300 278 true stock dirty allocated denyPayout opening history
  rw [same,ready ok]
  rfl
""", ROOT / "formal")
