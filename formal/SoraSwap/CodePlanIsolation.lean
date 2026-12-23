/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanExecution

/-!
Changing any inactive reserves, stale prices or unobservable links
leaves the entire result (including rejection) unchanged. A retired
active bin can still supply a link, but cannot supply the start price.
This argument does not need the index to be well formed.
-/
namespace SoraSwap.CodePlanIsolation
open SwapExecution (Pool)
open SwapArithmetic (Snapshot)
open CodeBinForward (loop simulate outside)
open CodeBinCursor (cursor)
open CodeBinWalk (Trace)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open FillHeap (Heap Allocated)

variable {p : Pool} {read : Int → Snapshot} {step : Int → Int}
  (prices : ∀ k ∈ p.ids, read k = p.read k)
  (links : ∀ k, k ∈ p.ids ∨ k = p.active → step k = p.step k)

include prices in
theorem opening : ({p with read} : Pool).start = p.start := by
  simp only [Pool.start]
  split
  · rename_i indexed
    rw [prices _ indexed]
  · rfl

include links in
theorem initial : cursor {p with step} = cursor p := by
  simp only [cursor,links p.active (.inr rfl)]

include prices links

theorem iterations (q fuel : Nat) (k : Int) (s : Trace) :
    loop {p with read,step} q fuel k s = loop p q fuel k s := by
  induction fuel generalizing k s with
  | zero => rfl
  | succ fuel ih =>
    rw [loop,loop]
    by_cases indexed : k ∈ p.ids
    · have start : ({p with read,step} : Pool).start = p.start := opening prices
      simp only [outside,Pool.allowed,start,CodeBinAccumulator.push,SwapExecution.record,
        prices k indexed,links k (.inl indexed),ih]
      rfl
    · simp only [outside,indexed,not_false_eq_true,or_true,ite_true]

theorem simulated (q : Nat) :
    simulate {p with read,step} q = simulate p q := by
  have key : cursor {p with read,step} = cursor p := initial links
  simp only [simulate,key,outside,iterations prices links]
  rfl

theorem independent {x : Loaded} (image : Checked x) {b : Nat} (region : Allocated b)
    (q m : Nat) (full : Bool) (old : Heap) :
    CodePlanExecution.plan x.file {p with read,step} b q m full old =
      CodePlanExecution.plan x.file p b q m full old := by
  simp only [CodePlanExecution.plan,CodePlanExecution.simulated image region,simulated prices links]

end SoraSwap.CodePlanIsolation
