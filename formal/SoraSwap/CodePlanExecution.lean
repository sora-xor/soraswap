/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanExit

/-!
Combine the image projections at the private call boundary. The only
initial heap assumption is on the allocated address. On rejection no
heap or triple is released. On success all four outputs are fixed.
-/
namespace SoraSwap.CodePlanExecution
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeBinForward (outside)
open CodeBinCursor (cursor)
open CodeBinWalk (Trace stop)
open CodePlanLoop (pack loop)
open CodePlanHeap (produce)
open CodePoolWalk (trace)
open FillHeap (Allocated Heap)
open SwapExecution (Pool posted)
open SwapArithmetic.Projection (inputTick)

def simulate (f : File) (p : Pool) (b q : Nat) (old : Heap) : Option (Trace × Heap) := do
  guard (0 < q)
  let .allocate ← CodePlanDecisions.start f p q | none
  loop f p b q 64 (cursor p) (stop q) (FillHeap.init b old)

def plan (f : File) (p : Pool) (b q m : Nat) (full : Bool) (old : Heap) :=
  CodePlanExit.wrap f q m full b fun _ => simulate f p b q old

theorem simulatedFile {f : File} {b : Nat} (planner : CodePlanImage.Verified f)
    (arithmetic : CodePoolInverse.check f = true) (region : Allocated b)
    (p : Pool) (q : Nat) (old : Heap) :
    simulate f p b q old = (CodeBinForward.simulate p q).map (pack b old) := by
  rw [simulate,CodePlanDecisions.starts planner,CodeBinForward.simulate]
  by_cases positive : 0 < q
  · by_cases tick : Pricing.down q 1 (inputTick p.cfg) = q
    · cases out : outside p (cursor p) with
      | true => simp [positive,tick]
      | false =>
        have live : ¬CodePlanDecisions.done p (cursor p) (stop q) := by
          simp [CodePlanDecisions.done,stop,out,Nat.ne_of_gt p.bounds.1]
        simp [positive,tick]
        exact CodePlanLoop.agreesFile planner arithmetic region p old q 64 (cursor p) (stop q)
          (Nat.zero_le 64) live
    · simp [positive,tick]
  · simp [guard,positive]

/-- The C10 planner and arithmetic certificates suffice for the private
    call. The directory, host inventory and ledger are outside this step. -/
theorem exactFile {f : File} {p : Pool} {b : Nat} (planner : CodePlanImage.Verified f)
    (arithmetic : CodePoolInverse.check f = true) (region : Allocated b)
    (valid : BinIndex.Valid p.ids p.active p.step) (q m : Nat) (full : Bool) (old : Heap) :
    plan f p b q m full old = (SwapExecution.execute p q m full).map fun z =>
      (CodePoolDebit.attach b z,produce b old (posted p q)) := by
  rw [plan,CodePlanExit.exact planner,simulatedFile planner arithmetic region,
    ← CodeBinForward.executed valid,CodeBinForward.run]
  cases status : CodeBinForward.simulate p q with
  | none => rfl
  | some t =>
    have eq : t = trace p q := by
      unfold CodeBinForward.simulate at status
      split at status
      · rw [CodeBinForward.folded valid] at status
        exact (Option.some.inj status).symm
      · contradiction
    rw [eq,Option.map_some,Option.bind_some,Option.bind_some]
    rfl

variable {x : Loaded} {p : Pool} {b : Nat} (image : Checked x) (region : Allocated b)
include image region

theorem simulated (p : Pool) (q : Nat) (old : Heap) :
    simulate x.file p b q old = (CodeBinForward.simulate p q).map (pack b old) := by
  exact simulatedFile image.planner image.arithmetic region p q old

theorem exact (valid : BinIndex.Valid p.ids p.active p.step) (q m : Nat) (full : Bool) (old : Heap) :
    plan x.file p b q m full old = (SwapExecution.execute p q m full).map fun z =>
      (CodePoolDebit.attach b z,produce b old (posted p q)) := by
  exact exactFile image.planner image.arithmetic region valid q m full old

end SoraSwap.CodePlanExecution
