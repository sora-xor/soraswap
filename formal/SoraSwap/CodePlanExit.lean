/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanLoop

/-!
Check the prologue, allocator and exit using the four comparisons
determined by the loop results. Only a successful return releases the
three words and heap to the caller.
-/
namespace SoraSwap.CodePlanExit
open CodeImage (File)
open CodePlanFetch (read outer)
open CodePlanImage (Verified)
open FillExit (Checks Result)
open CodeBinWalk (Trace)
open FillHeap (Heap)

def run (code : CodePlanFetch.Table) (c : Checks) : Option Result := do
  guard (code.lookup 7134 = some FillExit.frameCode ∧ code.lookup 7310 = some FillExit.allocateCode)
  let last ← code.lookup 7383
  FillExit.run last c

def checks (q m : Nat) (full : Bool) (t : Trace) : Checks :=
  let used := q - t.plan.remaining
  ⟨decide (0 < used),full,decide (used = q),decide (m ≤ t.plan.output)⟩

abbrev Answer := (Nat × Nat × Nat) × Heap

def wrap (f : File) (q m : Nat) (full : Bool) (b : Nat)
    (body : Unit → Option (Trace × Heap)) : Option Answer := do
  let (t,h) ← body ()
  let .success ← run (read f outer) (checks q m full t) | none
  return ((q-t.plan.remaining,t.plan.output,b),h)

variable {f : File} (image : Verified f)
include image

theorem returned (c : Checks) :
    run (read f outer) c = some (FillExit.expected c) := by
  rw [CodePlanFetch.exact image (by decide +kernel)]
  have entry : outer.lookup 7134 = some FillExit.frameCode := by decide +kernel
  have init : outer.lookup 7310 = some FillExit.allocateCode := by decide +kernel
  have last : outer.lookup 7383 = some FillExit.exitCode := by decide +kernel
  simp only [run,entry,init,last,and_self,guard,ite_true,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some,FillExit.trace]

theorem exact (q m : Nat) (full : Bool) (b : Nat) (body : Unit → Option (Trace × Heap)) :
    wrap f q m full b body = (body ()).bind fun (t,h) =>
      (CodeBinForward.close q m full t).map fun z => (CodePoolDebit.attach b z,h) := by
  have eq : run (read f outer) = fun c => some (FillExit.expected c) := funext (returned image)
  rw [wrap,eq]
  cases body () with
  | none => rfl
  | some pair =>
    obtain ⟨t,h⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,CodeBinForward.closed]
    unfold CodeBinReplay.accept FillExit.expected checks
    generalize q - t.plan.remaining = used
    cases full <;> by_cases pos : 0 < used <;>
      by_cases all : used = q <;> by_cases enough : m ≤ t.plan.output <;>
        simp only [pos,enough,decide_true,decide_false] <;> simp [all,CodePoolDebit.attach]

end SoraSwap.CodePlanExit
