/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanAppend

/-!
The forward planner consumes the current price and reserves, appends to
the live heap, then branches on the actual returned balance. No list of
visited keys or of records to install is provided to this interpreter.
-/
namespace SoraSwap.CodePlanLoop
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePlanDecisions (done check quote next)
open CodeBinWalk (Trace)
open CodeBinAccumulator (push)
open CodeBinForward (outside)
open CodePlanHeap (produce)
open FillHeap (Allocated Heap)
open SwapExecution (Pool)

def loop (f : File) (p : Pool) (b amount : Nat) :
    Nat → Int → Trace → Heap → Option (Trace × Heap)
  | 0,k,s,m => do
    let .finish ← check f p k false | none
    return (s,m)
  | fuel+1,k,s,m => do
    if s.plan.remaining > amount then none
    else match ← check f p k true with
    | .finish => some (s,m)
    | .quoteBin =>
      let (gross,out) ← quote f p k s.plan.remaining
      if s.plan.remaining < gross then none
      else
        let (t,h) ← CodePlanAppend.execute f p b m s k gross out
        match ← next f p k out t with
        | .finish => some (t,h)
        | .continueLoop => loop f p b amount fuel (p.step k) t h
        | _ => none
    | _ => none

def pack (b : Nat) (old : Heap) (s : Trace) := (s,produce b old s.changes)

theorem stopped (p : Pool) (amount fuel : Nat) (k : Int) (s : Trace) (stop : done p k s) :
    CodeBinForward.loop p amount fuel k s = some s := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [CodeBinForward.loop,ite_eq_left stop]

theorem agreesFile {f : File} {b : Nat} (planner : CodePlanImage.Verified f)
    (arithmetic : CodePoolInverse.check f = true) (region : Allocated b)
    (p : Pool) (old : Heap) (amount fuel : Nat) (k : Int) (s : Trace)
    (room : s.changes.length ≤ 64) (live : ¬done p k s) :
    loop f p b amount fuel k s (produce b old s.changes) =
      (CodeBinForward.loop p amount fuel k s).map (pack b old) := by
  induction fuel generalizing k s with
  | zero =>
    rw [loop,CodePlanDecisions.checks planner]
    rfl
  | succ fuel ih =>
    rw [loop,CodeBinForward.loop,ite_eq_right live,CodePlanDecisions.checks planner]
    by_cases tooMuch : s.plan.remaining > amount
    · simp [tooMuch]
    by_cases missing : k ∉ p.ids
    · simp [missing,tooMuch]
    by_cases blocked : (!p.allowed k) = true
    · simp only [tooMuch,missing,blocked,false_or,ite_false,ite_true]
      rfl
    simp only [tooMuch,missing,blocked,false_or,ite_false,Bool.not_true,Bool.false_eq_true,
      Option.bind_eq_bind,Option.bind_some,CodePlanDecisions.quotes planner arithmetic]
    cases SwapArithmetic.Projection.offer p.cfg (p.read k) s.plan.remaining with
    | mk gross out =>
      by_cases debit : s.plan.remaining < gross
      · simp [debit]
      rw [CodePlanAppend.executed planner region _ _ _ _ _ _ room]
      let t := push p s k gross out
      by_cases over : 64 < (push p s k gross out).changes.length
      · simp only [over,debit,false_or,ite_false,ite_true]
        rfl
      simp only [debit,over,false_or,ite_false,Option.bind_some,
        CodePlanDecisions.advances planner]
      by_cases early : t.plan.remaining = 0 ∨ out < RouteBinQuote.payable p.cfg (p.read k)
      · rw [ite_eq_left (Or.inl early),ite_eq_left early]
        rfl
      rw [ite_eq_right early]
      by_cases endHere : done p (p.step k) t
      · rw [ite_eq_left (Or.inr endHere),stopped _ _ _ _ _ endHere]
        rfl
      rw [ite_eq_right (not_or.mpr ⟨early,endHere⟩)]
      exact ih _ _ (Nat.le_of_not_gt over) endHere

theorem agrees {x : Loaded} (image : Checked x) {b : Nat} (region : Allocated b)
    (p : Pool) (old : Heap) (amount fuel : Nat) (k : Int) (s : Trace)
    (room : s.changes.length ≤ 64) (live : ¬done p k s) :
    loop x.file p b amount fuel k s (produce b old s.changes) =
      (CodeBinForward.loop p amount fuel k s).map (pack b old) := by
  exact agreesFile image.planner image.arithmetic region p old amount fuel k s room live

end SoraSwap.CodePlanLoop
