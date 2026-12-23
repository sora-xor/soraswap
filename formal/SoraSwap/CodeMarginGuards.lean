/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginQuestions
import SoraSwap.CodeMarginSelect

/-! Host answers from stored records, call inputs and staged amounts. -/
namespace SoraSwap.CodeMarginGuards
open CodeMarginMachine (Host Path answer)
open CodeMarginQuestions (Question ask required refresh)
open CodeMarginSelect (Frame select shifted charge mode)
open Markets.Margin (S seize)
open MarginExecution.Projection (recalc empty)

variable {n : Nat}

def nextExposure (f : Frame n) :=
  let e := (f.row.getD (empty f.actor)).exposure
  match f.method with
  | .lock => e + f.qty
  | .release => e - f.qty
  | _ => e

def evaluate (f : Frame n) (q : Question) :=
  let x := f.row.getD (empty f.actor)
  let c := f.market
  match q with
  | .listed => f.listed
  | .bound => f.row.isSome
  | .linked => true
  | .configured => f.configured
  | .approved => f.approved
  | .found => f.found
  | .explicit => f.explicit
  | .owner => decide (x.owner = f.actor)
  | .controller => decide (c.controller = f.actor)
  | .matched => f.matchesMarket
  | .self => decide (f.actor = c.vault)
  | .weightLow => decide (0 < f.risk)
  | .weightHigh => decide (f.risk ≤ (10000*S : Nat))
  | .thresholdLow => decide (0 < f.threshold)
  | .thresholdHigh => decide (f.threshold ≤ (10000*S : Nat))
  | .penaltyLow => decide (0 ≤ f.penalty)
  | .penaltyHigh => decide (f.penalty ≤ (2000*S : Nat))
  | .positive => decide (0 < f.qty)
  | .funded => decide (f.qty ≤ x.collateral)
  | .sufficient => decide (x.exposure ≤ f.qty)
  | .within => decide (f.qty ≤ x.exposure)
  | .authorized => decide (x.exposure + f.qty ≤ x.approval)
  | .zero => decide (nextExposure f = 0)
  | .shifted => shifted (nextExposure f) c.weight
  | .safe => decide (recalc (x.collateral - f.qty) x.exposure c.weight ≥ c.threshold)
  | .unhealthy => decide (x.healthBps < c.threshold)
  | .capped => decide (charge x.exposure f.rate c.tick > x.collateral)
  | .payment => decide (0 < seize x.collateral x.exposure f.rate c.tick)

def reply (f : Frame n) : Host := fun v => (ask v).map (evaluate f)

def satisfies (f : Frame n) (p : Path) :=
  (required p).all fun (q,b) => decide (evaluate f q = b)

set_option maxHeartbeats 2000000

theorem ready (f : Frame n) : satisfies f (select f) = true := by
  cases act : f.method <;> simp only [select,act]
  all_goals first | (solve | simp [satisfies,required,evaluate]) | skip
  all_goals cases row : f.row
  all_goals simp only [CodeMarginSelect.register,CodeMarginSelect.configure,CodeMarginSelect.deposit,
    CodeMarginSelect.withdraw,CodeMarginSelect.approve,CodeMarginSelect.lock,
    CodeMarginSelect.release,CodeMarginSelect.liquidate,row,mode]
  all_goals repeat' split
  all_goals simp [satisfies,required,evaluate,refresh,row,act,nextExposure,empty,Frame.approved]
  all_goals first | omega | grind only

theorem answers (f : Frame n) :
    ∀ v ∈ (CodeMarginSpec.spec (select f)).log, answer (select f) v = reply f v := by
  apply CodeMarginQuestions.agrees
  intro q b mem
  exact of_decide_eq_true (List.all_eq_true.mp (ready f) (q,b) mem)

end SoraSwap.CodeMarginGuards
