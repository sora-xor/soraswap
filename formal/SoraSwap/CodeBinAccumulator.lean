/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinWalk

/-!
The mutable state of the pool's swap_plan, in directed coordinates.
Append each fill at the end. Count visits even when no tuple is pushed.
The two running totals for deposits and fees are proof observations.
-/
namespace SoraSwap.CodeBinAccumulator
open CodeBinWalk (Trace stop trade left prepend)
open SwapArithmetic.Projection (offer adjusted)
open SwapExecution (Pool record)

def push (p : Pool) (s : Trace) (k : Int) (gross paid : Nat) : Trace :=
  let visited := s.visits ++ [k]
  if 0 < gross ∧ 0 < paid then
    let net := adjusted p.cfg gross
    let debit := s.plan.remaining - gross
    ⟨visited,⟨debit,s.plan.output + paid,s.plan.reserves + net,s.plan.fees + (gross - net)⟩,
      s.changes ++ [record p k gross paid]⟩
  else {s with visits := visited}

def join (s t : Trace) : Trace :=
  ⟨s.visits ++ t.visits,
    ⟨t.plan.remaining,s.plan.output + t.plan.output,s.plan.reserves + t.plan.reserves,
      s.plan.fees + t.plan.fees⟩,s.changes ++ t.changes⟩

theorem endState (s : Trace) : join s (stop s.plan.remaining) = s := by
  simp [join,stop]

theorem beginState (amount : Nat) (t : Trace) : join (stop amount) t = t := by
  simp [join,stop]

theorem combined (p : Pool) (k : Int) (g v : Nat) (s t : Trace) :
    join (push p s k g v) t = join s (prepend p k g v t) := by
  by_cases active : 0 < g ∧ 0 < v <;>
    simp [push,join,prepend,trade,active,List.append_assoc,Nat.add_assoc]

theorem balance (p : Pool) (k : Int) (g v : Nat) (s : Trace) :
    (push p s k g v).plan.remaining = left s.plan.remaining g v := by
  by_cases active : 0 < g ∧ 0 < v <;> simp [push,left,trade,active]

structure Within (p : Pool) (amount : Nat) (s : Trace) : Prop where
  remaining : s.plan.remaining ≤ amount
  fills : s.changes.length ≤ s.visits.length
  count : s.visits.length ≤ p.limit

theorem initial (p : Pool) (amount : Nat) : Within p amount (stop amount) :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.zero_le _⟩

theorem counted (p : Pool) (s : Trace) (k : Int) (g v : Nat) :
    (push p s k g v).visits.length = s.visits.length + 1 := by
  unfold push
  split <;> simp

theorem bounded {p : Pool} {amount : Nat} {s : Trace}
    (ok : Within p amount s) (more : s.visits.length < p.limit) (k : Int) (g v : Nat) :
    Within p amount (push p s k g v) ∧ (push p s k g v).changes.length ≤ 64 := by
  have hit : (push p s k g v).visits.length ≤ p.limit := by
    rw [counted]
    exact more
  have length : (push p s k g v).changes.length ≤ (push p s k g v).visits.length := by
    have old := ok.fills
    rw [counted]
    unfold push
    split <;> simp <;> omega
  refine ⟨⟨?_,length,hit⟩,Nat.le_trans length (Nat.le_trans hit p.bounds.2)⟩
  rw [balance]
  unfold left
  split
  · exact Nat.le_trans (Nat.sub_le _ _) ok.remaining
  · exact ok.remaining

theorem limit (p : Pool) (k : Int) (amount : Nat) :
    (offer p.cfg (p.read k) amount).1 ≤ amount := by
  change (SwapArithmetic.Projection.fill p.cfg (p.read k)
    (RouteBinQuote.limit p.cfg (p.read k) amount) (RouteBinQuote.payable p.cfg (p.read k))).1 ≤ _
  have upper : RouteBinQuote.limit p.cfg (p.read k) amount ≤ amount := by
    unfold RouteBinQuote.limit
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  unfold SwapArithmetic.Projection.fill
  split
  · exact Nat.zero_le _
  · dsimp only
    split
    · exact Nat.le_trans (Nat.min_le_left _ _) upper
    · exact upper

end SoraSwap.CodeBinAccumulator
