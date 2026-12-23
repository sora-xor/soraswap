/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginPlan

/-! Guard the eight state-changing paths with the ABI permission class.
Install account writes only after the complete payment packet is admitted. -/
namespace SoraSwap.CodeMarginPosting
open CodeMarginSelect (input base)
open CodeMarginPlan (enabled effect plan setting)
open CodeMarginExecution (dry Proposal)
open CodeMarginHistory (Attempt role permitted payment packet)
open MarginExecution (Config State Update)
open MarginExecution.Projection (put move prepare setPenalty)
open Markets.Margin (S)

variable {n k : Nat}

def planned (c : Config n) (s : State n k) (a : Attempt n k) : Option (Proposal n) :=
  if permitted s a then
    match a.method with
    | .penalty q =>
      if c.controller = a.actor ∧ 0 ≤ q ∧ q.toNat ≤ 2000*S then
        some ⟨.configure q.toNat,[],none⟩ else none
    | .account call => (prepare c s.penalty a.actor (s.account a.id) call).map (effect c call)
  else none

def post (s : State n k) (a : Attempt n k) (p : Proposal n) : Option (State n k) :=
  (Ledger.run a.auth s.ledger p.ops).bind fun l =>
    match p.change with
    | .account x => some {s with ledger := l,account := put s a.id x}
    | .configure q => some {s with ledger := l,penalty := q}
    | .register _ => none

variable (c : Config n) (s : State n k) (a : Attempt n k)

theorem identical (configured stored explicit : Bool) :
    (if a.granted (role a.method) then dry (input c s a configured stored explicit) else none) =
      planned c s a := by
  unfold planned permitted
  cases h : a.method with
  | penalty q =>
    rw [CodeMarginPlan.configure _ (by simp only [input,h,base])]
    simp [input,h,base,setting]
  | account call =>
    cases call

    case' deposit => rw [CodeMarginPlan.deposit _ (by simp only [input,h,base])]
    case' withdraw => rw [CodeMarginPlan.withdraw _ (by simp only [input,h,base])]
    case' approve => rw [CodeMarginPlan.approval _ (by simp only [input,h,base])]
    case' lock => rw [CodeMarginPlan.lock _ (by simp only [input,h,base])]
    case' release => rw [CodeMarginPlan.release _ (by simp only [input,h,base])]
    case' liquidate => rw [CodeMarginPlan.liquidation _ (by simp only [input,h,base])]
    all_goals simp [input,base,h,plan,enabled] <;> split <;> simp_all

theorem paid (u : Update n) :
    Ledger.run a.auth s.ledger (payment c u) = move c a.auth s.ledger u := by
  unfold payment move
  split
  · rw [Ledger.run]
    cases Ledger.step a.auth s.ledger ⟨c.asset,.transfer u.src u.dst u.amount⟩ <;> rfl
  · rfl

theorem saved :
    (planned c s a).bind (post s a) = CodeMarginHistory.execute c s a := by
  unfold planned CodeMarginHistory.execute
  split
  · cases a.method with
    | penalty q =>
      simp only [setPenalty]
      repeat' split
      all_goals first | rfl | grind only
    | account call =>
      simp only [MarginExecution.Projection.execute]
      cases prepare c s.penalty a.actor (s.account a.id) call with
      | none => rfl
      | some u =>
        simp only [Option.map_some,Option.bind_some,post,effect,paid]
        cases move c a.auth s.ledger u <;> rfl
  · rfl

theorem effects {p : Proposal n} (hit : planned c s a = some p) :
    permitted s a = true ∧ p.ops = packet c s a ∧
      (match a.method with
       | .penalty q => p.change = .configure q.toNat ∧ p.returned = none
       | .account call => ∃ u, prepare c s.penalty a.actor (s.account a.id) call = some u ∧
          p.change = .account u.next ∧ p.returned = CodeMarginPlan.result call u.amount) := by
  unfold planned at hit
  split at hit
  · rename_i allow
    refine ⟨allow,?_⟩
    cases meth : a.method with
    | penalty q =>
      simp only [meth] at hit
      split at hit
      · cases hit
        simp [packet,meth]
      · contradiction
    | account call =>
      simp only [meth] at hit
      obtain ⟨u,prep,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp [packet,meth,prep,effect]
  · contradiction

end SoraSwap.CodeMarginPosting
