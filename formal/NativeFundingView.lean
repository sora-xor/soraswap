/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPlan

/-!
For a fixed trace, the first opening amount with an answer reveals
both the required funds and the balance left at that threshold.
-/
namespace SoraSwap.NativeFundingView

open FundingPlan (Flow empty close total paid)

def answer (v : Option Flow) (q : Nat) : Option Nat :=
  v.bind fun x => if x.need ≤ q then some (close x q) else none

theorem answer_iff {x : Flow} {q r : Nat} :
    answer (some x) q = some r ↔ x.need ≤ q ∧ close x q = r := by
  by_cases h : x.need ≤ q <;> simp [answer,h]

/-- Query openings from zero through the inclusive upper bound. -/
def recover (reply : Nat → Option Nat) : Nat → Option Flow
  | 0 => (reply 0).map fun r => ⟨0,r⟩
  | q+1 => match recover reply q with
    | some x => some x
    | none => (reply (q+1)).map fun r => ⟨q+1,r⟩

theorem recovered (v : Option Flow) (q : Nat) :
    recover (answer v) q = if (v.getD empty).need ≤ q then v else none := by
  induction q with
  | zero =>
    cases v with
    | none => rfl
    | some x =>
      obtain ⟨n,r⟩ := x
      cases n <;> simp [recover,answer,close]
  | succ q ih =>
    rw [recover,ih]
    cases v with
    | none => simp [answer]
    | some x =>
      obtain ⟨n,r⟩ := x
      by_cases le : n ≤ q
      · simp [le,Nat.le_succ_of_le le]
      · by_cases eq : n = q+1
        · subst n
          simp [le,answer,close]
        · have bad : ¬ n ≤ q+1 := by omega
          simp [le,bad,answer]

theorem recover_of_bound {v : Option Flow} {q : Nat} {reply : Nat → Option Nat}
    (enough : ∀ x ∈ v, x.need ≤ q) (correct : ∀ r ≤ q, reply r = answer v r) :
    recover reply q = v := by
  have same : recover reply q = recover (answer v) q := by
    clear enough
    induction q with
    | zero => rw [recover,recover,correct 0 (Nat.le_refl _)]
    | succ q ih =>
      rw [recover,recover,ih (fun r le => correct r (Nat.le_succ_of_le le)),correct _ (Nat.le_refl _)]
  rw [same,recovered]
  cases v with
  | none => simp
  | some x => exact ite_eq_left (enough x rfl)

theorem canonical {x y : Option Flow} :
    x = y ↔ ∀ q, answer x q = answer y q := by
  refine ⟨fun eq _ => by rw [eq],fun same => ?_⟩
  have eq := congrArg (fun g => recover g (max (x.getD empty).need (y.getD empty).need)) (funext same)
  simpa only [recovered,ite_eq_left (Nat.le_max_left ..),ite_eq_left (Nat.le_max_right ..)] using eq

theorem minimal {α β : Type} {view : α → Option Flow} {release : α → β}
    (reply : β → Nat → Option Nat)
    (correct : ∀ a q, reply (release a) q = answer (view a) q)
    {a b : α} (same : release a = release b) : view a = view b := by
  apply canonical.mpr
  intro q
  rw [← correct,← correct,same]

theorem bound {α : Type} (f : α → Flow) (xs : List α) :
    (total f xs).need ≤ paid f xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    simp only [total,FundingPlan.join,paid,List.map_cons,List.sum_cons] at *
    omega

end SoraSwap.NativeFundingView
