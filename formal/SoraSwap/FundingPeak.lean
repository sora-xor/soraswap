/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPlan

/-!
Find the first unfundable debit at a specified starting amount. At
one unit below the exact threshold, the debit uses every available
unit and its own credit is still pending. Index by the prefix length
so equal-looking instructions retain their position.
-/
namespace SoraSwap.FundingPeak
open FundingPlan (Flow total close paid received)
variable {α : Type} {f : α → Flow} {s : Nat} {xs l r : List α} {a : α}

structure Failure (f : α → Flow) (s : Nat) (xs l : List α) (a : α) (r : List α) : Prop where
  cut : xs = l ++ a :: r
  before : (total f l).need ≤ s
  unpaid : close (total f l) s < (f a).need

theorem first : s < (total f xs).need ↔ ∃ l a r, Failure f s xs l a r := by
  constructor
  · induction xs generalizing s with
    | nil => exact fun bad => (Nat.not_lt_zero _ bad).elim
    | cons a xs ih =>
      intro bad
      by_cases enough : (f a).need ≤ s
      · have low : close (f a) s < (total f xs).need :=
          Nat.lt_of_not_ge fun ok => Nat.not_le.mpr bad (FundingPlan.funded.mpr ⟨enough,ok⟩)
        obtain ⟨l,b,r,split,earlier,short⟩ := ih low
        have front := FundingPlan.funded.mpr ⟨enough,earlier⟩
        exact ⟨a :: l,b,r,congrArg (a :: ·) split,front,
          by rw [total,FundingPlan.settle front]; exact short⟩
      · exact ⟨[],a,xs,rfl,Nat.zero_le _,by
          simpa [total,close,FundingPlan.empty] using Nat.lt_of_not_ge enough⟩
  · rintro ⟨l,a,r,eq,before,unpaid⟩
    rw [eq,← Nat.not_le,FundingPlan.split]
    exact fun ok => Nat.not_le.mpr unpaid (FundingPlan.funded.mp ok.2).1

theorem earliest (fault : Failure f s xs l a r) (front : List α)
    (bound : front.length ≤ l.length) (inside : front <+: xs) :
    (total f front).need ≤ s := by
  have left : front <+: l := by
    obtain ⟨tail,eq⟩ := inside
    have same := congrArg (List.take front.length) (eq.trans fault.cut)
    rw [List.take_left,List.take_append_of_le_length bound] at same
    exact ⟨l.drop front.length,by simpa only [← same] using List.take_append_drop front.length l⟩
  obtain ⟨tail,eq⟩ := left
  exact ((FundingPlan.split f s front tail).mp (by rw [eq]; exact fault.before)).1

theorem unique {other endPart : List α} {b : α} (one : Failure f s xs l a r)
    (two : Failure f s xs other b endPart) : l = other ∧ a = b ∧ r = endPart := by
  have size {u v ps qs : List α} {x y : α} (h : Failure f s xs u x ps)
      (k : Failure f s xs v y qs) : u.length ≤ v.length := by
    apply Nat.le_of_not_gt
    intro longer
    have high : (v ++ [y]).length ≤ u.length := by simp; omega
    have sub : v ++ [y] <+: xs := ⟨qs,by simp [k.cut]⟩
    have funded := (FundingPlan.split ..).mp (earliest h _ high sub)
    exact Nat.not_le.mpr k.unpaid (FundingPlan.funded.mp funded.2).1
  have len := Nat.le_antisymm (size one two) (size two one)
  have eq := one.cut.symm.trans two.cut
  have same := congrArg (List.take l.length) eq
  rw [List.take_left, len,List.take_left] at same
  subst other
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left eq)
  exact ⟨rfl,rfl,rfl⟩

structure Peak (f : α → Flow) (xs l : List α) (a : α) (r : List α) : Prop where
  miss : Failure f ((total f xs).need - 1) xs l a r
  positive : 0 < (f a).need
  exactDebit : close (total f l) (total f xs).need = (f a).need
  threshold : paid f l + (f a).need = (total f xs).need + received f l

theorem peak (pos : 0 < (total f xs).need) : ∃ l a r, Peak f xs l a r := by
  obtain ⟨l,a,r,h⟩ := first.mp (show (total f xs).need - 1 < (total f xs).need by omega)
  have low := h.unpaid
  have enough := h.before
  have eq := FundingPlan.equation enough
  have tight := FundingPlan.prefixes.mp (Nat.le_refl (total f xs).need) l a r h.cut
  refine ⟨l,a,r,h,by omega,?_,by omega⟩
  unfold close at *
  omega

end SoraSwap.FundingPeak
