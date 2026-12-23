/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Recover a physical source position from its zero-based ordinal
among retained events. Equal entries do not share an ordinal. -/
namespace SoraSwap.RetainedEvent
variable {α : Type} {keep : α → Bool} {xs l r a b : List α} {x y : α} {i j : Nat}

structure At (keep : α → Bool) (xs : List α) (i : Nat) (l : List α) (x : α) (r : List α) : Prop where
  cut : xs = l ++ x :: r
  live : keep x = true
  rank : (l.filter keep).length = i

theorem At.lookup (whereAt : At keep xs i l x r) : (xs.filter keep)[i]? = some x := by
  rw [whereAt.cut,List.filter_append,List.filter_cons,ite_eq_left whereAt.live,← whereAt.rank,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem locate : (xs.filter keep)[i]? = some x ↔ ∃ l r, At keep xs i l x r := by
  refine ⟨?_,fun ⟨_,_,h⟩ => h.lookup⟩
  induction xs generalizing i with
  | nil => simp
  | cons y ys ih =>
    intro hit
    by_cases yes : keep y = true
    · rw [List.filter_cons,ite_eq_left yes] at hit
      cases i with
      | zero =>
        cases hit
        exact ⟨[],ys,rfl,yes,rfl⟩
      | succ i =>
        obtain ⟨l,r,cut,live,rank⟩ := ih (i := i) hit
        exact ⟨y :: l,r,by rw [cut]; rfl,live,by simp [yes,rank]⟩
    · rw [List.filter_cons,ite_eq_right yes] at hit
      obtain ⟨l,r,cut,live,rank⟩ := ih hit
      exact ⟨y :: l,r,by rw [cut]; rfl,live,by simp [yes,rank]⟩

theorem At.before (one : At keep xs i l x r) (two : At keep xs j a y b)
    (earlier : l.length < a.length) : i < j := by
  have head : l ++ [x] = a.take (l.length+1) := by
    have whole : (l ++ [x]) ++ r = a ++ y :: b := by
      rw [List.append_assoc]
      exact one.cut.symm.trans two.cut
    have same := congrArg (List.take (l ++ [x]).length) whole
    rwa [List.take_left,List.length_append,List.length_singleton,
      List.take_append_of_le_length (l₁ := a) earlier] at same
  have h := congrArg (fun vs => (vs.filter keep).length) head
  simp only [List.filter_append,List.filter_cons,one.live,ite_true,List.filter_nil,
    List.length_append,one.rank,List.length_cons,List.length_nil] at h
  rw [← two.rank]
  exact Nat.le_trans (Nat.le_of_eq h) ((List.take_sublist _ _).filter keep).length_le

theorem At.unique (one : At keep xs i l x r) (two : At keep xs i a y b) :
    l = a ∧ x = y ∧ r = b := by
  have same := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => Nat.lt_irrefl _ (two.before one lt))
    (Nat.le_of_not_gt fun lt => Nat.lt_irrefl _ (one.before two lt))
  obtain ⟨p,q⟩ := List.append_inj (one.cut.symm.trans two.cut) same
  exact ⟨p,List.cons.inj q⟩

theorem At.order (one : At keep xs i l x r) (two : At keep xs j a y b) :
    l.length < a.length ↔ i < j := by
  refine ⟨one.before two,fun lt => ?_⟩
  by_cases h : a.length < l.length
  · exact False.elim (Nat.lt_asymm lt (two.before one h))
  by_cases eq : a.length = l.length
  · have same := List.append_inj_left (two.cut.symm.trans one.cut) eq
    rw [← one.rank,← two.rank,same] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  · omega

end SoraSwap.RetainedEvent
