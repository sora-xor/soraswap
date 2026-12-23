/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchIndex

/-! Batch boundaries count principal events from the start. They
include both endpoints and do not depend on the values being distinct. -/
namespace SoraSwap.PaymentCuts
open BranchIndex (Fits)

variable {α β : Type} {render : α → List β} {rows : List (List α)}
    {xs ys : List α} {flat a b : List β} {i j : Nat}

def offset (render : α → List β) (xs : List α) (i : Nat) :=
  ((xs.take i).flatMap render).length

theorem size (ok : Fits rows xs) : rows.length = xs.length := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Fits]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      rw [Fits] at ok
      simp [ih ok.2]

theorem split (ok : Fits rows xs) (i : Nat) :
    Fits (rows.take i) (xs.take i) ∧ Fits (rows.drop i) (xs.drop i) := by
  induction rows generalizing i xs with
  | nil => cases xs <;> simp_all [Fits]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases i with
      | zero => exact ⟨trivial,ok⟩
      | succ i =>
        rw [Fits] at ok
        have parts := ih ok.2 i
        exact ⟨⟨ok.1,parts.1⟩,parts.2⟩

theorem join {rs : List (List α)} (first : Fits rows xs) (rest : Fits rs ys) :
    Fits (rows ++ rs) (xs ++ ys) := by
  induction rows generalizing xs with
  | nil => cases xs <;> first | exact rest | contradiction
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      rw [Fits] at first
      exact ⟨first.1,ih first.2⟩

theorem cut (eq : xs.flatMap render = flat) (i : Nat) :
    (xs.take i).flatMap render = flat.take (offset render xs i) ∧
    (xs.drop i).flatMap render = flat.drop (offset render xs i) := by
  have parts : flat = (xs.take i).flatMap render ++ (xs.drop i).flatMap render := by
    rw [← List.flatMap_append,List.take_append_drop,eq]
  rw [parts,offset,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

theorem bound (eq : xs.flatMap render = flat) (i : Nat) :
    offset render xs i ≤ flat.length := by
  have h := (cut eq i).1
  unfold offset
  rw [h]
  rw [List.length_take]; exact Nat.min_le_right ..

theorem equal (faithful : ∀ x y, render x = render y ↔ x = y)
    (length : xs.length = ys.length) (trace : xs.flatMap render = ys.flatMap render)
    (positions : ∀ i, i ≤ xs.length → offset render xs i = offset render ys i) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp length.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have width : (render x).length = (render y).length := by
        simpa [offset] using positions 1 (by simp)
      have same := congrArg (List.take (render x).length) trace
      simp only [List.flatMap_cons,List.take_left] at same
      rw [width,List.take_left] at same
      cases (faithful x y).mp same
      simp only [List.flatMap_cons,List.append_cancel_left_eq] at trace
      refine congrArg (List.cons x) (ih (by simpa using length) trace ?_)
      intro i le
      have step := positions (i+1) (by simpa using le)
      simpa [offset] using step

theorem strip [DecidableEq β] : (decide (a <+: b) = true ∧ b.drop a.length = flat) ↔
    a ++ flat = b := by
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨tail,rfl⟩,rfl⟩
    rw [List.drop_left]
  · rintro rfl
    exact ⟨⟨flat,rfl⟩,List.drop_left ..⟩

end SoraSwap.PaymentCuts
