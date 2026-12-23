/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OutputEscapes

/-!
A physical line feed cannot be consumed by a JSON escape. This property
of the one-pass decoder lets the event proxy check each line separately
even on malformed binary input. An escaped line feed is ordinary output
of the decoder and does not delimit the input.
-/
namespace SoraSwap.LineDecoding
open Privacy (Bytes)
open OutputEscapes

private theorem unit_fit {xs ys : Bytes} {n : Nat}
    (h : unit (xs ++ 10 :: ys) = some n) : 5 ≤ xs.length := by
  have no : 10 ∉ (xs ++ 10 :: ys).take 5 := by
    generalize xs ++ 10 :: ys = input at *
    unfold unit at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a,ha,b,hb,c,hc,d,hd,_⟩ := h
      have digit_ne {x k} (ok : digit x = some k) : 10 ≠ x := by
        rintro rfl
        contradiction
      simp [digit_ne ha, digit_ne hb, digit_ne hc, digit_ne hd]
    · contradiction
  apply Nat.le_of_not_lt
  intro small
  rw [List.take_append, List.take_cons (by omega)] at no
  simp at no

private theorem unit_take (xs : Bytes) : unit (xs.take 5) = unit xs := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    cases rest with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons c rest =>
        cases rest with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | nil => rfl
          | cons e tail =>
            by_cases h : b = 117
            · subst b; rfl
            · simp [unit,h]

private theorem unit_line (xs ys : Bytes) :
    unit (xs ++ 10 :: ys) = unit (xs ++ [10]) := by
  by_cases size : 5 ≤ xs.length
  · rw [← unit_take, ← unit_take (xs ++ [10]),
        List.take_append_of_le_length size, List.take_append_of_le_length size]
  · cases left : unit (xs ++ 10 :: ys) with
    | some n => exact (size (unit_fit left)).elim
    | none =>
      cases right : unit (xs ++ [10]) with
      | some n => exact (size (unit_fit right)).elim
      | none => rfl

private theorem unicode_line (xs ys : Bytes) :
    unicode (xs ++ 10 :: ys) = unicode (xs ++ [10]) ∧
    (unicode (xs ++ [10])).1 ≤ xs.length := by
  unfold unicode
  rw [unit_line]
  cases hi : unit (xs ++ [10]) with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some n =>
    have fit := unit_fit hi
    rw [List.drop_append_of_le_length fit, List.drop_append_of_le_length fit,
      List.take_append_of_le_length fit, List.take_append_of_le_length fit]
    dsimp only
    split
    · exact ⟨rfl,fit⟩
    · cases h : xs.drop 5 with
      | nil => exact ⟨rfl,fit⟩
      | cons b rest =>
        by_cases slash : b = 92
        · subst b
          simp only [List.cons_append,unit_line]
          cases low : unit (rest ++ [10]) with
          | none => exact ⟨trivial, fit⟩
          | some k =>
            have enough := unit_fit low
            have size := congrArg List.length h
            simp only [List.length_drop, List.length_cons] at size
            dsimp only
            split
            · exact ⟨trivial,by omega⟩
            · exact ⟨trivial,fit⟩
        · simp [slash,fit]

theorem next_line (b : UInt8) (xs ys : Bytes) :
    next b (xs ++ 10 :: ys) = next b (xs ++ [10]) ∧
    (next b (xs ++ [10])).1 ≤ xs.length := by
  unfold next
  split
  · cases xs with
    | nil => exact ⟨rfl, Nat.le_refl 0⟩
    | cons x xs =>
      simp only [List.cons_append, List.head?_cons, Option.bind_some]
      cases short x with
      | some v => exact ⟨rfl,by simp⟩
      | none => exact unicode_line (x :: xs) ys
  · exact ⟨rfl, Nat.zero_le _⟩

private theorem enough (m n : Nat) (bs : Bytes) (left : bs.length ≤ m) (right : bs.length ≤ n) :
    run m bs = run n bs := by
  induction m generalizing bs n with
  | zero => simp at left; subst bs; cases n <;> rfl
  | succ m ih =>
    cases bs with
    | nil => cases n <;> rfl
    | cons b bs =>
      cases n with
      | zero => simp at right
      | succ n =>
        rw [run,run]
        simp only [List.length_cons] at left right
        exact congrArg ((next b bs).2 ++ ·) (ih _ _ (by simp; omega) (by simp; omega))

theorem decode_cons (b : UInt8) (xs : Bytes) :
    decode (b :: xs) = (next b xs).2 ++ decode (xs.drop (next b xs).1) := by
  rw [decode,List.length_cons,run]
  exact congrArg ((next b xs).2 ++ ·) (enough _ _ _ (by simp) (by exact Nat.le_refl _))

theorem decode_line (front tail : Bytes) :
    decode (front ++ 10 :: tail) = decode (front ++ [10]) ++ decode tail := by
  cases front with
  | nil =>
    change decode (10 :: tail) = [10] ++ decode tail
    rw [decode_cons]
    rfl
  | cons b bs =>
    obtain ⟨localStep, bound⟩ := next_line b bs tail
    rw [List.cons_append, List.cons_append, decode_cons, decode_cons b (bs ++ [10]), localStep,
      List.drop_append_of_le_length bound, List.drop_append_of_le_length bound,
      decode_line _ tail, List.append_assoc]
termination_by front.length
decreasing_by simp; omega

theorem append {line : Bytes} (lf : line.getLast? = some 10) (tail : Bytes) :
    decode (line ++ tail) = decode line ++ decode tail := by
  obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp lf
  rw [List.append_assoc]
  exact decode_line front tail

end SoraSwap.LineDecoding
