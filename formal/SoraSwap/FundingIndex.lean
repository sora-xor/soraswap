/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPlan

/-! Find a unit by rank in a list of amounts. The number of recursive
steps depends on the row count, even at full asset precision. -/
namespace SoraSwap.FundingIndex

variable {α : Type} {w : α → Nat} {xs ys : List α} {i k r : Nat}

def size (w : α → Nat) (xs : List α) := (xs.map w).sum

def find (w : α → Nat) : List α → Nat → Option (Nat × Nat)
  | [],_ => none
  | a :: tail,r =>
    if r < w a then some (0,r)
    else (find w tail (r - w a)).map fun p => (p.1 + 1,p.2)

theorem absent : find w xs r = none ↔ size w xs ≤ r := by
  induction xs generalizing r with
  | nil => simp [find,size]
  | cons a tail ih =>
    rw [find]
    have count : size w (a::tail) = w a + size w tail := by simp [size]
    rw [count]
    split
    · simp; omega
    · simp only [Option.map_eq_none_iff,ih]; omega

theorem existsAt : (∃ i k, find w xs r = some (i,k)) ↔ r < size w xs := by
  rw [← Nat.not_le,← absent]
  cases find w xs r with
  | none => simp
  | some p => exact ⟨fun _ => by simp,fun _ => ⟨p.1,p.2,rfl⟩⟩

/-- The row and offset are valid and determine the rank uniquely. -/
theorem indexed :
    find w xs r = some (i,k) ↔
      (∃ a, xs[i]? = some a ∧ k < w a) ∧ size w (xs.take i) + k = r := by
  induction xs generalizing i r with
  | nil => simp [find]
  | cons a tail ih =>
    cases i with
    | zero =>
      rw [find]
      split <;> simp [size,Option.map_eq_some_iff] <;> omega
    | succ i =>
      have count : size w ((a::tail).take (i+1)) = w a + size w (tail.take i) := by
        simp [size]
      rw [find,count,List.getElem?_cons_succ]
      have next :
          ((find w tail (r - w a)).map fun p => (p.1+1,p.2)) = some (i+1,k) ↔
          find w tail (r - w a) = some (i,k) := by
        simp [Option.map_eq_some_iff]
      split
      · simp only [Option.some.injEq,Prod.mk.injEq]; omega
      · rw [next,ih]; apply and_congr_right; intro _; omega

theorem unique {s : Nat} (one : find w xs r = some (i,k))
    (two : find w xs s = some (i,k)) : r = s :=
  (indexed.mp one).2.symm.trans (indexed.mp two).2

theorem position {a : α} (ok : k < w a) :
    find w (xs ++ a :: ys) (size w xs + k) = some (xs.length,k) :=
  indexed.mpr ⟨⟨a,by simp,ok⟩,by simp⟩

theorem earlier (hit : find w (xs ++ ys) r = some (i,k)) :
    i < xs.length ↔ r < size w xs := by
  induction xs generalizing r i with
  | nil => simp [size]
  | cons a xs ih =>
    rw [List.cons_append,find] at hit
    have count : size w (a::xs) = w a + size w xs := by simp [size]
    rw [count,List.length_cons]
    split at hit
    · cases hit; omega
    · obtain ⟨⟨j,o⟩,step,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      have h := ih step
      omega

theorem stable (hit : find w xs r = some (i,k)) :
    find w (xs ++ ys) r = some (i,k) := by
  obtain ⟨⟨a,atRow,offset⟩,rank⟩ := indexed.mp hit
  have lt := (List.getElem?_eq_some_iff.mp atRow).choose
  exact indexed.mpr ⟨⟨a,by rw [List.getElem?_append_left lt,atRow],offset⟩,
    by rw [List.take_append_of_le_length (Nat.le_of_lt lt),rank]⟩

end SoraSwap.FundingIndex
