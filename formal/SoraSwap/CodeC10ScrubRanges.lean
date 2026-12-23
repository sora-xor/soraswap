/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Region

/-! Prepared private range edits. A half-open range labels exactly the
bytes from its lower endpoint up to, but excluding, the upper endpoint.
The canonical representation coalesces touching private ranges. -/
namespace SoraSwap.CodeC10ScrubRanges
open CodeC10Region (Region)

def Canonical (xs : List Region) : Prop :=
  (∀ r ∈ xs, r.start < r.stop) ∧ xs.Pairwise (fun a b => a.stop < b.start)

def Covered (xs : List Region) (i : Nat) :=
  ∃ r ∈ xs, r.start ≤ i ∧ i < r.stop

/-- The last predecessor and the first successor at lower_bound. -/
def neighbors (start : Nat) (xs : List Region) : Option Region × Option Region :=
  ((xs.takeWhile (fun x => x.start < start)).getLast?,
    (xs.dropWhile (fun x => x.start < start)).head?)

def slots (left right : Option Region) (r : Region) (secret : Bool) : Bool :=
  if secret then
    !(left.any (fun x => r.start ≤ x.stop)) && !(right.any (fun x => x.start ≤ r.stop))
  else left.any (fun x => x.start < r.start && r.stop < x.stop)

def needs (xs : List Region) (r : Region) (secret : Bool) : Bool :=
  let pair := neighbors r.start xs
  decide (r.start < r.stop) && slots pair.1 pair.2 r secret

/-- Walk past earlier ranges, then keep widening the merged interval
until the first strict gap. -/
def insert : List Region → Region → List Region
  | [],r => [r]
  | a::xs,r =>
    if a.stop < r.start then a :: insert xs r
    else if r.stop < a.start then r :: a :: xs
    else insert xs ⟨min a.start r.start,max a.stop r.stop⟩

/-- Retain the uncovered pieces, possibly splitting one interval. -/
def remove : List Region → Region → List Region
  | [],_ => []
  | a::xs,r =>
    if r.stop ≤ a.start then a::xs
    else if a.stop ≤ r.start then a :: remove xs r
    else if a.start < r.start ∧ r.stop < a.stop then
      ⟨a.start,r.start⟩ :: ⟨r.stop,a.stop⟩ :: xs
    else if a.start < r.start then ⟨a.start,r.start⟩ :: remove xs r
    else if r.stop < a.stop then ⟨r.stop,a.stop⟩ :: xs
    else remove xs r

def update (xs : List Region) (r : Region) (secret : Bool) :=
  if r.start < r.stop then
    if secret then insert xs r else remove xs r
  else xs

variable {xs : List Region} {a r : Region} {i k : Nat}

theorem cons : Canonical (a::xs) ↔
    a.start < a.stop ∧ (∀ x ∈ xs, a.stop < x.start) ∧ Canonical xs := by
  simp only [Canonical,List.forall_mem_cons,List.pairwise_cons]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩⟩

theorem coveredCons : Covered (a::xs) i ↔ (a.start ≤ i ∧ i < a.stop) ∨ Covered xs i := by
  simp [Covered]

theorem insertAfter (prior : ∀ x ∈ xs, k < x.start) (early : k < r.start) :
    ∀ x ∈ insert xs r, k < x.start := by
  induction xs generalizing r with
  | nil => simpa [insert] using early
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp prior
    rw [insert]
    split
    · exact List.forall_mem_cons.mpr ⟨first,ih rest early⟩
    split
    · exact List.forall_mem_cons.mpr ⟨early,prior⟩
    · exact ih rest (by dsimp; omega)

theorem insertValid (h : Canonical xs) (pos : r.start < r.stop) :
    Canonical (insert xs r) := by
  induction xs generalizing r with
  | nil => simp [insert,Canonical,pos]
  | cons a xs ih =>
    obtain ⟨lt,prior,rest⟩ := cons.mp h
    rw [insert]
    split
    · rename_i before
      exact cons.mpr ⟨lt,insertAfter prior before,ih rest pos⟩
    split
    · rename_i before
      refine cons.mpr ⟨pos,List.forall_mem_cons.mpr ⟨before,?_⟩,h⟩
      intro x mem
      exact Nat.lt_trans (Nat.lt_trans before lt) (prior x mem)
    · exact ih rest (by dsimp; omega)

theorem inserted (h : Canonical xs) (pos : r.start < r.stop) (i : Nat) :
    Covered (insert xs r) i ↔ (r.start ≤ i ∧ i < r.stop) ∨ Covered xs i := by
  induction xs generalizing r with
  | nil => simp [insert,Covered]
  | cons a xs ih =>
    obtain ⟨_,_,rest⟩ := cons.mp h
    rw [insert]
    split
    · rw [coveredCons,ih rest pos,coveredCons,or_left_comm]
    split
    · exact coveredCons
    · rw [ih rest (by dsimp; omega),coveredCons]
      dsimp
      by_cases c : Covered xs i
      · simp [c]
      · simp only [c,or_false]
        omega

theorem removeAfter (prior : ∀ x ∈ xs, k < x.start) :
    ∀ x ∈ remove xs r, k < x.start := by
  induction xs with
  | nil => simp [remove]
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp prior
    have later := ih rest
    rw [remove]
    split
    · exact prior
    split
    · exact List.forall_mem_cons.mpr ⟨first,later⟩
    split
    · exact List.forall_mem_cons.mpr ⟨first,List.forall_mem_cons.mpr ⟨by dsimp; omega,rest⟩⟩
    split
    · exact List.forall_mem_cons.mpr ⟨first,later⟩
    split
    · exact List.forall_mem_cons.mpr ⟨by dsimp; omega,rest⟩
    · exact later

theorem removeValid (h : Canonical xs) (pos : r.start < r.stop) :
    Canonical (remove xs r) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨lt,prior,rest⟩ := cons.mp h
    rw [remove]
    split
    · exact h
    split
    · exact cons.mpr ⟨lt,removeAfter prior,ih rest⟩
    have later : ∀ x ∈ xs, r.start < x.start := by
      intro x mem
      have := prior x mem
      omega
    split
    · rename_i both
      exact cons.mpr ⟨both.1,List.forall_mem_cons.mpr ⟨pos,later⟩,
        cons.mpr ⟨both.2,prior,rest⟩⟩
    split
    · rename_i before
      exact cons.mpr ⟨before,removeAfter later,ih rest⟩
    split
    · rename_i after
      exact cons.mpr ⟨after,prior,rest⟩
    · exact ih rest

theorem removed (h : Canonical xs) (pos : r.start < r.stop) (i : Nat) :
    Covered (remove xs r) i ↔ Covered xs i ∧ ¬(r.start ≤ i ∧ i < r.stop) := by
  induction xs with
  | nil => simp [remove,Covered]
  | cons a xs ih =>
    obtain ⟨lt,prior,rest⟩ := cons.mp h
    have high : Covered xs i → a.stop < i := by
      rintro ⟨x,mem,lo,_⟩
      exact Nat.lt_of_lt_of_le (prior x mem) lo
    rw [remove,coveredCons]
    split
    · rw [coveredCons]
      by_cases c : Covered xs i
      · have := high c
        simp [c]
        omega
      · simp only [c,or_false]
        omega
    split
    · rw [coveredCons,ih rest]
      by_cases c : Covered xs i <;> simp [c] <;> omega
    split
    · rw [coveredCons,coveredCons]
      dsimp
      by_cases c : Covered xs i
      · have := high c
        simp [c]
        omega
      · simp only [c,or_false]
        omega
    split
    · rw [coveredCons,ih rest]
      dsimp
      by_cases c : Covered xs i <;> simp [c] <;> omega
    split
    · rw [coveredCons]
      dsimp
      by_cases c : Covered xs i
      · have := high c
        simp [c]
        omega
      · simp only [c,or_false]
        omega
    · rw [ih rest]
      by_cases c : Covered xs i <;> simp [c] <;> omega

theorem canonical (h : Canonical xs) (r : Region) (secret : Bool) :
    Canonical (update xs r secret) := by
  rw [update]
  split
  · rename_i pos
    split
    · exact insertValid h pos
    · exact removeValid h pos
  · exact h

theorem covered (h : Canonical xs) (r : Region) (secret : Bool) (i : Nat) :
    Covered (update xs r secret) i ↔
      if r.start ≤ i ∧ i < r.stop then secret = true else Covered xs i := by
  rw [update]
  split
  · rename_i pos
    cases secret <;> simp only [Bool.false_eq_true,↓reduceIte,inserted h pos,removed h pos]
    · split <;> simp_all only [not_true_eq_false,and_false,not_false_eq_true,and_true]
    · split <;> simp_all only [and_self,true_or,false_or]
  · have miss : ¬(r.start ≤ i ∧ i < r.stop) := by omega
    rw [ite_eq_right miss]

end SoraSwap.CodeC10ScrubRanges
