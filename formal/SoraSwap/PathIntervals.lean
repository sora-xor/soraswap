/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPath

/-!
Finite unions of closed intervals of instruction counts. Joining two
branches must preserve gaps. A sum composes counts for consecutive
fragments of a single path. No normalization hypothesis on inputs.
-/
namespace SoraSwap.PathIntervals

abbrev Span := Nat × Nat
abbrev Ranges := List Span

def Has (xs : Ranges) (n : Nat) := ∃ a ∈ xs, a.1 ≤ n ∧ n ≤ a.2

def point (n : Nat) : Ranges := [(n,n)]

def addRange (a : Span) : Ranges → Ranges
  | [] => [a]
  | b :: bs =>
    if a.1 ≤ a.2 ∧ b.1 ≤ b.2 ∧ a.1 ≤ b.2+1 ∧ b.1 ≤ a.2+1 then
      addRange (min a.1 b.1, max a.2 b.2) bs
    else if a.2 < b.1 then a :: b :: bs else b :: addRange a bs

def union (xs ys : Ranges) := xs.foldr addRange ys

def plus (a b : Span) : Ranges :=
  if a.1 ≤ a.2 ∧ b.1 ≤ b.2 then [(a.1+b.1,a.2+b.2)] else []

def combine (xs ys : Ranges) : Ranges :=
  (xs.flatMap fun a => ys.flatMap fun b => plus a b).foldr addRange []

variable {xs ys : Ranges} {n i : Nat} {a b : Span}

theorem cons : Has (a :: xs) n ↔ (a.1 ≤ n ∧ n ≤ a.2) ∨ Has xs n := by
  simp [Has,or_and_right,exists_or]

theorem singleton : Has (point n) i ↔ i = n := by
  simp [point,Has]
  omega

theorem add : Has (addRange a xs) n ↔ (a.1 ≤ n ∧ n ≤ a.2) ∨ Has xs n := by
  induction xs generalizing a with
  | nil => simp [addRange,Has]
  | cons b bs ih =>
    rw [addRange,cons]
    split
    · rw [ih,← or_assoc]
      apply or_congr_left
      simp only
      omega
    · split
      · rw [cons,cons]
      · rw [cons,ih,or_left_comm]

theorem either : Has (union xs ys) n ↔ Has xs n ∨ Has ys n := by
  unfold union
  induction xs with
  | nil => simp [Has]
  | cons a as ih => rw [cons,List.foldr_cons,add,ih,or_assoc]

theorem pair : Has (plus a b) n ↔
    ∃ i j, n = i+j ∧ (a.1 ≤ i ∧ i ≤ a.2) ∧ (b.1 ≤ j ∧ j ≤ b.2) := by
  unfold plus
  split
  · rw [cons]
    constructor
    · rintro (⟨lo,hi⟩ | ⟨_,mem,_⟩)
      · exact ⟨max a.1 (n - b.2),n - max a.1 (n - b.2),by simp only at lo hi; omega⟩
      · contradiction
    · rintro ⟨i,j,rfl,il,ir⟩
      left
      simp only
      omega
  simp only [Has,List.not_mem_nil,false_and,exists_false, false_iff]
  rintro ⟨i,j,rfl,il,ir⟩
  omega

theorem total : Has (combine xs ys) n ↔ ∃ i j, n = i+j ∧ Has xs i ∧ Has ys j := by
  unfold combine
  rw [← union,either,or_iff_left (by simp [Has])]
  constructor
  · rintro ⟨c,mem,range⟩
    obtain ⟨a,left,found⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,right,used⟩ := List.mem_flatMap.mp found
    obtain ⟨i,j,eq,h,k⟩ := pair.mp ⟨c,used,range⟩
    exact ⟨i,j,eq,⟨a,left,h⟩,⟨b,right,k⟩⟩
  rintro ⟨i,j,eq,⟨a,left,h⟩,⟨b,right,k⟩⟩
  obtain ⟨c,mem,range⟩ := (pair (a := a) (b := b)).mpr ⟨i,j,eq,h,k⟩
  exact ⟨c,List.mem_flatMap.mpr ⟨a,left,List.mem_flatMap.mpr ⟨b,right,mem⟩⟩,range⟩

end SoraSwap.PathIntervals
