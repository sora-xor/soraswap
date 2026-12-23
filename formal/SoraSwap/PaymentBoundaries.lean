/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PaymentPartition
import SoraSwap.PaymentCuts

/-!
Find every possible event boundary after the first i request rows.
The suffix table for the remaining rows is paired with a reversed
table for the first i rows. Each event offset needs just two lookups.
The endpoints are included. A position past the last row has no cuts.
-/
namespace SoraSwap.PaymentBoundaries
open PaymentPartition (Match Verdict possible possible_iff table table_valid ambiguous)
open PaymentCuts (offset)
open BranchIndex (Fits)

variable {α β : Type} {render : α → List β} {rows : List (List α)}
    {flat : List β} {xs : List α} {i j : Nat}

theorem fits_reverse (ok : Fits rows xs) : Fits rows.reverse xs.reverse := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Fits]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Fits] at ok
      rw [List.reverse_cons,List.reverse_cons]
      exact PaymentCuts.join (ih ok.2) ⟨ok.1,trivial⟩

theorem reversed (ok : Match render rows flat xs) :
    Match (List.reverse ∘ render) rows.reverse flat.reverse xs.reverse :=
  ⟨fits_reverse ok.1,by rw [← List.reverse_flatMap,ok.2]⟩

def possibleAt (cells : Array (Verdict α)) (j : Nat) : Bool :=
  match cells[j]?.getD .impossible with
  | .impossible => false
  | _ => true

variable [DecidableEq α] [DecidableEq β]

theorem reverse_possible :
    possible (List.reverse ∘ render) rows.reverse flat.reverse = possible render rows flat := by
  rw [Bool.eq_iff_iff,possible_iff,possible_iff]
  constructor
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,by simpa [Function.comp_def] using reversed h⟩
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,reversed h⟩

theorem possibleAt_iff (le : j ≤ flat.length) :
    possibleAt (table render rows flat) j = true ↔ possible render rows (flat.drop j) = true := by
  rw [possible_iff]
  have ok := table_valid (render := render) (rows := rows) j le
  unfold possibleAt
  generalize (table render rows flat)[j]?.getD .impossible = result at ok ⊢
  cases result <;> simp only [PaymentPartition.Exact] at ok <;> simp <;> grind

def offsets (render : α → List β) (rows : List (List α)) (flat : List β) (i : Nat) :=
  if i ≤ rows.length then
    let left := table (List.reverse ∘ render) (rows.take i).reverse flat.reverse
    let right := table render (rows.drop i) flat
    let n := flat.length
    (List.range (n + 1)).filter fun j => possibleAt left (n - j) && possibleAt right j
  else []

theorem candidate_iff :
    j ∈ offsets render rows flat i ↔ i ≤ rows.length ∧ j ≤ flat.length ∧
      possible render (rows.take i) (flat.take j) = true ∧
      possible render (rows.drop i) (flat.drop j) = true := by
  unfold offsets
  split
  · rename_i bound
    have left : flat.length - j ≤ flat.reverse.length := by simp
    simp only [List.mem_filter,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
      possibleAt_iff left,← List.reverse_take,reverse_possible,bound,true_and]
    exact and_congr_right fun le => and_congr_right fun _ => possibleAt_iff le
  · rename_i past
    simp [past]

theorem mem_iff :
    j ∈ offsets render rows flat i ↔ i ≤ rows.length ∧
      ∃ xs, Match render rows flat xs ∧ offset render xs i = j := by
  rw [candidate_iff,possible_iff,possible_iff]
  constructor
  · rintro ⟨bound,le,⟨xs,first,front⟩,ys,last,back⟩
    have ok := PaymentCuts.join first last
    rw [List.take_append_drop] at ok
    have size := (PaymentCuts.size first).symm.trans (List.length_take_of_le bound)
    refine ⟨bound,xs ++ ys,⟨ok,?_⟩,?_⟩
    · rw [List.flatMap_append,front,back,List.take_append_drop]
    · rw [offset,← size,List.take_left,front,List.length_take_of_le le]
  · rintro ⟨bound,xs,⟨fit,trace⟩,rfl⟩
    obtain ⟨first,last⟩ := PaymentCuts.split fit i
    obtain ⟨front,back⟩ := PaymentCuts.cut trace i
    exact ⟨bound,PaymentCuts.bound trace i,⟨_,first,front⟩,⟨_,last,back⟩⟩

theorem nodup : (offsets render rows flat i).Nodup := by
  unfold offsets
  split
  · exact List.Nodup.sublist List.filter_sublist List.nodup_range
  · simp

theorem forced_iff :
    offsets render rows flat i = [j] ↔ i ≤ rows.length ∧
      (∃ xs, Match render rows flat xs) ∧ ∀ xs, Match render rows flat xs → offset render xs i = j := by
  constructor
  · intro eq
    obtain ⟨bound,xs,hit,_⟩ := mem_iff.mp (show j ∈ offsets render rows flat i by simp [eq])
    refine ⟨bound,⟨xs,hit⟩,?_⟩
    intro ys ok
    have mem : offset render ys i ∈ offsets render rows flat i := mem_iff.mpr ⟨bound,ys,ok,rfl⟩
    rwa [eq,List.mem_singleton] at mem
  · rintro ⟨bound,⟨xs,ok⟩,same⟩
    refine BranchIndex.only (mem_iff.mpr ⟨bound,xs,ok,same xs ok⟩) ?_ nodup
    intro k mem
    obtain ⟨_,ys,fit,rfl⟩ := mem_iff.mp mem
    exact same ys fit

/-- A disagreement at a boundary always gives two different histories.
    The converse requires unique decoding of each individual batch. -/
theorem ambiguous_iff (faithful : ∀ x y, render x = render y ↔ x = y) :
    ambiguous render rows flat = true ↔
      ∃ i, 0 < i ∧ i < rows.length ∧
        ∃ j ∈ offsets render rows flat i, ∃ k ∈ offsets render rows flat i, j ≠ k := by
  rw [PaymentPartition.ambiguous_iff]
  constructor
  · rintro ⟨xs,ys,left,right,ne⟩
    have len := PaymentCuts.size left.1
    have more := PaymentCuts.size right.1
    apply Classical.byContradiction
    intro absent
    apply ne
    apply PaymentCuts.equal faithful (len.symm.trans more) (left.2.trans right.2.symm)
    intro i le
    by_cases zero : i = 0
    · simp [offset,zero]
    by_cases last : i = rows.length
    · rw [offset,offset,List.take_of_length_le (by omega : xs.length ≤ i),
        List.take_of_length_le (by omega : ys.length ≤ i),left.2,right.2]
    have within : i ≤ rows.length := by omega
    apply Classical.byContradiction
    intro diff
    exact absent ⟨i,by omega,by omega,_,mem_iff.mpr ⟨within,xs,left,rfl⟩,
      _,mem_iff.mpr ⟨within,ys,right,rfl⟩,diff⟩
  · rintro ⟨i,_,_,j,h,k,g,ne⟩
    obtain ⟨_,xs,left,rfl⟩ := mem_iff.mp h
    obtain ⟨_,ys,right,rfl⟩ := mem_iff.mp g
    exact ⟨xs,ys,left,right,fun eq => ne (congrArg (fun zs => offset render zs i) eq)⟩

end SoraSwap.PaymentBoundaries
