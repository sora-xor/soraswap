/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubRangesSlots

/-! Recover the untouched prefix by the same partition as lower_bound,
step back at most one predecessor, then scan the editable suffix. -/
namespace SoraSwap.CodeC10ScrubRangesWalk
open CodeC10Region (Region)
open CodeC10ScrubRanges (Canonical cons insert remove update neighbors)
open CodeC10ScrubRangesSlots (neighborsBefore neighborsCross)

def lowerBound (xs : List Region) (start : Nat) :=
  (xs.takeWhile (fun x => x.start < start)).length

/-- Insertion coalesces touching ranges, removal selects only an
overlapping predecessor. -/
def rollback (r : Region) (secret : Bool) (a : Region) : Bool :=
  if secret then r.start ≤ a.stop else r.start < a.stop

def first (xs : List Region) (r : Region) (secret : Bool) : Nat :=
  let index := lowerBound xs r.start
  if index > 0 && (neighbors r.start xs).1.any (rollback r secret)
  then index - 1 else index

/-- Once the starting index has been chosen, the merge loop checks
only the left endpoint of the next interval against the running right
endpoint. -/
def merge : List Region → Region → List Region
  | [],r => [r]
  | a::xs,r =>
    if r.stop < a.start then r :: a :: xs
    else merge xs ⟨min a.start r.start,max a.stop r.stop⟩

def walk (xs : List Region) (r : Region) (secret : Bool) : List Region :=
  if r.start < r.stop then
    let index := first xs r secret
    let tail := xs.drop index
    xs.take index ++ (if secret then merge tail r else remove tail r)
  else xs

variable {xs : List Region} {a r : Region} {secret : Bool}

theorem noPrevious (zero : lowerBound xs r.start = 0) :
    (neighbors r.start xs).1 = none := by
  unfold lowerBound at zero
  have empty := List.length_eq_zero_iff.mp zero
  simp [neighbors,empty]

theorem skip (lt : a.start < a.stop) (early : rollback r secret a = false)
    (xs : List Region) :
    first (a::xs) r secret = first xs r secret + 1 := by
  have before : a.start < r.start := by
    cases secret <;> simp [rollback] at early <;> omega
  have index : lowerBound (a::xs) r.start = lowerBound xs r.start + 1 := by
    simp [lowerBound,before]
  simp only [first,index,neighborsBefore before]
  by_cases zero : lowerBound xs r.start = 0
  · simp [zero,noPrevious zero,Option.or,early]
  · have more : lowerBound xs r.start > 0 := by omega
    cases (neighbors r.start xs).1 with
    | none => simp [Option.or,early]
    | some left =>
      simp [Option.or,more]
      split <;> omega

theorem beginAt (h : Canonical (a::xs)) (hit : rollback r secret a) :
    first (a::xs) r secret = 0 := by
  by_cases before : a.start < r.start
  · have next : ∀ x ∈ xs, r.start ≤ x.start := by
      intro x mem
      have later := (cons.mp h).2.1 x mem
      cases secret <;> simp [rollback] at hit <;> omega
    have index : lowerBound (a::xs) r.start = 1 := by
      cases xs with
      | nil => simp [lowerBound,before]
      | cons x xs =>
        have after := Nat.not_lt_of_ge (next x List.mem_cons_self)
        simp [lowerBound,before,after]
    simp [first,index,neighborsCross before next,hit]
  · simp [first,lowerBound,before]

theorem merged (later : ∀ x ∈ xs, r.start ≤ x.stop) :
    merge xs r = insert xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    have lo := Nat.not_lt_of_ge (later a List.mem_cons_self)
    rw [merge,CodeC10ScrubRanges.insert,ite_eq_right lo]
    split
    · rfl
    · apply ih
      intro x mem
      have := later x (List.mem_cons_of_mem a mem)
      dsimp
      omega

theorem visits (h : Canonical xs) (r : Region) (secret : Bool) :
    walk xs r secret = update xs r secret := by
  by_cases pos : r.start < r.stop
  · induction xs with
    | nil => cases secret <;> rfl
    | cons a xs ih =>
      obtain ⟨lt,order,rest⟩ := cons.mp h
      cases hit : rollback r secret a with
      | true =>
        simp only [walk,update,beginAt h hit,pos,↓reduceIte,List.take_zero,List.drop_zero,List.nil_append]
        cases secret with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          apply merged
          simp [rollback] at hit
          rw [List.forall_mem_cons]
          refine ⟨hit,?_⟩
          intro x mem
          have := order x mem
          have := rest.1 x mem
          omega
      | false =>
        have eq : walk (a::xs) r secret = a :: walk xs r secret := by
          simp [walk,pos,skip lt hit]
        rw [eq,ih rest]
        cases secret with
        | true =>
          have early : a.stop < r.start := by simpa [rollback] using hit
          simp [update,pos,CodeC10ScrubRanges.insert,early]
        | false =>
          have early : a.stop ≤ r.start := by simpa [rollback] using hit
          have active : ¬ r.stop ≤ a.start := by omega
          simp [update,pos,remove,early,active]
  · simp [walk,update,pos]

def previous (xs : List Region) (index : Nat) :=
  if index = 0 then none else xs[index-1]?

theorem indexed (xs : List Region) (start : Nat) :
    neighbors start xs = (previous xs (lowerBound xs start),xs[lowerBound xs start]?) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases before : a.start < start
    · have len : lowerBound (a::xs) start = lowerBound xs start + 1 := by
        simp [lowerBound,before]
      have eq : neighbors start (a::xs) =
          ((neighbors start xs).1.or (some a),(neighbors start xs).2) := by
        exact neighborsBefore (r := ⟨start,start⟩) before xs
      rw [eq,len,ih]
      have small : lowerBound xs start ≤ xs.length := by
        unfold lowerBound
        exact (List.takeWhile_prefix _).length_le
      cases count : lowerBound xs start with
      | zero => simp [previous,Option.or]
      | succ n =>
        have bound : n < xs.length := by omega
        simp [previous,Option.or,List.getElem?_eq_getElem bound]
    · simp [neighbors,lowerBound,previous,before]

theorem position (xs : List Region) (r : Region) (secret : Bool) :
    let index := lowerBound xs r.start
    first xs r secret =
      if index > 0 && xs[index-1]?.any (rollback r secret)
      then index - 1 else index := by
  rw [first,indexed]
  cases lowerBound xs r.start <;> simp [previous]

theorem request (xs : List Region) (r : Region) (secret : Bool) :
    let index := lowerBound xs r.start
    CodeC10ScrubRanges.needs xs r secret =
      (decide (r.start < r.stop) &&
        if secret then
          !(index > 0 && xs[index-1]?.any (fun x => r.start ≤ x.stop)) &&
          !(xs[index]?.any (fun x => x.start ≤ r.stop))
        else
          index > 0 && xs[index-1]?.any (fun x => x.start < r.start && r.stop < x.stop)) := by
  rw [CodeC10ScrubRanges.needs,indexed]
  cases lowerBound xs r.start <;> cases secret <;> simp [previous,CodeC10ScrubRanges.slots]

theorem edited (h : Canonical xs) (r : Region) (secret : Bool) :
    Canonical (walk xs r secret) ∧
    (∀ i, CodeC10ScrubRanges.Covered (walk xs r secret) i ↔
      if r.start ≤ i ∧ i < r.stop then secret = true else CodeC10ScrubRanges.Covered xs i) ∧
    (CodeC10ScrubRanges.needs xs r secret ↔ (walk xs r secret).length = xs.length + 1) := by
  rw [visits h]
  exact ⟨CodeC10ScrubRanges.canonical h r secret,CodeC10ScrubRanges.covered h r secret,
    CodeC10ScrubRangesSlots.reserve h r secret⟩

end SoraSwap.CodeC10ScrubRangesWalk
