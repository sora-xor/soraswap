/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubRanges

/-! Preflight for the fixed-capacity vector. The two neighbors of the
lower bound determine exactly when an edit needs another slot. -/
namespace SoraSwap.CodeC10ScrubRangesSlots
open CodeC10Region (Region)
open CodeC10ScrubRanges (Canonical cons insert remove update slots neighbors needs)

variable {xs : List Region} {a r : Region}

theorem neighborsBefore (lt : a.start < r.start) (xs : List Region) :
    neighbors r.start (a::xs) =
      ((neighbors r.start xs).1.or (some a),(neighbors r.start xs).2) := by
  simp [neighbors,lt,List.getLast?_cons]

theorem neighborsAfter (le : r.start ≤ a.start) (xs : List Region) :
    neighbors r.start (a::xs) = (none,some a) := by
  have h := Nat.not_lt_of_ge le
  simp [neighbors,h]

theorem neighborsCross (lt : a.start < r.start) (after : ∀ x ∈ xs, r.start ≤ x.start) :
    (neighbors r.start (a::xs)).1 = some a := by
  rw [neighborsBefore lt]
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [neighborsAfter (after x List.mem_cons_self)]
    rfl

theorem needInsertEarly (lt : a.start < a.stop) (before : a.stop < r.start) (xs : List Region) :
    needs (a::xs) r true = needs xs r true := by
  have lo : a.start < r.start := by omega
  have prev : ¬ r.start ≤ a.stop := by omega
  simp only [needs,neighborsBefore lo,slots]
  cases (neighbors r.start xs).1 <;> simp [Option.or,prev]

theorem needRemoveEarly (lt : a.start < a.stop) (before : a.stop ≤ r.start)
    (pos : r.start < r.stop) (xs : List Region) :
    needs (a::xs) r false = needs xs r false := by
  have lo : a.start < r.start := by omega
  have prev : ¬ r.stop < a.stop := by omega
  simp only [needs,neighborsBefore lo,slots]
  cases (neighbors r.start xs).1 <;> simp [Option.or,prev]

theorem joined (h : Canonical (a::xs)) (left : r.start ≤ a.stop)
    (right : a.start ≤ r.stop) : needs (a::xs) r true = false := by
  by_cases lt : a.start < r.start
  · have rest : ∀ x ∈ xs, r.start ≤ x.start := by
      intro x mem
      exact Nat.le_trans left (Nat.le_of_lt ((cons.mp h).2.1 x mem))
    simp [needs,slots,neighborsCross lt rest,left]
  · simp [needs,slots,neighborsAfter (Nat.le_of_not_lt lt),right]

theorem splitSlot (h : Canonical (a::xs)) (later : r.start < a.stop)
    (pos : r.start < r.stop) :
    needs (a::xs) r false = decide (a.start < r.start ∧ r.stop < a.stop) := by
  by_cases lt : a.start < r.start
  · have rest : ∀ x ∈ xs, r.start ≤ x.start := by
      intro x mem
      exact Nat.le_of_lt (Nat.lt_trans later ((cons.mp h).2.1 x mem))
    simp [needs,slots,neighborsCross lt rest,pos,lt]
  · simp [needs,slots,neighborsAfter (Nat.le_of_not_lt lt),lt]

theorem insertBound (xs : List Region) (r : Region) : (insert xs r).length ≤ xs.length + 1 := by
  induction xs generalizing r with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [CodeC10ScrubRanges.insert]
    split
    · exact Nat.succ_le_succ (ih r)
    split
    · exact Nat.le_refl _
    · exact Nat.le.step (ih _)

theorem removeBound (xs : List Region) (r : Region) : (remove xs r).length ≤ xs.length + 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [remove]
    simp only [List.length_cons]
    split
    · simp
    split
    · exact Nat.succ_le_succ ih
    split
    · exact Nat.le_refl _
    split
    · exact Nat.succ_le_succ ih
    split
    · simp
    · omega

theorem removeLater (after : ∀ x ∈ xs, r.start ≤ x.start) :
    (remove xs r).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have lo := after a List.mem_cons_self
    have tail := ih (List.forall_mem_cons.mp after).2
    rw [remove]
    simp only [List.length_cons]
    split
    · exact Nat.le_refl _
    split
    · exact Nat.succ_le_succ tail
    split
    · omega
    split
    · omega
    split
    · exact Nat.le_refl _
    · omega

def Exact (used old : Nat) (grow : Bool) :=
  if grow then used = old + 1 else used ≤ old

theorem Exact.succ {used old : Nat} {grow : Bool} (h : Exact used old grow) :
    Exact (used+1) (old+1) grow := by
  cases grow <;> simp [Exact] at * <;> assumption

theorem inserting (h : Canonical xs) (pos : r.start < r.stop) :
    Exact (insert xs r).length xs.length (needs xs r true) := by
  induction xs with
  | nil => simp [Exact,needs,neighbors,slots,pos,CodeC10ScrubRanges.insert]
  | cons a xs ih =>
    obtain ⟨lt,_,rest⟩ := cons.mp h
    rw [CodeC10ScrubRanges.insert]
    split
    · rename_i early
      rw [needInsertEarly lt early]
      exact (ih rest).succ
    split
    · rename_i late
      have lo : r.start ≤ a.start := by omega
      have miss : ¬ a.start ≤ r.stop := by omega
      simp [Exact,needs,slots,pos,neighborsAfter lo,miss]
    · rw [joined h (by omega) (by omega)]
      exact insertBound _ _

theorem removing (h : Canonical xs) (pos : r.start < r.stop) :
    Exact (remove xs r).length xs.length (needs xs r false) := by
  induction xs with
  | nil => simp [Exact,needs,neighbors,slots,remove]
  | cons a xs ih =>
    obtain ⟨lt,prior,rest⟩ := cons.mp h
    rw [remove]
    split
    · have lo : r.start ≤ a.start := by omega
      simp [Exact,needs,slots,neighborsAfter lo]
    split
    · rename_i early
      rw [needRemoveEarly lt early pos]
      exact (ih rest).succ
    rw [splitSlot h (by omega) pos]
    split
    · rename_i sp
      simp [Exact,sp.1,sp.2]
    rename_i no
    rw [show decide (a.start < r.start ∧ r.stop < a.stop) = false by simp only [decide_eq_false_iff_not,no,not_false_eq_true]]
    split
    · apply Nat.succ_le_succ
      apply removeLater
      intro x mem
      have := prior x mem
      omega
    split
    · exact Nat.le_refl _
    · exact removeBound _ _

theorem preflight (h : Canonical xs) (r : Region) (secret : Bool) :
    Exact (update xs r secret).length xs.length (needs xs r secret) := by
  rw [update]
  split
  · rename_i pos
    cases secret
    · exact removing h pos
    · exact inserting h pos
  · rename_i bad
    simp [Exact,needs,bad]

theorem reserve (h : Canonical xs) (r : Region) (secret : Bool) :
    needs xs r secret ↔ (update xs r secret).length = xs.length + 1 := by
  have result := preflight h r secret
  unfold Exact at result
  split at result
  · rename_i yes
    exact iff_of_true yes result
  · rename_i no
    exact iff_of_false no (by omega)

theorem fits (h : Canonical xs) (r : Region) (secret : Bool) {capacity : Nat}
    (room : xs.length ≤ capacity) :
    (update xs r secret).length ≤ capacity ↔ (needs xs r secret → xs.length < capacity) := by
  have result := preflight h r secret
  unfold Exact at result
  split at result
  · rename_i yes
    simp only [yes,true_implies,result]
    omega
  · rename_i no
    exact iff_of_true (Nat.le_trans result room) (fun grow => False.elim (no grow))

end SoraSwap.CodeC10ScrubRangesSlots
