/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubRangesWalk

/-! Read-side privacy queries over the IVM's disjoint intervals. Both
queries begin at lower_bound and roll back only for a strictly overlapping
predecessor. Compare the resulting saturating sum with a bytewise tally. -/
namespace SoraSwap.CodeC10TagIntersect
open CodeC10Region (Region inside)
open CodeC10ScrubRanges (Canonical Covered cons coveredCons)
open CodeC10ScrubRangesWalk (first rollback beginAt skip)

def overlap (a r : Region) : Nat :=
  min a.stop r.stop - max a.start r.start

def scan (r : Region) : List Region → Nat → Nat
  | [],n => n
  | a::xs,n =>
    if a.start ≥ r.stop then n
    else scan r xs (min (2^64-1) (n + overlap a r))

def count (xs : List Region) (r : Region) : Nat :=
  if r.start ≥ r.stop then 0 else scan r (xs.drop (first xs r false)) 0

def hit (xs : List Region) (r : Region) : Bool :=
  if r.start ≥ r.stop then false
  else xs[first xs r false]?.any (fun a => a.start < r.stop && a.stop > r.start)

def weight (xs : List Region) (r : Region) : Nat :=
  (xs.map (fun a => overlap a r)).sum

def tagged (xs : List Region) (i : Nat) : Bool :=
  xs.any (fun a => inside a i)

def tally (xs : List Region) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally xs lo n + if tagged xs (lo+n) then 1 else 0

variable {xs : List Region} {a r : Region} {lo i n : Nat}

theorem marked : tagged xs i ↔ Covered xs i := by
  simp [tagged,inside,Covered]

theorem added : weight (a::xs) r = overlap a r + weight xs r := by
  simp [weight]

theorem vacant (endBefore : r.stop ≤ r.start) : weight xs r = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [added,ih,overlap]
    omega

theorem after (later : ∀ a ∈ xs, r.stop ≤ a.start) : weight xs r = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨left,right⟩ := List.forall_mem_cons.mp later
    rw [added,ih right,overlap]
    omega

theorem increment (h : Canonical xs) (le : lo ≤ i) :
    weight xs ⟨lo,i+1⟩ = weight xs ⟨lo,i⟩ + if tagged xs i then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨_,order,rest⟩ := cons.mp h
    rw [added,added,ih rest]
    by_cases contains : a.start ≤ i ∧ i < a.stop
    · have yes := marked.mpr (coveredCons.mpr (.inl contains) : Covered (a::xs) i)
      have no : ¬tagged xs i := by
        intro tag
        obtain ⟨x,here,start,_⟩ := marked.mp tag
        have := order x here
        omega
      rw [ite_eq_left yes,ite_eq_right no]
      simp only [overlap]
      omega
    · have eq : tagged (a::xs) i = tagged xs i := by
        apply Bool.eq_iff_iff.mpr
        rw [marked,coveredCons,marked,or_iff_right contains]
      have size : overlap a ⟨lo,i+1⟩ = overlap a ⟨lo,i⟩ := by
        simp only [overlap]
        omega
      rw [eq,size,Nat.add_assoc]

theorem bytes (h : Canonical xs) (r : Region) :
    weight xs r = tally xs r.start (r.stop-r.start) := by
  have eq (lo n : Nat) : weight xs ⟨lo,lo+n⟩ = tally xs lo n := by
    induction n with
    | zero => exact vacant (Nat.le_refl _)
    | succ n ih =>
      rw [Nat.add_succ,increment h (Nat.le_add_right _ _),ih,tally]
  by_cases le : r.start ≤ r.stop
  · simpa only [Nat.add_sub_of_le le] using eq r.start (r.stop-r.start)
  · rw [vacant (by omega),Nat.sub_eq_zero_of_le (by omega),tally]

theorem tallyBound (xs : List Region) (lo n : Nat) : tally xs lo n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [tally]; split <;> omega

theorem extent (h : Canonical xs) (r : Region) : weight xs r ≤ r.stop - r.start := by
  rw [bytes h]
  exact tallyBound _ _ _

theorem scanned (h : Canonical xs) (room : n + weight xs r < 2^64) :
    scan r xs n = n + weight xs r := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨lt,order,rest⟩ := cons.mp h
    rw [scan]
    split
    · rename_i endEarly
      rw [after]
      · rfl
      · rw [List.forall_mem_cons]
        refine ⟨endEarly,?_⟩
        intro x mem
        have := order x mem
        omega
    · rw [added] at room ⊢
      have small : n + overlap a r ≤ 2^64-1 := by omega
      rw [Nat.min_eq_right small,ih rest (by omega),Nat.add_assoc]

theorem positioned (h : Canonical xs) (r : Region) :
    Canonical (xs.drop (first xs r false)) ∧
    weight (xs.drop (first xs r false)) r = weight xs r := by
  induction xs with
  | nil => exact ⟨h,rfl⟩
  | cons a xs ih =>
    obtain ⟨lt,_,rest⟩ := cons.mp h
    cases back : rollback r false a with
    | true =>
      rw [beginAt h back,List.drop_zero]
      exact ⟨h,rfl⟩
    | false =>
      have endBefore : a.stop ≤ r.start := by simpa [rollback] using back
      have gap : overlap a r = 0 := by unfold overlap; omega
      simp only [skip lt back,List.drop_succ_cons,added,gap,Nat.zero_add]
      exact ih rest

theorem summed (h : Canonical xs) (limit : r.stop < 2^64) :
    count xs r = weight xs r := by
  rw [count]
  split
  · exact (vacant (by assumption)).symm
  · have total := extent h r
    obtain ⟨valid,eq⟩ := positioned h r
    rw [scanned valid (by omega),eq,Nat.zero_add]

theorem counted (h : Canonical xs) (limit : r.stop < 2^64) :
    count xs r = tally xs r.start (r.stop-r.start) :=
  (summed h limit).trans (bytes h r)

theorem bound (h : Canonical xs) (limit : r.stop < 2^64) :
    count xs r ≤ r.stop - r.start := by
  rw [summed h limit]
  exact extent h r

theorem extend {p : Nat → Prop} :
    (∀ i, lo ≤ i → i < lo + (n+1) → p i) ↔
    (∀ i, lo ≤ i → i < lo + n → p i) ∧ p (lo+n) := by
  constructor
  · exact fun all => ⟨fun i l u => all i l (by omega), all _ (by omega) (by omega)⟩
  · rintro ⟨prior,last⟩ i l u
    by_cases eq : i = lo + n
    · exact eq.symm ▸ last
    · exact prior i l (by omega)

theorem zeroTally :
    tally xs lo n = 0 ↔ ∀ i, lo ≤ i → i < lo + n → ¬Covered xs i := by
  induction n with
  | zero =>
    refine ⟨fun _ i l u => ?_,fun _ => rfl⟩
    omega
  | succ n ih =>
    rw [extend,tally,Nat.add_eq_zero_iff,ih]
    by_cases tag : tagged xs (lo+n)
    · simp [tag,marked.mp tag]
    · simp [tag,mt marked.mpr tag]

theorem completeTally :
    tally xs lo n = n ↔ ∀ i, lo ≤ i → i < lo + n → Covered xs i := by
  induction n with
  | zero =>
    refine ⟨fun _ i l u => ?_,fun _ => rfl⟩
    omega
  | succ n ih =>
    rw [extend,tally,← ih]
    have small := tallyBound xs lo n
    by_cases tag : tagged xs (lo+n)
    · simp [tag,marked.mp tag]
    · simp [tag,mt marked.mpr tag]
      omega

theorem empty (h : Canonical xs) (limit : r.stop < 2^64) :
    count xs r = 0 ↔ ∀ i, r.start ≤ i → i < r.stop → ¬Covered xs i := by
  rw [counted h limit,zeroTally]
  exact forall_congr' fun i => imp_congr_right fun l =>
    imp_congr_left (by omega)

theorem full (h : Canonical xs) (limit : r.stop < 2^64) :
    count xs r = r.stop - r.start ↔ ∀ i, r.start ≤ i → i < r.stop → Covered xs i := by
  rw [counted h limit,completeTally]
  exact forall_congr' fun i => imp_congr_right fun l =>
    imp_congr_left (by omega)

theorem intersects (h : Canonical xs) :
    hit xs r ↔ ∃ i, r.start ≤ i ∧ i < r.stop ∧ Covered xs i := by
  by_cases gap : r.start ≥ r.stop
  · constructor
    · simp [hit,gap]
    · rintro ⟨i,left,right,_⟩
      omega
  induction xs with
  | nil => simp [hit,Covered]
  | cons a xs ih =>
    obtain ⟨lt,order,rest⟩ := cons.mp h
    cases back : rollback r false a with
    | true =>
      have active : r.start < a.stop := by simpa [rollback] using back
      simp only [hit,ite_eq_right gap,beginAt h back,List.getElem?_cons_zero,
        Option.any_some,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨early,_⟩
        exact ⟨max r.start a.start,by omega,by omega,
          coveredCons.mpr (.inl ⟨by omega,by omega⟩)⟩
      · rintro ⟨i,left,right,found⟩
        refine ⟨?_,active⟩
        rcases coveredCons.mp found with prior | ⟨x,mem,lo,_⟩
        · omega
        · have := order x mem
          omega
    | false =>
      have endBefore : a.stop ≤ r.start := by simpa [rollback] using back
      have eq : hit (a::xs) r = hit xs r := by simp [hit,skip lt back]
      rw [eq,ih rest]
      constructor
      · rintro ⟨i,left,right,found⟩
        exact ⟨i,left,right,coveredCons.mpr (.inr found)⟩
      · rintro ⟨i,left,right,found⟩
        refine ⟨i,left,right,?_⟩
        exact (coveredCons.mp found).resolve_left (by omega)

theorem positive (h : Canonical xs) (limit : r.stop < 2^64) :
    hit xs r ↔ 0 < count xs r := by
  rw [intersects h,Nat.pos_iff_ne_zero,ne_eq,empty h limit]
  simp

end SoraSwap.CodeC10TagIntersect
