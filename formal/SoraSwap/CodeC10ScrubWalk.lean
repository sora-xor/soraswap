/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubRanges
import SoraSwap.CodeC10OwnerMap

/-! Reproduce next_after on each pass over the immutable labels. Every
range is visited in order, both in preflight and during zeroing. -/
namespace SoraSwap.CodeC10ScrubWalk
open CodeC10Region (Region Memory inside)
open CodeC10ScrubRanges (Canonical Covered)
open CodeC10OwnerMap (Map)

def next (xs : List Region) (last : Option Nat) : Option Region :=
  match last with
  | none => xs.head?
  | some i => (xs.dropWhile (fun r => decide (r.start ≤ i))).head?

def walk (xs : List Region) : Nat → Option Nat → List Region
  | 0,_ => []
  | n+1,p => match next xs p with
    | none => []
    | some r => r :: walk xs n (some r.start)

def visit (xs : List Region) := walk xs xs.length none

variable {r s : Region} {xs : List Region} {i n : Nat} {x : Map} {m : Memory}

theorem tail (h : Canonical (r::xs)) : Canonical xs := by
  exact ⟨fun _ h' => h.1 _ (List.mem_cons_of_mem _ h'),(List.pairwise_cons.mp h.2).2⟩

theorem before (h : Canonical (r::xs)) (mem : s ∈ xs) : r.start < s.start :=
  Nat.lt_trans (h.1 _ List.mem_cons_self) ((List.pairwise_cons.mp h.2).1 s mem)

theorem head (h : Canonical (r::xs)) : next (r::xs) (some r.start) = next xs none := by
  cases xs with
  | nil => simp [next]
  | cons s ss =>
    have lt := before h (s := s) List.mem_cons_self
    simp [next,Nat.not_le.mpr lt]

theorem member {p : Option Nat} (go : next xs p = some s) : s ∈ xs := by
  cases p with
  | none => exact List.mem_of_mem_head? go
  | some i =>
    unfold next at go
    have seen : s ∈ xs.dropWhile (fun r => decide (r.start ≤ i)) := List.mem_of_mem_head? go
    have he : s ∈ xs.takeWhile (fun r => decide (r.start ≤ i)) ++ xs.dropWhile (fun r => decide (r.start ≤ i)) :=
      List.mem_append.mpr (.inr seen)
    rwa [List.takeWhile_append_dropWhile] at he

theorem advance (h : Canonical (r::xs)) (lt : r.start ≤ i) (n : Nat) :
    walk (r::xs) n (some i) = walk xs n (some i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq : next (r::xs) (some i) = next xs (some i) := by simp [next,lt]
    rw [walk,walk,eq]
    cases go : next xs (some i) with
    | none => rfl
    | some s => simp only [ih (Nat.le_of_lt (before h (member go)))]

theorem initial (h : Canonical (r::xs)) (n : Nat) :
    walk (r::xs) n (some r.start) = walk xs n none := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [walk,walk,head h]
    cases go : next xs none with
    | none => rfl
    | some s => simp only [advance h (Nat.le_of_lt (before h (member go))) n]

theorem exactOrder (h : Canonical xs) : visit xs = xs := by
  unfold visit
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    change r :: walk (r::xs) xs.length (some r.start) = r::xs
    rw [initial h,ih (tail h)]

theorem unique (h : Canonical xs) (hr : r ∈ xs) (hs : s ∈ xs)
    (a : r.start ≤ i ∧ i < r.stop) (b : s.start ≤ i ∧ i < s.stop) : r = s := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    have first := (List.pairwise_cons.mp h.2).1
    rcases List.mem_cons.mp hr with same | left
    · rcases List.mem_cons.mp hs with same' | right
      · exact same.trans same'.symm
      · subst r
        have := first _ right
        omega
    · rcases List.mem_cons.mp hs with same | right
      · subst s
        have := first _ left
        omega
      · exact ih (tail h) left right

def fits (x : Map) (size : Nat) (r : Region) :=
  r.start < r.stop ∧
    ((0x100000 ≤ r.start ∧ r.stop ≤ 0x100000 + x.heap) ∨
     (0x300000 ≤ r.start ∧ r.stop ≤ x.top)) ∧ r.stop ≤ size

instance (x : Map) (size : Nat) (r : Region) : Decidable (fits x size r) := by
  unfold fits
  infer_instance

def validate (x : Map) (size : Nat) (xs : List Region) :=
  (visit xs).all (fun r => decide (fits x size r))

def clear (m : Memory) (r : Region) : Memory := fun i => if inside r i then 0 else m i

def erase (m : Memory) (xs : List Region) := (visit xs).foldl clear m

theorem validated (h : Canonical xs) : validate x n xs ↔ ∀ r ∈ xs, fits x n r := by
  simp [validate,exactOrder h,List.all_eq_true]

theorem location (h : Canonical xs) (ok : validate x n xs) (secret : Covered xs i) :
    i < n ∧ ((0x100000 ≤ i ∧ i < 0x100000 + x.heap) ∨ (0x300000 ≤ i ∧ i < x.top)) := by
  obtain ⟨t,mem,lo,hi⟩ := secret
  obtain ⟨_,space,last⟩ := (validated h).mp ok t mem
  omega

theorem erased (h : Canonical xs) (secret : Covered xs i) : erase m xs i = 0 := by
  unfold erase
  rw [exactOrder h]
  suffices all : ∀ l : List Region, ∀ k : Memory, k i = 0 ∨ Covered l i → l.foldl clear k i = 0 by
    exact all _ _ (.inr secret)
  intro l
  induction l with
  | nil =>
    rintro k (zero | ⟨_,mem,_⟩)
    · exact zero
    · contradiction
  | cons a l ih =>
    intro k go
    apply ih
    by_cases hit : a.start ≤ i ∧ i < a.stop
    · exact .inl (by simp [clear,inside,hit.1,hit.2])
    rcases go with zero | ⟨b,mem,lo,hi⟩
    · exact .inl (by simp [clear,zero])
    · rcases List.mem_cons.mp mem with rfl | mem'
      · exact (hit ⟨lo,hi⟩).elim
      · exact .inr ⟨b,mem',lo,hi⟩

theorem kept (h : Canonical xs) (visible : ¬Covered xs i) : erase m xs i = m i := by
  unfold erase
  rw [exactOrder h]
  clear h
  induction xs generalizing m with
  | nil => rfl
  | cons a l ih =>
    have miss : ¬(a.start ≤ i ∧ i < a.stop) := fun b => visible ⟨a,List.mem_cons_self,b⟩
    have rest : ¬Covered l i := by
      rintro ⟨r,mem,hit⟩
      exact visible ⟨r,List.mem_cons_of_mem _ mem,hit⟩
    have away : inside a i = false := by simp [inside]; omega
    rw [List.foldl_cons,ih rest,clear,ite_eq_right (by simp [away])]

theorem identical (h : Canonical xs) {l : Memory} (eq : ∀ j, ¬Covered xs j → m j = l j) :
    erase m xs = erase l xs := by
  funext j
  by_cases secret : Covered xs j
  · rw [erased h secret,erased h secret]
  · rw [kept h secret,kept h secret,eq j secret]

end SoraSwap.CodeC10ScrubWalk
