/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagRegisters
import SoraSwap.CodeC10TagIntersect

/-! Tag propagation and privacy checks. These decisions precede the
ordinary owner's addressability and frame checks. A successful decision
by itself grants no memory access. -/
namespace SoraSwap.CodeC10TagMemory
open CodeC10ScrubRanges (Covered Canonical)
open CodeC10Region (Region)
open CodeC10TagIntersect (count hit empty full)
open CodeC10WordMemory (window)
open CodeC10ScrubState (Image)

def join (zk : Bool) (tags : Nat → Bool) (x y : Nat) : Option Bool :=
  if zk then some (tags x || tags y) else none

def unary (zk : Bool) (tags : Nat → Bool) (x : Nat) : Option Bool :=
  if zk then some (tags x) else none

def permit (zk : Bool) (tags : Nat → Bool) (ids : List Nat) :=
  !(zk && ids.any tags)

def stack (top addr len : Nat) := decide (0x300000 ≤ addr ∧ addr+len ≤ top)

def load (zk : Bool) (xs : List Region) (top addr len : Nat) : Option Bool :=
  if !zk then some false
  else if addr+len < 2^64 then
    let n := count xs ⟨addr,addr+len⟩
    if n = 0 then some false
    else if n = len ∧ stack top addr len then some true
    else none
  else none

def publicRead (zk : Bool) (xs : List Region) (addr len : Nat) : Bool :=
  !zk || xs.isEmpty || (decide (addr+len < 2^64) && !hit xs ⟨addr,addr+len⟩)

def spill (zk tag : Bool) (top addr len : Nat) :=
  !zk || !tag || (decide (addr+len < 2^64) && stack top addr len)

def Clear (xs : List Region) (a len : Nat) :=
  ∀ i, a ≤ i → i < a+len → ¬Covered xs i

def Secret (xs : List Region) (a len : Nat) :=
  ∀ i, a ≤ i → i < a+len → Covered xs i

variable {xs : List Region} {top a n : Nat} {s t : Image}

theorem permitted {ts : Nat → Bool} {ids : List Nat} :
    permit true ts ids ↔ ∀ i ∈ ids, ts i = false := by
  simp [permit,List.any_eq_false]

theorem spills : spill true true top a n ↔
    a+n < 2^64 ∧ 0x300000 ≤ a ∧ a+n ≤ top := by
  simp [spill,stack]

theorem clear (ok : Canonical xs) :
    load true xs top a n = some false ↔ a+n < 2^64 ∧ Clear xs a n := by
  by_cases fits : a+n < 2^64
  · have zero : count xs ⟨a,a+n⟩ = 0 ↔ Clear xs a n := empty ok fits
    simp only [load,Bool.not_true,Bool.false_eq_true,ite_false,fits,ite_true,true_and]
    split
    · exact iff_of_true rfl (zero.mp (by assumption))
    · exact iff_of_false (by split <;> simp) (mt zero.mpr (by assumption))
  · simp [load,fits]

theorem hidden (ok : Canonical xs) :
    load true xs top a n = some true ↔
    a+n < 2^64 ∧ 0 < n ∧ 0x300000 ≤ a ∧ a+n ≤ top ∧ Secret xs a n := by
  by_cases fits : a+n < 2^64
  · have all : count xs ⟨a,a+n⟩ = n ↔ Secret xs a n := by
      have h := full (r := ⟨a,a+n⟩) ok fits
      simpa only [Nat.add_sub_cancel_left,Secret] using h
    simp only [load,Bool.not_true,Bool.false_eq_true,ite_false,fits,ite_true,true_and,
      stack,decide_eq_true_eq,← all]
    constructor
    · intro go
      split at go
      · contradiction
      · split at go
        · rename_i h
          exact ⟨by omega,h.2.1,h.2.2,h.1⟩
        · contradiction
    · rintro ⟨pos,lo,hi,num⟩
      rw [ite_eq_right (by omega),ite_eq_left ⟨num,lo,hi⟩]
  · simp [load,fits]

theorem inspected (ok : Canonical xs) :
    publicRead true xs a n ↔ xs = [] ∨ (a+n < 2^64 ∧ Clear xs a n) := by
  have no : hit xs ⟨a,a+n⟩ = false ↔ Clear xs a n := by
    rw [← Bool.not_eq_true,CodeC10TagIntersect.intersects ok]
    simp [Clear]
  simp [publicRead,no]

theorem mixed (ok : Canonical xs) {i j : Nat} (li : a ≤ i) (hi : i < a+n)
    (lj : a ≤ j) (hj : j < a+n) (one : Covered xs i) (two : ¬Covered xs j) :
    load true xs top a n = none := by
  cases eq : load true xs top a n with
  | none => rfl
  | some tag =>
    cases tag
    · exact False.elim ((clear ok |>.mp eq).2 i li hi one)
    · exact False.elim (two ((hidden ok |>.mp eq).2.2.2.2 j lj hj))

theorem opaqueHeap (ok : Canonical xs) (heap : a < 0x300000)
    {i : Nat} (lo : a ≤ i) (hi : i < a+n) (tag : Covered xs i) :
    load true xs top a n = none := by
  cases eq : load true xs top a n with
  | none => rfl
  | some result =>
    cases result
    · exact False.elim ((clear ok |>.mp eq).2 i lo hi tag)
    · exact False.elim (Nat.not_le.mpr heap ((hidden ok |>.mp eq).2.2.1))

end SoraSwap.CodeC10TagMemory
