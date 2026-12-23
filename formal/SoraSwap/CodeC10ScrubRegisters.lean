/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ControlStep

/-! Scrub tagged general purpose registers in index order. A cleared bit
only describes an already-zero word. Index zero is never edited. -/
namespace SoraSwap.CodeC10ScrubRegisters
open CodeC10ControlStep (Bank)

structure File where
  words : Bank
  tags : Nat → Bool
  dirty : Bool

def clear (f : File) (i : Nat) : File :=
  if f.tags i then
    let written := {f with words := fun j => if j = i then 0 else f.words j}
    {written with tags := fun j => if j = i then false else f.tags j, dirty := true}
  else f

def through (f : File) : Nat → File
  | 0 => f
  | n+1 => clear (through f n) (n+1)

def scrub (f : File) := through f 31

def hasPrivate (f : File) := (List.range 32).any f.tags

def secret (f : File) (i : Nat) := 0 < i ∧ i < 32 ∧ f.tags i = true

def valid (f : File) := f.words 0 = 0 ∧ f.tags 0 = false

instance (f : File) : Decidable (valid f) := by unfold valid; infer_instance

variable {f g : File} {i j n : Nat}

theorem fresh (f : File) (n i : Nat) :
    let touched := 0 < i ∧ i ≤ n ∧ f.tags i = true
    (through f n).words i = (if touched then 0 else f.words i) ∧
    (through f n).tags i = (if touched then false else f.tags i) := by
  dsimp only
  induction n with
  | zero => simp [through]; omega
  | succ n ih =>
    by_cases eq : i = n+1
    · subst i
      simp only [through,clear,ih.2,Nat.not_succ_le_self,Nat.lt_add_one_iff,
        Nat.zero_le,Nat.le_refl,true_and,false_and,ite_false]
      cases h : f.tags (n+1)
      · simpa [h] using ih
      · simp
    · have same : i ≤ n+1 ↔ i ≤ n := by omega
      rw [through,clear]
      split <;> simp [eq,same,ih.1,ih.2]

theorem dirty (f : File) (n : Nat) :
    (through f n).dirty ↔ f.dirty ∨ ∃ i, 0 < i ∧ i ≤ n ∧ f.tags i := by
  induction n with
  | zero => simp [through]; omega
  | succ n ih =>
    have read : (through f n).tags (n+1) = f.tags (n+1) := by simp [(fresh f n (n+1)).2]
    rw [through,clear,read]
    split
    · rename_i hit
      exact ⟨fun _ => .inr ⟨n+1,by omega,by omega,hit⟩,fun _ => rfl⟩
    · rename_i miss
      rw [ih]
      constructor
      · rintro (go | ⟨i,lo,hi,t⟩)
        · exact .inl go
        · exact .inr ⟨i,lo,by omega,t⟩
      · rintro (go | ⟨i,lo,hi,t⟩)
        · exact .inl go
        · have away : i ≠ n+1 := by rintro rfl; contradiction
          exact .inr ⟨i,lo,by omega,t⟩

theorem erased (hit : secret f i) : (scrub f).words i = 0 :=
  (fresh f 31 i).1.trans (ite_eq_left ⟨hit.1,Nat.le_of_lt_succ hit.2.1,hit.2.2⟩)

theorem kept (miss : ¬secret f i) : (scrub f).words i = f.words i :=
  (fresh f 31 i).1.trans (ite_eq_right fun h => miss ⟨h.1,Nat.lt_succ_of_le h.2.1,h.2.2⟩)

theorem empty (ok : valid f) (index : i < 32) : (scrub f).tags i = false := by
  rw [scrub,(fresh f 31 i).2]
  by_cases zero : i = 0
  · subst i
    simp [ok.2]
  · have lo : 0 < i := by omega
    have hi : i ≤ 31 := by omega
    cases f.tags i <;> simp [lo,hi]

theorem noneLeft (ok : valid f) : hasPrivate (scrub f) = false := by
  simp only [hasPrivate,List.any_eq_false,List.mem_range]
  intro k lt
  simp [empty ok lt]

theorem identical (tags : f.tags = g.tags) (eq : ∀ i, ¬secret f i → f.words i = g.words i) :
    (scrub f).words = (scrub g).words := by
  funext k
  have iff : secret f k ↔ secret g k := by rw [secret,secret,tags]
  by_cases old : secret f k
  · rw [erased old,erased (iff.mp old)]
  · rw [kept old,kept (mt iff.mpr old),eq k old]

end SoraSwap.CodeC10ScrubRegisters
