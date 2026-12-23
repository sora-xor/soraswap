/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueDecimal

/-! A count of zero denotes absence from the index. A positive count
with no stored sum selects the ordered replay. Releasing one charge
may leave an uncached entry even when the residual is small. -/
namespace SoraSwap.QueueCache

open QueueDecimal (Small narrow add scan Prefixes smaller safe plus)
open FeeDecimal (fits Fits)

structure Cell where
  count : Nat
  cached : Option Nat
  deriving DecidableEq

def empty : Cell := ⟨0,none⟩

def mark (q : Nat) := if q = 0 then 0 else 1

def cache (q : Nat) := if narrow q then some q else none

def insert (c : Cell) (q : Nat) :=
  if q = 0 then c else
  if c.count = 0 then ⟨1,cache q⟩ else
  ⟨c.count + 1,c.cached.bind fun v => (add v q).bind cache⟩

def remove (c : Cell) (q : Nat) :=
  if q = 0 then c else
  if c.count = 1 then empty else
  ⟨c.count - 1,c.cached.bind fun v =>
    if q ≤ v && fits (v - q) then some (v - q) else none⟩

def Valid (c : Cell) (n v : Nat) :=
  c.count = n ∧ (n = 0 → v = 0 ∧ c.cached = none) ∧
    ∀ y, c.cached = some y → y = v ∧ Small v

def required (c : Cell) (originals : Unit → List Nat) (q : Nat) : Option Nat :=
  if c.count = 0 then add 0 q else
  match c.cached with
  | some v => add v q
  | none => (scan 0 (originals ())).bind (fun v => add v q)

variable {c : Cell} {q y n v : Nat} {xs : List Nat}

theorem vacant : Valid empty 0 0 := by simp [Valid,empty]

theorem stored (ok : cache v = some y) : y = v ∧ Small v := by
  simp [cache] at ok
  exact ⟨ok.2.symm,QueueDecimal.conservative ok.1⟩

theorem inserted (ok : Valid c n v) (q : Nat) :
    Valid (insert c q) (n + mark q) (v + q) := by
  by_cases z : q = 0
  · simpa [insert,z,mark] using ok
  obtain ⟨count,clear,small⟩ := ok
  by_cases none : n = 0
  · have amount := (clear none).1
    simp only [insert,z,ite_false,count,none,ite_true,mark,amount,Nat.zero_add]
    exact ⟨rfl,by simp,fun _ => stored⟩
  · simp only [insert,z,ite_false,count,none,mark]
    refine ⟨rfl,by simp,?_⟩
    intro y eq
    obtain ⟨a,present,b,sum,last⟩ := (show ∃ a, c.cached = some a ∧
        ∃ b, add a q = some b ∧ cache b = some y from by
          simpa only [Option.bind_eq_some_iff] using eq)
    obtain ⟨rfl,_⟩ := small _ present
    rw [← (plus.mp sum).2]
    exact stored last

theorem removed (ok : Valid c (n + mark q) (v + q)) (zero : n = 0 → v = 0) :
    Valid (remove c q) n v := by
  by_cases z : q = 0
  · simpa [remove,z,mark] using ok
  obtain ⟨count,_,small⟩ := ok
  simp [mark,z] at count
  by_cases e : n = 0
  · rw [zero e,e]
    simpa [remove,z,count,e] using vacant
  · simp only [remove,z,ite_false,count,show n + 1 ≠ 1 by omega,Nat.add_sub_cancel]
    refine ⟨rfl,fun bad => (e bad).elim,?_⟩
    intro y eq
    obtain ⟨a,present,result⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨rfl,sz⟩ := small _ present
    simp at result
    exact ⟨by grind,smaller sz (by omega)⟩

set_option exponentiation.threshold 512 in
theorem replay (ok : Valid c n xs.sum) (q : Nat) :
    required c (fun _ => xs) q = scan 0 (xs ++ [q]) := by
  rw [QueueDecimal.append]
  have bypass (sz : Small xs.sum) : scan 0 xs = some xs.sum :=
    (QueueDecimal.exact QueueDecimal.zero).mpr ⟨safe sz,by simp⟩
  unfold required
  split
  · rename_i z
    have emptySum := (ok.2.1 (ok.1.symm.trans z)).1
    rw [bypass (by rw [emptySum]; exact Nat.pow_pos (by decide)),emptySum]
    rfl
  · cases hit : c.cached with
    | none => rfl
    | some y =>
      obtain ⟨rfl,sz⟩ := ok.2.2 y hit
      rw [bypass sz]
      rfl

theorem exact (ok : Valid c n xs.sum) :
    required c (fun _ => xs) q = some y ↔
      Prefixes 0 xs ∧ Fits (xs.sum + q) ∧ y = xs.sum + q := by
  rw [replay ok,QueueDecimal.append,Option.bind_eq_some_iff]
  simp [QueueDecimal.exact QueueDecimal.zero,plus]
  grind

end SoraSwap.QueueCache
