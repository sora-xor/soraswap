/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MemoryPort

/-! IVM's output append cursor, after a successful ordinary permission
check. The cursor is relative to OUTPUT_START. Forward gaps are legal,
including an empty write ahead of the cursor. A cursor by itself does
not certify initialization of bytes skipped by a forward write. -/
namespace SoraSwap.CodeC10OwnerCursor
open CodeC10Region (Region Memory Store inside)

def output : Region := ⟨0x210000,0x218000⟩
def capacity := 0x8000

def located (r : Region) := 0x210000 ≤ r.start ∧ r.stop ≤ 0x218000

instance (r : Region) : Decidable (located r) := by unfold located; infer_instance

def advance (c : Nat) (r : Region) : Option Nat :=
  if located r then
    if r.start - 0x210000 < c then none else some (max c (r.stop - 0x210000))
  else some c

/-- The two saturating additions from checked_output_append_cursor. -/
def native (c a n : Nat) : Option Nat :=
  if 0x210000 ≤ a ∧ min (a+n) (2^64-1) ≤ 0x218000 then
    let off := a - 0x210000
    if off < c then none else some (max c (min (off+n) (2^64-1)))
  else some c

def prior (c i : Nat) := 0x210000 ≤ i ∧ i < 0x210000+c
def future (c i : Nat) := 0x210000+c ≤ i ∧ i < 0x218000

variable {c k i a n : Nat} {r : Region}

theorem native_eq (fit : a+n < 2^64) (c : Nat) :
    native c a n = advance c ⟨a,a+n⟩ := by
  unfold native advance located
  dsimp only
  rw [Nat.min_eq_left (show a+n ≤ 2^64-1 by omega)]
  split
  · have ends : min (a-0x210000+n) (2^64-1) = a+n-0x210000 := by omega
    simp only [ends]
  · rfl

theorem refusal : advance c r = none ↔ located r ∧ r.start - 0x210000 < c := by
  unfold advance
  split <;> simp_all

theorem moves (ok : advance c r = some k) : c ≤ k := by
  unfold advance at ok
  split at ok
  · split at ok
    · contradiction
    · cases Option.some.inj ok; exact Nat.le_max_left _ _
  · cases Option.some.inj ok; exact Nat.le_refl _

theorem bounded (start : c ≤ capacity) (ok : advance c r = some k) : k ≤ capacity := by
  unfold capacity at *
  unfold advance located at ok
  split at ok
  · split at ok
    · contradiction
    · cases Option.some.inj ok; omega
  · cases Option.some.inj ok; exact start

theorem placed (whereAt : located r) (ok : advance c r = some k) :
    0x210000+c ≤ r.start ∧ r.stop ≤ 0x210000+k := by
  rw [advance,ite_eq_left whereAt] at ok
  unfold located at whereAt
  split at ok
  · contradiction
  · cases Option.some.inj ok; omega

theorem exactEnd (whereAt : located r) (order : r.start ≤ r.stop)
    (ok : advance c r = some k) : r.stop = 0x210000+k := by
  rw [advance,ite_eq_left whereAt] at ok
  unfold located at whereAt
  split at ok
  · contradiction
  · cases Option.some.inj ok; omega

theorem earlier (old : prior c i) (next : c ≤ k) : prior k i := by
  unfold prior at *
  omega

theorem later (old : future k i) (next : c ≤ k) : future c i := by
  unfold future at *
  omega

theorem outside (ok : advance c r = some k) (whereAt : located r)
    (old : prior c i ∨ future k i) : ¬inside r i := by
  have := placed whereAt ok
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,prior,future] at *
  omega

end SoraSwap.CodeC10OwnerCursor
