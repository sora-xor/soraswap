/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Blake3Block
import SoraSwap.Blake3Shape

/-! Unkeyed BLAKE3 chunk execution. CHUNK_START belongs to the first
compression, CHUNK_END to the last, and ROOT only to the final compression
of a single-chunk message. The final length counts real input bytes. -/
namespace SoraSwap.Blake3Chunk

open Blake3Block (CV Step compress initial)
open Blake3Shape (Bytes)

def beginFlag (first : Bool) := if first then 1 else 0
def endFlags (first root : Bool) := beginFlag first + 2 + if root then 8 else 0

def run (counter : Nat) (root : Bool) : Nat → Bool → CV → Bytes → CV
  | 0, first, v, xs => compress v xs counter xs.length (endFlags first root)
  | n+1, first, v, xs =>
    let next := compress v (xs.take 64) counter 64 (beginFlag first)
    run counter root n false next (xs.drop 64)

def count (n : Nat) := (n-1)/64

def chunk (counter : Nat) (root : Bool) (xs : Bytes) :=
  run counter root (count xs.length) true initial xs

/-- Each non-final block is full. A full final block is not followed
    by an empty block. The empty input has exactly one compression. -/
inductive Chain (counter : Nat) (root : Bool) : Bool → CV → Bytes → CV → Prop
  | last {first : Bool} {v z : CV} {xs : Bytes} (size : xs.length ≤ 64)
      (final : Step v xs counter xs.length (endFlags first root) z) :
      Chain counter root first v xs z
  | next {first : Bool} {v w z : CV} {xs ys : Bytes}
      (size : xs.length = 64) (used : 0 < ys.length)
      (head : Step v xs counter 64 (beginFlag first) w)
      (tail : Chain counter root false w ys z) :
      Chain counter root first v (xs ++ ys) z

variable {i n : Nat} {root first : Bool} {v z : CV} {xs : Bytes}

theorem sound (eq : count xs.length = n) :
    Chain i root first v xs (run i root n first v xs) := by
  induction n generalizing xs v first with
  | zero =>
    have len : xs.length ≤ 64 := by unfold count at eq; omega
    exact .last len ((Blake3Block.step len _ _ _ _ _).mpr rfl)
  | succ n ih =>
    have full : (xs.take 64).length = 64 := by rw [List.length_take]; unfold count at eq; omega
    have head := (Blake3Block.step (Nat.le_of_eq full) v i 64 (beginFlag first) _).mpr rfl
    have rest : 0 < (xs.drop 64).length := by rw [List.length_drop]; unfold count at eq; omega
    have next : count (xs.drop 64).length = n := by
      rw [List.length_drop]; unfold count at eq ⊢; omega
    have both := Chain.next full rest head (ih next)
    rw [List.take_append_drop] at both
    exact both

theorem complete (ok : Chain i root first v xs z) :
    run i root (count xs.length) first v xs = z := by
  induction ok with
  | @last first v z xs size final =>
    have eq : count xs.length = 0 := by unfold count; omega
    rw [eq,run]
    exact (Blake3Block.step size _ _ _ _ _).mp final
  | @next first v w z xs ys size used head tail ih =>
    have countNext : count (xs ++ ys).length = count ys.length + 1 := by
      rw [List.length_append]; unfold count; omega
    have take : (xs ++ ys).take 64 = xs := by rw [← size,List.take_left]
    have drop : (xs ++ ys).drop 64 = ys := by rw [← size,List.drop_left]
    rw [countNext,run,take,drop,(Blake3Block.step (Nat.le_of_eq size) _ _ _ _ _).mp head]
    exact ih

theorem correct : Chain i root true initial xs z ↔ chunk i root xs = z :=
  ⟨complete,fun eq => eq ▸ sound rfl⟩

theorem bounds (small : xs.length ≤ 1024) : count xs.length + 1 ≤ 16 ∧
    (xs.drop (count xs.length * 64)).length ≤ 64 ∧
    ((xs.drop (count xs.length * 64)).isEmpty = true ↔ xs = []) := by
  simp only [List.isEmpty_iff_length_eq_zero,List.length_drop,← List.length_eq_zero_iff]
  unfold count
  omega

end SoraSwap.Blake3Chunk
