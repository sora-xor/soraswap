/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdExtended

/-! Bitwise multiplication agrees with n additions of the Ed25519 base. -/
namespace SoraSwap.EdMultiple
open EdCurve (Point Valid add base neutral neutral_valid base_valid valid_add)
open EdExtended (Ext lift lower sum Represents lifted lowered complete)

def times : Nat → Point
  | 0 => neutral
  | n+1 => add (times n) base

theorem valid (n : Nat) : Valid (times n) := by
  induction n with
  | zero => exact neutral_valid
  | succ n ih => exact valid_add ih base_valid

theorem split (m n : Nat) : times (m+n) = add (times m) (times n) := by
  induction n with
  | zero => exact (EdLaw.right (valid m)).symm
  | succ n ih =>
    rw [Nat.add_succ,times,times,ih,EdLaw.assoc (valid m) (valid n) base_valid]

def loop : Nat → Nat → Ext
  | 0, _ => lift neutral
  | i+1, n =>
    let half := loop i (n/2)
    let twice := sum half half
    if n%2 = 0 then twice else sum twice (lift base)

def multiply (n : Nat) := lower (loop 255 n)

theorem invariant (i n : Nat) (small : n < 2^i) : Represents (loop i n) (times n) := by
  induction i generalizing n with
  | zero =>
    have : n = 0 := by simpa using small
    subst n
    exact lifted neutral_valid
  | succ i ih =>
    rw [Nat.pow_succ] at small
    have h := ih (n/2) (by omega)
    have twice := complete h h
    rw [← split] at twice
    rw [loop]
    split
    · rw [show n/2+n/2 = n by omega] at twice
      exact twice
    · have step := complete twice (lifted base_valid)
      rw [← times,show (n/2+n/2).succ = n by omega] at step
      exact step

theorem correct (n : Nat) (small : n < 2^255) : multiply n = times n :=
  lowered (invariant 255 n small)

end SoraSwap.EdMultiple
