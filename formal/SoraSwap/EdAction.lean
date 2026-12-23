/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdBinding

/-! Scale an arbitrary decoded point by all 512 challenge bits. -/
namespace SoraSwap.EdAction
open EdCurve (Point Valid add neutral neutral_valid valid_add)
open EdExtended (Ext lift lower sum Represents lifted lowered complete)
open EdBinding (repeatPoint)

variable {a : Point}

theorem valid (ha : Valid a) (n : Nat) : Valid (repeatPoint a n) := by
  induction n with
  | zero => exact neutral_valid
  | succ n ih => exact valid_add ih ha

theorem split (ha : Valid a) (m n : Nat) :
    repeatPoint a (m+n) = add (repeatPoint a m) (repeatPoint a n) := by
  induction n with
  | zero => exact (EdLaw.right (valid ha m)).symm
  | succ n ih =>
    rw [Nat.add_succ,repeatPoint,repeatPoint,ih,EdLaw.assoc (valid ha m) (valid ha n) ha]

def loop (a : Point) : Nat → Nat → Ext
  | 0, _ => lift neutral
  | i+1, n =>
    let half := loop a i (n/2)
    let twice := sum half half
    if n%2 = 0 then twice else sum twice (lift a)

def multiply (a : Point) (n : Nat) := lower (loop a 512 n)

theorem invariant (ha : Valid a) (i n : Nat) (small : n < 2^i) :
    Represents (loop a i n) (repeatPoint a n) := by
  induction i generalizing n with
  | zero =>
    have : n = 0 := by simpa using small
    subst n
    exact lifted neutral_valid
  | succ i ih =>
    rw [Nat.pow_succ] at small
    have h := ih (n/2) (by omega)
    have twice := complete h h
    rw [← split ha] at twice
    rw [loop]
    split
    · rw [show n/2+n/2 = n by omega] at twice
      exact twice
    · have step := complete twice (lifted ha)
      rw [← repeatPoint,show (n/2+n/2).succ = n by omega] at step
      exact step

theorem correct (ha : Valid a) (n : Nat) (small : n < 2^512) :
    multiply a n = repeatPoint a n :=
  lowered (invariant ha 512 n small)

end SoraSwap.EdAction
