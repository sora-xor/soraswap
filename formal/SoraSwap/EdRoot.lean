/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdEncoding

/-!
Recover a square root in the Ed25519 field. If a square root exists
then raising the square to (p+3)/8 gives either a suitable root or
one that works after multiplication by a square root of -1.
-/
namespace SoraSwap.EdRoot
open EdPrime (p)
open EdField (F d fast inv sqrtNeg)
open Lean.Grind (CommRing Semiring CommSemiring)

def square (y : F) := (y*y-1) * inv (1+d*y*y)
def exponent := (p+3)/8

def root (w : F) :=
  if w = 0 then 0 else
    let r := fast w exponent
    if r*r = w then r else r*sqrtNeg

theorem number {R : Type} [CommRing R] {d x y : R} (h : EdIdentities.On d x y) :
    y*y-1 = (x*x) * (1+d*y*y) := by
  unfold EdIdentities.On at h
  grind

theorem recovered {a : EdCurve.Point} (h : EdCurve.Valid a) : square a.y = a.x*a.x := by
  have nz : 1+d*a.y*a.y ≠ 0 := fun bad =>
    EdField.nonsquare_neg a.y (EdEncoding.coefficient bad)
  rw [square,number h,Semiring.mul_assoc,CommRing.mul_comm _ (inv _),EdField.inverse nz,Semiring.mul_one]

theorem fourth {x : F} (nz : x ≠ 0) :
    let w := x*x
    let r := fast w exponent
    r*r*(r*r) = w*w := by
  have half : (x*x)^((p-1)/2) = 1 := by
    rw [CommSemiring.mul_pow,← Semiring.pow_add,show (p-1)/2+(p-1)/2 = p-1 by decide +kernel]
    exact EdField.fermat nz
  dsimp only
  rw [EdField.fast_eq _ _ (by decide +kernel),← Semiring.pow_add,← Semiring.pow_add,
    show exponent+exponent+(exponent+exponent) = (p-1)/2+2 by decide +kernel,Semiring.pow_add,half,
    Semiring.one_mul,Fin.pow_succ,Fin.pow_succ,Fin.pow_zero,Semiring.one_mul]

theorem diff {R : Type} [CommRing R] {x y : R} (h : x*x = y*y) : (x-y)*(x+y) = 0 := by
  grind

theorem either {x y : F} (h : x*x = y*y) : x = y ∨ x+y = 0 :=
  (EdField.zeros (diff h)).imp_left EdEncoding.diff_zero

theorem adjust {R : Type} [CommRing R] {x u w : R} (h : x*x+w = 0) (e : u*u = -1) :
    x*u*(x*u) = w := by
  grind

theorem correct (x : F) : root (x*x) * root (x*x) = x*x := by
  rw [root]
  split
  · rename_i h
    rw [h,Semiring.mul_zero]
  · rename_i nonzero
    have nz : x ≠ 0 := by intro h; rw [h,Semiring.mul_zero] at nonzero; contradiction
    have ok := either (fourth nz)
    dsimp only
    split
    · assumption
    · rename_i no
      have eq := ok.resolve_left no
      exact adjust eq EdField.constants.2.1

end SoraSwap.EdRoot
