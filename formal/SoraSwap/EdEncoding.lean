/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdOrder

/-! RFC 8032 point encoding distinguishes all valid affine points. -/
namespace SoraSwap.EdEncoding
open EdCurve (Point Valid)
open EdField (F d)
open EdPrime (p)
open SigningBoundary (Seed)

def pack (a : Point) := EdBytes.encode a.x.val a.y.val

theorem bound (x : F) : x.val < 2^255 :=
  Nat.lt_trans x.isLt (by decide +kernel : p < 2^255)

theorem square {R : Type} [Lean.Grind.CommRing R] {x u y d : R}
    (a : EdIdentities.On d x y) (b : EdIdentities.On d u y) :
    (1+d*y*y)*((x-u)*(x+u)) = 0 := by
  unfold EdIdentities.On at *
  grind

theorem different {x y : F} (opposite : x+y = 0) (parity : x.val%2 = y.val%2) : x = y := by
  have eq := congrArg Fin.val opposite
  rw [Fin.val_add,Fin.val_zero] at eq
  have small := x.isLt
  have less := y.isLt
  apply Fin.ext
  have range : x.val+y.val < p+p := by omega
  by_cases h : x.val+y.val < p
  · rw [Nat.mod_eq_of_lt h] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    have odd : p%2 = 1 := by decide +kernel
    omega

theorem diff_zero {R : Type} [Lean.Grind.CommRing R] {x y : R} (h : x-y = 0) : x = y := by grind

theorem coefficient {R : Type} [Lean.Grind.CommRing R] {x : R} (h : 1+x = 0) : x = -1 := by grind

theorem injective {a b : Point} (left : Valid a) (right : Valid b) :
    pack a = pack b ↔ a = b := by
  refine ⟨fun eq => ?_,congrArg pack⟩
  obtain ⟨hy,parity⟩ := (EdBytes.encode_eq (bound a.y) (bound b.y)).mp eq
  have same := Fin.ext hy
  apply Point.ext _ same
  unfold Valid at right
  rw [← same] at right
  rcases EdField.zeros (square left right) with h|h
  · exact (EdField.nonsquare_neg a.y (coefficient h)).elim
  · rcases EdField.zeros h with sub|opp
    · exact diff_zero sub
    · exact different opp parity

end SoraSwap.EdEncoding
