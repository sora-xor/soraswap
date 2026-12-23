/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdField
import SoraSwap.EdIdentities

/-! Affine edwards25519 points and the complete group law. -/
namespace SoraSwap.EdCurve
open EdField (F inv d)
open EdIdentities (On horiz vert cross)
open Lean.Grind (Semiring)

@[ext]
structure Point where
  x : F
  y : F
  deriving DecidableEq

def Valid (a : Point) := On d a.x a.y

def neutral : Point := ⟨0,1⟩
def base : Point :=
  ⟨15112221349535400772501151409588531511454012693041857206046113283949847762202,
   46316835694926478169428394003475163141307993866256225615783033603165251855960⟩

theorem base_valid : Valid base := by unfold Valid On; decide +kernel
theorem neutral_valid : Valid neutral := by unfold Valid On; decide +kernel

def plus (a b : Point) := 1 + cross d a.x a.y b.x b.y
def minus (a b : Point) := 1 - cross d a.x a.y b.x b.y

def add (a b : Point) : Point :=
  ⟨horiz a.x a.y b.x b.y * inv (plus a b), vert a.x a.y b.x b.y * inv (minus a b)⟩

variable {a b : Point}

theorem neg_one {R : Type} [Lean.Grind.CommRing R] {r : R} (h : r+1 = 0) : r = -1 := by grind
theorem one {R : Type} [Lean.Grind.CommRing R] {r : R} (h : r-1 = 0) : r = 1 := by grind

theorem denominators (ha : Valid a) (hb : Valid b) : plus a b ≠ 0 ∧ minus a b ≠ 0 := by
  have nonzero : plus a b * minus a b ≠ 0 := by
    intro bad
    have eq := EdIdentities.collision ha hb bad
    rcases EdField.zeros eq with h|h
    · apply EdField.nonsquare_neg (b.x*a.x)
      exact neg_one h
    · apply EdField.nonsquare (b.x*a.y)
      exact one h
  exact ⟨fun h => nonzero (by rw [h,Semiring.zero_mul]), fun h => nonzero (by rw [h,Semiring.mul_zero])⟩

theorem valid_add (ha : Valid a) (hb : Valid b) : Valid (add a b) :=
  EdIdentities.normalized (EdIdentities.cleared ha hb)
    (EdField.inverse (denominators ha hb).1) (EdField.inverse (denominators ha hb).2)

theorem satisfies (ha : Valid a) (hb : Valid b) :
    plus a b * (add a b).x = horiz a.x a.y b.x b.y ∧
    minus a b * (add a b).y = vert a.x a.y b.x b.y := by
  have aux (u v : F) (nz : u ≠ 0) : u * (v * inv u) = v := by
    rw [Lean.Grind.CommRing.mul_comm,Semiring.mul_assoc,EdField.inverse nz,Semiring.mul_one]
  exact ⟨aux _ _ (denominators ha hb).1,aux _ _ (denominators ha hb).2⟩

theorem unique (ha : Valid a) (hb : Valid b) (c : Point)
    (x : plus a b * c.x = horiz a.x a.y b.x b.y)
    (y : minus a b * c.y = vert a.x a.y b.x b.y) : c = add a b := by
  have pair := denominators ha hb
  have law := satisfies ha hb
  exact Point.ext (EdField.cancel pair.1 (x.trans law.1.symm))
    (EdField.cancel pair.2 (y.trans law.2.symm))

end SoraSwap.EdCurve
