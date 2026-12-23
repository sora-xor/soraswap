/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdCurve

namespace SoraSwap.EdAssociation
open EdIdentities (On cross horiz vert)
open Lean.Grind (CommRing)

variable {R : Type} [CommRing R]

def X (d x y u v : R) := horiz x y u v * (1 - cross d x y u v)
def Y (d x y u v : R) := vert x y u v * (1 + cross d x y u v)
def Z (d x y u v : R) := (1 + cross d x y u v)*(1 - cross d x y u v)
def W (x y u v : R) := horiz x y u v * vert x y u v

def nx (d x y u v r s : R) := X d x y u v*s + Y d x y u v*r
def ny (d x y u v r s : R) := Y d x y u v*s + X d x y u v*r
def dx (d x y u v r s : R) := Z d x y u v + d*W x y u v*r*s
def dy (d x y u v r s : R) := Z d x y u v - d*W x y u v*r*s

set_option maxHeartbeats 2000000 in
theorem assocx {d x y u v r s : R} (a : On d x y) (b : On d u v) (c : On d r s) :
    nx d x y u v r s * dx d r s u v x y = nx d r s u v x y * dx d x y u v r s := by
  unfold On at *
  unfold nx dx X Y Z W cross horiz vert
  grind (ringSteps := 1000000)

set_option maxHeartbeats 2000000 in
theorem assocy {d x y u v r s : R} (a : On d x y) (b : On d u v) (c : On d r s) :
    ny d x y u v r s * dy d r s u v x y = ny d r s u v x y * dy d x y u v r s := by
  unfold On at *
  unfold ny dy X Y Z W cross horiz vert
  grind (ringSteps := 1000000)

end SoraSwap.EdAssociation
