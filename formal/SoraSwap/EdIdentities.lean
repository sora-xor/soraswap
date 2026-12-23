/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
Polynomial identities for the twisted Edwards law with a = -1.
These work in every commutative ring. Completeness uses separate
facts about the particular prime field.
-/
namespace SoraSwap.EdIdentities
open Lean.Grind (CommRing)

variable {R : Type} [CommRing R]

def On (d x y : R) := y*y - x*x = 1 + d*(x*y)*(x*y)
def cross (d x y u v : R) := d*(x*y)*(u*v)
def horiz (x y u v : R) := x*v + y*u
def vert (x y u v : R) := y*v + x*u

theorem collision {d x y u v : R} (one : On d x y) (two : On d u v)
    (bad : (1 + cross d x y u v)*(1 - cross d x y u v) = 0) :
    (d*(u*x)*(u*x)+1) * (d*(u*y)*(u*y)-1) = 0 := by
  unfold On at *
  unfold cross at bad
  calc
    _ = -(1 + d*(x*y)*(u*v)) * (1 - d*(x*y)*(u*v)) +
        d*u*u*((y*y-x*x) - (1 + d*(x*y)*(x*y))) -
        d*u*u*(d*(x*y)*(x*y))*((v*v-u*u) - (1 + d*(u*v)*(u*v))) -
        d*u*u*((1 + d*(x*y)*(u*v)) * (1 - d*(x*y)*(u*v))) := by grind
    _ = 0 := by rw [one,two]; grind

theorem first {d x y u v : R} (one : On d x y) (two : On d u v) :
    vert x y u v ^ 2 - horiz x y u v ^ 2 =
      (1 + d*(x*y)*(x*y)) * (1 + d*(u*v)*(u*v)) := by
  unfold vert horiz
  rw [← one,← two]
  grind

theorem second {d x y : R} (ok : On d x y) :
    (x*x + y*y)^2 = (1 + d*(x*y)*(x*y))^2 + 4*(x*y)^2 := by
  rw [← ok]
  grind

theorem expanded (a b s t h k d : R) (diff : k^2-h^2 = (1+d*a*a)*(1+d*b*b))
    (sum : k^2+h^2 = s*t+4*a*b) (pair : h*k = a*t+b*s)
    (left : s^2 = (1+d*a*a)^2 + 4*a^2) (right : t^2 = (1+d*b*b)^2+4*b^2) :
    k^2 * (1+d*a*b)^2 - h^2 * (1-d*a*b)^2 =
      (1+d*a*b)^2 * (1-d*a*b)^2 + d*h^2*k^2 := by
  have sumSq : (h*k)^2 = a^2*t^2 + 2*a*b*s*t + b^2*s^2 := by rw [pair]; grind
  have key : k^2 * (1+d*a*b)^2 - h^2 * (1-d*a*b)^2 - d*h^2*k^2 =
      (1+(d*a*b)^2)*(k^2-h^2) + 2*d*a*b*(k^2+h^2) - d*(h*k)^2 := by grind
  rw [sumSq,diff,sum,left,right] at key
  clear diff sum left right pair sumSq
  grind

theorem cleared {d x y u v : R} (one : On d x y) (two : On d u v) :
    vert x y u v ^ 2 * (1+cross d x y u v)^2 - horiz x y u v ^ 2 * (1-cross d x y u v)^2 =
      (1+cross d x y u v)^2 * (1-cross d x y u v)^2 + d*horiz x y u v ^ 2*vert x y u v ^ 2 := by
  apply expanded (x*y) (u*v) (x*x+y*y) (u*u+v*v) _ _ d (first one two) _ _ (second one) (second two)
  · unfold vert horiz
    grind
  · unfold vert horiz
    grind

theorem normalized {d a b h k i j : R}
    (hx : h^2 * a^2 - k^2 * b^2 = a^2 * b^2 + d*k^2*h^2)
    (ia : i*a = 1) (jb : j*b = 1) : On d (k*i) (h*j) := by
  unfold On
  grind

end SoraSwap.EdIdentities
