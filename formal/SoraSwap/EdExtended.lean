/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdLaw

/-!
Extended homogeneous coordinates as in RFC 8032 Section 5.1.4.
The four output coordinates represent the same affine sum. Every
intermediate Z is nonzero, including in a doubling.
-/
namespace SoraSwap.EdExtended
open EdCurve (Point Valid plus minus add valid_add satisfies denominators)
open EdIdentities (cross horiz vert)
open EdField (F d inv product)
open Lean.Grind (CommRing Semiring)

structure Ext where
  x : F
  y : F
  z : F
  t : F

def lift (a : Point) : Ext := ⟨a.x,a.y,1,a.x*a.y⟩

def lower (p : Ext) : Point :=
  let k := inv p.z
  ⟨p.x*k,p.y*k⟩

def sum (p q : Ext) : Ext :=
  let a := (p.y-p.x)*(q.y-q.x)
  let b := (p.y+p.x)*(q.y+q.x)
  let c := p.t*2*d*q.t
  let g := p.z*2*q.z
  let e := b-a
  let f := g-c
  let i := g+c
  let h := b+a
  ⟨e*f,i*h,f*i,e*h⟩

structure Represents (p : Ext) (a : Point) : Prop where
  valid : Valid a
  nonzero : p.z ≠ 0
  x : p.x = p.z * a.x
  y : p.y = p.z * a.y
  t : p.t = p.z * (a.x*a.y)

variable {a b : Point} {p q : Ext}

theorem lifted (ha : Valid a) : Represents (lift a) a :=
  ⟨ha,EdField.constants.2.2,(Semiring.one_mul _).symm,(Semiring.one_mul _).symm,
    (Semiring.one_mul _).symm⟩

theorem lowered (rep : Represents p a) : lower p = a := by
  have back (x : F) : p.z*x*inv p.z = x := by
    rw [CommRing.mul_comm _ (inv _),← Semiring.mul_assoc,EdField.inverse rep.nonzero,Semiring.one_mul]
  exact Point.ext (by rw [lower,rep.x,back]) (by rw [lower,rep.y,back])

theorem scale {R : Type} [CommRing R] {d x y u v h k : R} (z w : R)
    (xh : (1+cross d x y u v)*h = horiz x y u v)
    (yk : (1-cross d x y u v)*k = vert x y u v) :
    let a := (z*y-z*x)*(w*v-w*u)
    let b := (z*y+z*x)*(w*v+w*u)
    let c := z*(x*y)*2*d*(w*(u*v))
    let g := z*2*w
    let t := (g-c)*(g+c)
    t = (g*(1-cross d x y u v)) * (g*(1+cross d x y u v)) ∧
    (b-a)*(g-c) = t*h ∧ (g+c)*(b+a) = t*k ∧ (b-a)*(b+a) = t*(h*k) := by
  have e : (z*y+z*x)*(w*v+w*u) - (z*y-z*x)*(w*v-w*u) = z*2*w*horiz x y u v := by
    unfold horiz; grind
  have f : (z*y+z*x)*(w*v+w*u) + (z*y-z*x)*(w*v-w*u) = z*2*w*vert x y u v := by
    unfold vert; grind
  have i : z*(x*y)*2*d*(w*(u*v)) = z*2*w*cross d x y u v := by unfold cross; grind
  dsimp only
  rw [e,f,i,← xh,← yk]
  clear e f i xh yk
  grind

theorem complete (left : Represents p a) (right : Represents q b) :
    Represents (sum p q) (add a b) := by
  have law := satisfies left.valid right.valid
  obtain ⟨z,x,y,t⟩ := scale p.z q.z law.1 law.2
  have nz := product (product left.nonzero (show (2 : F) ≠ 0 by decide +kernel)) right.nonzero
  have admissible := denominators left.valid right.valid
  have ok := product (product nz admissible.2) (product nz admissible.1)
  rw [minus,plus,← z] at ok
  constructor
  · exact valid_add left.valid right.valid
  · simp only [sum,left.t,right.t]; exact ok
  · simp only [sum,left.x,left.y,left.t,right.x,right.y,right.t]; exact x
  · simp only [sum,left.x,left.y,left.t,right.x,right.y,right.t]; exact y
  · simp only [sum,left.x,left.y,left.t,right.x,right.y,right.t]; exact t

end SoraSwap.EdExtended
