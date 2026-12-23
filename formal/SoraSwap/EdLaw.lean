/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdAssociation

/-! Associativity, neutral element and negation for the complete addition. -/
namespace SoraSwap.EdLaw
open EdField (F d product cancel)
open EdCurve (Valid Point neutral base add plus minus valid_add satisfies unique denominators)
open EdIdentities (horiz vert cross)
open EdAssociation (X Y Z W nx ny dx dy)
open Lean.Grind (CommRing Semiring)

section Polynomial
variable {R : Type} [CommRing R]

theorem homogeneous {d x y u v h k : R}
    (a : (1 + cross d x y u v)*h = horiz x y u v)
    (b : (1 - cross d x y u v)*k = vert x y u v) :
    Z d x y u v * h = X d x y u v ∧ Z d x y u v * k = Y d x y u v ∧
    Z d x y u v * (h*k) = W x y u v := by
  unfold Z X Y W
  rw [← a,← b]
  grind

theorem scale {d x y u v h k : R} (r s : R)
    (a : (1 + cross d x y u v)*h = horiz x y u v)
    (b : (1 - cross d x y u v)*k = vert x y u v) :
    dx d x y u v r s = Z d x y u v * (1+cross d h k r s) ∧
    dy d x y u v r s = Z d x y u v * (1-cross d h k r s) ∧
    nx d x y u v r s = Z d x y u v * horiz h k r s ∧
    ny d x y u v r s = Z d x y u v * vert h k r s := by
  obtain ⟨e,f,g⟩ := homogeneous a b
  unfold dx dy nx ny
  rw [← e,← f,← g]
  clear a b e f g
  unfold cross horiz vert
  grind

theorem symm (d x y u v : R) :
    cross d x y u v = cross d u v x y ∧
    horiz x y u v = horiz u v x y ∧ vert x y u v = vert u v x y := by
  unfold cross horiz vert
  grind

theorem swap (x y a b : R) : x*a*y = y*b*x → x*y*a = x*y*b := by grind
theorem negate {d x y : R} (ok : EdIdentities.On d x y) :
    EdIdentities.On d (-x) y ∧ (1+cross d x y (-x) y)*0 = horiz x y (-x) y ∧
    (1-cross d x y (-x) y)*1 = vert x y (-x) y := by
  unfold EdIdentities.On at *
  unfold cross horiz vert
  grind

end Polynomial

variable {a b c : Point}

theorem comm (a b : Point) : add a b = add b a := by
  obtain ⟨e,f,g⟩ := symm d a.x a.y b.x b.y
  rw [add,add,plus,plus,minus,minus,e,f,g]

theorem left (ha : Valid a) : add neutral a = a := by
  apply Eq.symm
  apply unique EdCurve.neutral_valid ha
  · simp only [plus,neutral,cross,horiz,Semiring.mul_zero,Semiring.zero_mul,Semiring.add_zero,
      Semiring.one_mul,Lean.Grind.AddCommMonoid.zero_add]
  · simp only [minus,neutral,cross,vert,Semiring.mul_zero,Semiring.zero_mul,Semiring.add_zero,
      Semiring.one_mul,show (1 : F) - 0 = 1 by decide +kernel]

theorem right (ha : Valid a) : add a neutral = a :=
  (comm a neutral).trans (left ha)

def opp (a : Point) : Point := ⟨-a.x,a.y⟩

theorem negative (ha : Valid a) : Valid (opp a) ∧ add a (opp a) = neutral := by
  obtain ⟨ok,x,y⟩ := negate ha
  exact ⟨ok,(unique (b := opp a) ha ok neutral x y).symm⟩

theorem triple (ha : Valid a) (hb : Valid b) (hc : Valid c) :
    dx d a.x a.y b.x b.y c.x c.y ≠ 0 ∧ dy d a.x a.y b.x b.y c.x c.y ≠ 0 ∧
    nx d a.x a.y b.x b.y c.x c.y = dx d a.x a.y b.x b.y c.x c.y * (add (add a b) c).x ∧
    ny d a.x a.y b.x b.y c.x c.y = dy d a.x a.y b.x b.y c.x c.y * (add (add a b) c).y := by
  obtain ⟨x,y⟩ := satisfies ha hb
  obtain ⟨x',y'⟩ := satisfies (valid_add ha hb) hc
  obtain ⟨e,f,g,h⟩ := scale c.x c.y x y
  have nz := product (denominators ha hb).1 (denominators ha hb).2
  have more := denominators (valid_add ha hb) hc
  rw [e,f,g,h,← x',← y',Semiring.mul_assoc,Semiring.mul_assoc]
  exact ⟨product nz more.1,product nz more.2,rfl,rfl⟩

theorem assoc (ha : Valid a) (hb : Valid b) (hc : Valid c) :
    add (add a b) c = add a (add b c) := by
  rw [comm a (add b c),comm b c]
  obtain ⟨p,q,u,v⟩ := triple ha hb hc
  obtain ⟨p',q',u',v'⟩ := triple hc hb ha
  have h := EdAssociation.assocx ha hb hc
  have k := EdAssociation.assocy ha hb hc
  rw [u,u'] at h
  rw [v,v'] at k
  exact Point.ext (cancel (product p p') (swap _ _ _ _ h))
    (cancel (product q q') (swap _ _ _ _ k))

end SoraSwap.EdLaw
