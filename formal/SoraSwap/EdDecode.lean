/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdRoot

/-!
Canonical point decoding. The final byte comparison also handles y outside
the field and the alternate sign bit on zero.
-/
namespace SoraSwap.EdDecode
open EdPrime (p)
open EdField (F d)
open EdCurve (Point Valid)
open EdEncoding (pack)
open SigningBoundary (Seed)

def choose (r : F) (bit : Nat) := if r.val%2 = bit then r else -r

def unpack (pk : Seed) : Point :=
  let n := EdBytes.little pk.val
  let y := Fin.ofNat p (n%2^255)
  ⟨choose (EdRoot.root (EdRoot.square y)) (n/2^255), y⟩

def check (a : Point) : Bool :=
  decide (a.y*a.y-a.x*a.x = 1+d*(a.x*a.y)*(a.x*a.y))

def decode (pk : Seed) : Option Point :=
  let a := unpack pk
  if check a && decide (pack a = pk) then some a else none

theorem opposite {R : Type} [Lean.Grind.CommRing R] {x y : R} (h : x+y = 0) :
    -x = y := by
  grind

theorem sign {r x : F} (hh : r*r = x*x) : choose r (x.val%2) = x := by
  rcases EdRoot.either hh with eq|eq
  · subst r; exact ite_eq_left rfl
  · unfold choose
    split
    · exact EdEncoding.different eq (by assumption)
    · exact opposite eq

theorem roundtrip {a : Point} (ha : Valid a) : unpack (pack a) = a := by
  obtain ⟨low,high⟩ := EdBytes.split (x := a.x.val) (EdEncoding.bound a.y)
  have eq : Fin.ofNat p a.y.val = a.y := Fin.ext (Nat.mod_eq_of_lt a.y.isLt)
  unfold unpack pack
  dsimp only
  rw [low,high,eq,EdRoot.recovered ha,sign (EdRoot.correct _)]

theorem checked (a : Point) : check a = true ↔ Valid a := by
  rw [check,decide_eq_true_eq]
  rfl

theorem canonical {pk : Seed} {a : Point} :
    decode pk = some a ↔ Valid a ∧ pack a = pk := by
  unfold decode
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i ok
      cases h
      simpa only [Bool.and_eq_true,checked,decide_eq_true_eq] using ok
    · contradiction
  · rintro ⟨ha,rfl⟩
    rw [roundtrip ha,ite_eq_left]
    exact Bool.and_eq_true_iff.mpr ⟨(checked _).mpr ha,decide_eq_true rfl⟩

end SoraSwap.EdDecode
