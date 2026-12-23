/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdPrime

/-! Field operations and completeness parameters for edwards25519. -/
namespace SoraSwap.EdField
open EdPrime (p)
open Lean.Grind (Semiring CommSemiring)

instance : NeZero p := ⟨by decide +kernel⟩
abbrev F := Fin p

def d : F := 37095705934669439343138083508754565189542113879843219016388785533085940283555
def sqrtNeg : F := 19681161376707505956807079304988542015446066515923890162744021073123829784752

theorem constants : 121666 * d = -121665 ∧ sqrtNeg * sqrtNeg = -1 ∧ (1 : F) ≠ 0 := by
  decide +kernel

def fast (x : F) (k : Nat) : F := Fin.ofNat p (PrimeOrder.pow p x.val 256 k)
def inv (x : F) := fast x (p-2)

theorem fast_eq (x : F) (k : Nat) (lt : k < 2^256) : fast x k = x^k := by
  apply Fin.ext
  rw [Fin.val_pow]
  change PrimeOrder.pow p x.val 256 k % p = _
  rw [PrimeOrder.power _ _ _ _ lt,Nat.mod_mod]

theorem fermat {x : F} (nz : x ≠ 0) : x^(p-1) = 1 := by
  apply Fin.ext
  rw [Fin.val_pow]
  have pos := Nat.pos_of_ne_zero (fun h => nz (Fin.val_eq_zero_iff.mp h))
  exact EdPrime.certifiedP.2 x.val pos x.isLt

theorem inverse {x : F} (nz : x ≠ 0) : inv x * x = 1 := by
  rw [inv,fast_eq _ _ (by decide +kernel),← Fin.pow_succ,show p-2+1 = p-1 by decide +kernel]
  exact fermat nz

theorem cancel {x u v : F} (nz : x ≠ 0) (h : x*u = x*v) : u = v := by
  have eq := congrArg (fun y => inv x * y) h
  simp only [← Semiring.mul_assoc,inverse nz,Semiring.one_mul] at eq
  exact eq

theorem zeros {x y : F} (eq : x*y = 0) : x = 0 ∨ y = 0 := by
  by_cases nz : x = 0
  · exact .inl nz
  · exact .inr (cancel nz (eq.trans (Semiring.mul_zero _).symm))

theorem product {x y : F} (left : x ≠ 0) (right : y ≠ 0) : x*y ≠ 0 := by
  intro eq
  exact (zeros eq).elim left right

theorem nonsquare (x : F) : d*x*x ≠ 1 := by
  intro h
  have pos : x ≠ 0 := by
    intro z
    simp only [z,Semiring.mul_zero] at h
    exact constants.2.2 h.symm
  let k := (p-1)/2
  have bad : fast d k ≠ 1 := by decide +kernel
  rw [fast_eq _ _ (by decide +kernel)] at bad
  have eq := congrArg (fun a : F => a^k) h
  simp only [CommSemiring.mul_pow,Semiring.one_pow,Semiring.mul_assoc,← Semiring.pow_add] at eq
  rw [show k+k = p-1 by decide +kernel,fermat pos,Semiring.mul_one] at eq
  exact bad eq

theorem regroup {R : Type} [Lean.Grind.CommRing R] (a b c : R) :
    a*(b*c)*(b*c) = (a*b*b)*(c*c) := by grind

theorem nonsquare_neg (x : F) : d*x*x ≠ -1 := by
  intro eq
  apply nonsquare (x * sqrtNeg)
  calc
    _ = (d*x*x) * (sqrtNeg*sqrtNeg) := regroup ..
    _ = 1 := by rw [eq,constants.2.1]; decide +kernel

end SoraSwap.EdField
