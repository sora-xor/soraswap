/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericCanonical

/-! Model the high-to-low u64 iterator and u128 remainder in
`magnitude_divisible_by_ten` and the callback in
`validate_decimal_parts_observed` from iroha_primitives/src/numeric.rs.
The fold works for any iterator representing the right magnitude.
The fixed V1 bound also gives a concrete iterator of at most eight words. -/
namespace SoraSwap.NumericProbe
open NumericScalar (Scalar Valid)
open AssetNumber (Fits)

set_option exponentiation.threshold 512

def accumulate (r : BitVec 128) (digit : BitVec 64) : BitVec 128 :=
  ((r <<< 64) ||| digit.setWidth 128) % 10

def divisible (words : List (BitVec 64)) :=
  words.foldl accumulate 0 == 0

def magnitude (words : List (BitVec 64)) :=
  words.foldl (fun n digit => n * 2^64 + digit.toNat) 0

/-- Every remainder fits below ten before the next shift.
The digit occupies exactly the low part of the wide word. -/
theorem packed (r : BitVec 128) (digit : BitVec 64) (h : r.toNat < 10) :
    ((r <<< 64) ||| digit.setWidth 128).toNat = r.toNat * 2^64 + digit.toNat := by
  have small : r.toNat <<< 64 < 2^128 := by rw [Nat.shiftLeft_eq]; omega
  have inRange : digit.toNat < 2^128 := by have := digit.isLt; omega
  rw [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt inRange,
    ← Nat.shiftLeft_add_eq_or_of_lt digit.isLt,Nat.shiftLeft_eq]

theorem remainder (words : List (BitVec 64)) :
    (words.foldl accumulate 0).toNat = magnitude words % 10 := by
  suffices ∀ (n : Nat) (r : BitVec 128), r.toNat = n % 10 →
      (words.foldl accumulate r).toNat =
      words.foldl (fun a d => a * 2^64 + d.toNat) n % 10 from this 0 0 rfl
  induction words with
  | nil => exact fun _ _ h => h
  | cons d xs ih =>
    intro n r eq
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    rw [accumulate,BitVec.toNat_umod,packed _ _ (by omega),eq]
    change _ % 10 = _
    rw [← Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod]

theorem divides {m : Int} {words : List (BitVec 64)} (rep : magnitude words = m.natAbs) :
    divisible words = true ↔ m % 10 = 0 := by
  rw [divisible,beq_iff_eq,BitVec.toNat_eq,remainder,rep]
  change m.natAbs % 10 = 0 ↔ _
  omega

/-- For a nonzero magnitude the bit count is log₂ plus one.
Zero also occupies one logical limb. -/
def limbs (m : Int) := (m.natAbs.log2 + 1 + 63) / 64

def digits : Nat → Nat → List (BitVec 64)
  | 0,_ => []
  | k+1,n => digits k (n / 2^64) ++ [BitVec.ofNat 64 n]

theorem expanded (k n : Nat) (bound : n < (2^64)^k) :
    (digits k n).length = k ∧ magnitude (digits k n) = n := by
  induction k generalizing n with
  | zero =>
    have eq : n = 0 := by rw [Nat.pow_zero] at bound; omega
    subst n
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at bound
    have h := ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr bound)
    rw [digits,List.length_append,h.1]
    refine ⟨rfl,?_⟩
    unfold magnitude at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,h.2,BitVec.toNat_ofNat,
      Nat.mul_comm,Nat.div_add_mod]

theorem bounded {m : Int} (fits : Fits m) :
    1 ≤ limbs m ∧ limbs m ≤ 8 := by
  have size : m.natAbs.log2 < 512 := by
    by_cases h : m.natAbs = 0
    · rw [h]; decide
    · apply (Nat.log2_lt h).mpr
      unfold Fits at fits
      omega
  unfold limbs
  omega

theorem represented (m : Int) :
    (digits (limbs m) m.natAbs).length = limbs m ∧
    magnitude (digits (limbs m) m.natAbs) = m.natAbs := by
  apply expanded
  rw [← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold limbs; omega))

/-- Record the attempted probe, even on refusal. A missing verdict
denotes an observer error. This stage follows the scale bound check. -/
def observed (accept : Nat → Nat → Bool) (m : Int) (scale : Nat)
    (words : List (BitVec 64)) : Option (Nat × Nat) × Option Bool :=
  if scale = 0 then (none,some true)
  else if m = 0 then (none,some false)
  else (some (limbs m,scale),
    if accept (limbs m) scale then some (!divisible words) else none)

variable {m : Int} {scale : Nat} {words : List (BitVec 64)} {accept : Nat → Nat → Bool}

theorem schedule :
    (observed accept m scale words).1 =
      if 0 < scale ∧ m ≠ 0 then some (limbs m,scale) else none := by
  unfold observed
  split <;> split <;> simp_all

theorem refused :
    (observed accept m scale words).2 = none ↔
      0 < scale ∧ m ≠ 0 ∧ accept (limbs m) scale = false := by
  by_cases d : scale = 0
  · simp [observed,d]
  · simp [observed,d,Nat.pos_of_ne_zero d]
    split <;> simp_all

theorem reduced (rep : magnitude words = m.natAbs) :
    (observed accept m scale words).2 = some true ↔
      scale = 0 ∨ (m % 10 ≠ 0 ∧ accept (limbs m) scale = true) := by
  by_cases d : scale = 0
  · simp [observed,d]
  by_cases zero : m = 0
  · simp [observed,d,zero]
  by_cases paid : accept (limbs m) scale = true
  · simp [observed,d,zero,paid,Bool.eq_false_iff,divides rep]
  · simp [observed,d,zero,paid]

def check (accept : Nat → Nat → Bool) (x : Scalar) :=
  decide (Fits x.m ∧ x.scale ≤ 28 ∧ (x.kind = .integer → x.scale = 0)) &&
    ((observed accept x.m x.scale (digits (limbs x.m) x.m.natAbs)).2 == some true) &&
    decide (x.kind = .quantity → 0 ≤ x.m)

theorem checked {x : Scalar} :
    check accept x = true ↔ Valid x ∧ (0 < x.scale → accept (limbs x.m) x.scale) := by
  rw [← NumericCanonical.exact,NumericCanonical.Canonical]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,reduced (represented x.m).2]
  by_cases d : x.scale = 0
  · simp [d,and_assoc]
  · simp [d,Nat.pos_of_ne_zero d,and_assoc,and_comm,and_left_comm]

theorem exact {x : Scalar} : check (fun _ _ => true) x = true ↔ Valid x := by
  simp [checked]

/-- Two-word magnitudes where the high word changes divisibility.
A rejected observer and a malformed decimal take distinct paths. -/
theorem examples :
    divisible [1,4] = true ∧ divisible [4,1] = false ∧
    observed (fun _ _ => false) 0 1 [] = (none,some false) ∧
    observed (fun _ _ => false) 1 1 [1] = (some (1,1),none) ∧
    check (fun _ _ => true) ⟨.decimal,-(2^64+4),1⟩ = false ∧
    check (fun _ _ => true) ⟨.decimal,-(2^64+3),1⟩ = true ∧
    check (fun _ _ => true) ⟨.quantity,-(2^64+3),1⟩ = false ∧
    check (fun _ _ => false) ⟨.integer,-(2^511),0⟩ = true := by
  decide +kernel

end SoraSwap.NumericProbe
