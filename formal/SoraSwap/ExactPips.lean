/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapArithmetic

/-!
Specialize the numeric V1 exact division syscall to nonnegative integer
operands in the pool and router. Both input scales are zero. The Euclidean
loop is Nat.gcd, and each prime loop has six successful divisions at most.
Exhausting the bound with another factor left fails classification.
We assume valid operand decoding, exact integer primitives and sufficient
resources for the observer, instruction and result publication.
-/
namespace SoraSwap.ExactPips

namespace Projection

def denominator : Nat := 1_000_000
def reduced (n : Nat) := denominator / Nat.gcd n denominator

def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0, d => (d, 0)
  | fuel + 1, d =>
    if 1 < d && d % p == 0 then
      let pair := strip p fuel (d / p)
      (pair.1, pair.2 + 1)
    else (d, 0)

def classify (d : Nat) : Option Nat :=
  let (rest, twos) := strip 2 6 d
  let (last, fives) := strip 5 6 rest
  let scale := max twos fives
  if last == 1 && scale ≤ 28 then some scale else none

/-- The canonicalization step is required to be the identity on a positive
    quotient at the minimum scale. Fail if a trailing zero would be removed. -/
def divide (n : Nat) : Option (Nat × Nat) := do
  let scale ← classify (reduced n)
  let numerator := n * 10 ^ scale
  let q := numerator / denominator
  if numerator % denominator == 0 && q < 2 ^ 511 && (scale == 0 || q % 10 != 0)
    then some (q, scale) else none

end Projection

open Projection

private theorem split_divisor {d a b : Nat} (pos : 0 < d) (h : d ∣ a * b) :
    ∃ x y, x ∣ a ∧ y ∣ b ∧ d = x * y := by
  have cancel := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
  refine ⟨_, _, Nat.gcd_dvd_right d a, ?_, cancel.symm⟩
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left a pos)
  rw [cancel, Nat.dvd_gcd_mul_iff_dvd_mul]
  exact h

private theorem prime_power {p : Nat} (prime : p = 2 ∨ p = 5)
    (k : Nat) {d : Nat} (hd : d ∣ p ^ k) : ∃ i ≤ k, d = p ^ i := by
  have positive : p > 0 := by omega
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_zero, Nat.dvd_one] at hd
    exact ⟨0, Nat.le_refl _, hd⟩
  | succ k ih =>
    have pos := Nat.pos_of_dvd_of_pos hd (Nat.pow_pos positive)
    rw [Nat.pow_succ] at hd
    obtain ⟨x, y, left, right, rfl⟩ := split_divisor pos hd
    obtain ⟨i, hi, rfl⟩ := ih left
    have bound := Nat.le_of_dvd positive right
    have indivisible : ∀ j : Fin 6, j.val ∣ p → j.val = 1 ∨ j.val = p := by
      rcases prime with rfl | rfl <;> decide +kernel
    rcases indivisible ⟨y, by omega⟩ right with one | same
    · exact ⟨i, by omega, by rw [show y = 1 from one, Nat.mul_one]⟩
    · exact ⟨i + 1, by omega, by rw [show y = p from same, Nat.pow_succ]⟩

/-- The factor loops accept every possible reduced denominator. The
    divisibility test also checks minimality independently of the loops. -/
private theorem cases49 : ∀ i j : Fin 7,
    let d := 2 ^ i.val * 5 ^ j.val
    classify d = some (max i.val j.val) ∧
      ∀ t : Fin 7, d ∣ 10 ^ t.val ↔ max i.val j.val ≤ t.val := by
  decide +kernel

theorem minimum (n : Nat) :
    ∃ scale ≤ 6, classify (reduced n) = some scale ∧
      ∀ t, denominator ∣ n * 10 ^ t ↔ scale ≤ t := by
  have divides : reduced n ∣ denominator := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)
  have pos := Nat.pos_of_dvd_of_pos divides (by decide)
  change reduced n ∣ 2 ^ 6 * 5 ^ 6 at divides
  obtain ⟨x, y, hx, hy, eq⟩ := split_divisor pos divides
  obtain ⟨i, hi, rfl⟩ := prime_power (.inl rfl) 6 hx
  obtain ⟨j, hj, rfl⟩ := prime_power (.inr rfl) 6 hy
  obtain ⟨h, check⟩ := cases49 ⟨i, by omega⟩ ⟨j, by omega⟩
  refine ⟨max i j, by omega, eq.symm ▸ h, ?_⟩
  intro t
  have cancel := Nat.mul_div_cancel' (Nat.gcd_dvd_right n denominator)
  have common := Nat.gcd_pos_of_pos_right n (show 0 < denominator by decide)
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_comm denominator n]
  conv => lhs; lhs; rw [← cancel]
  rw [Nat.mul_dvd_mul_iff_left common]
  change reduced n ∣ 10 ^ t ↔ _
  by_cases ht : t ≤ 6
  · rw [eq]
    exact check ⟨t, by omega⟩
  · exact iff_of_true (Nat.dvd_trans divides (Nat.pow_dvd_pow 10 (show 6 ≤ t by omega))) (by omega)

def Exact (n expected : Nat) : Prop :=
  ∃ q s, divide n = some (q, s) ∧ s ≤ 6 ∧ 0 < q ∧ q < 2 ^ 511 ∧
    (s = 0 ∨ ¬10 ∣ q) ∧ (∀ t, denominator ∣ n * 10 ^ t ↔ s ≤ t) ∧
    q * 10 ^ (28 - s) = expected

private theorem canonical {n q s : Nat}
    (least : ∀ t, denominator ∣ n * 10 ^ t ↔ s ≤ t)
    (eq : q * denominator = n * 10 ^ s) : s = 0 ∨ ¬10 ∣ q := by
  cases s with
  | zero => exact .inl rfl
  | succ k =>
    right
    rintro ⟨m, h⟩
    have tooSmall := (least k).mp
    rw [h, Nat.mul_assoc, Nat.pow_succ, ← Nat.mul_assoc n, Nat.mul_comm 10] at eq
    apply Nat.not_succ_le_self k
    apply tooSmall
    exact ⟨m, (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 10) eq).symm.trans (Nat.mul_comm ..)⟩

theorem exact_ratio {n expected : Nat} (pos : 0 < n) (hi : n ≤ 1_100_000)
    (value : expected * denominator = n * 10 ^ 28) : Exact n expected := by
  obtain ⟨s, bound, classed, least⟩ := minimum n
  have divides := (least s).mpr (Nat.le_refl _)
  let q := n * 10 ^ s / denominator
  have eq : q * denominator = n * 10 ^ s := Nat.div_mul_cancel divides
  have positive : 0 < q := by
    have := Nat.mul_pos pos (Nat.pow_pos (by decide : 0 < 10) (n := s))
    rw [← eq] at this
    exact Nat.pos_of_mul_pos_right this
  have fits : q < 2 ^ 511 := by
    have size := Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide : 0 < 10) bound)
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_of_le_of_lt size (by decide +kernel))
  have minimal := canonical least eq
  refine ⟨q, s, ?_, bound, positive, fits, minimal, least, ?_⟩
  · have noZeros : (s == 0 || q % 10 != 0) = true := by
      rcases minimal with rfl | no
      · simp
      · have h : q % 10 ≠ 0 := fun bad => no (Nat.dvd_of_mod_eq_zero bad)
        simp [h]
    simp only [divide, classed, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_zero_of_dvd divides]
    change (if (0 : Nat) == 0 && q < 2 ^ 511 && (s == 0 || q % 10 != 0) then _ else _) = _
    rw [noZeros, decide_eq_true fits]
    rfl
  · apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < denominator)
    rw [Nat.mul_right_comm, eq, value, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega : s ≤ 28)]

theorem bin_factor {step : Nat} (valid : step ≤ 100_000) :
    Exact (denominator + step) (BinPrice.factor step) := by
  apply exact_ratio _ _ (BinPrice.initial_exact step)
  all_goals omega

theorem fee_multiplier (c : SwapArithmetic.Config) :
    Exact (denominator - c.fee) (SwapArithmetic.Projection.multiplier c) := by
  have h := c.valid
  apply exact_ratio _ _ (SwapArithmetic.exact_multiplier c).1
  all_goals omega

end SoraSwap.ExactPips
