/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExactPips
import SoraSwap.LedgerScale
import SoraSwap.AuctionUnits
import SoraSwap.OptionsPurchase
import SoraSwap.OptionsExercise

/-!
The auction divides a tick by a million. Options divide basis points by
ten thousand for premiums, collateral and exercise. Both operands start
at scale zero. Use the same decimal classifier and host assumptions as
ExactPips. Scaled integers in the proofs are mathematical representations,
so a scale-28 count need not itself fit a signed machine mantissa.
-/
namespace SoraSwap.MarketRatios

open ExactPips.Projection (classify reduced denominator)

namespace Projection

abbrev Decimal := Nat × Nat

def divide (d n : Nat) : Option Decimal := do
  let s ← classify (d / Nat.gcd n d)
  let numerator := n * 10 ^ s
  let q := numerator / d
  if d != 0 && numerator % d == 0 && q < 2 ^ 511 && (s == 0 || q % 10 != 0)
    then some (q, s) else none

def units (r : Decimal) := r.1 * 10 ^ (28 - r.2)

def amount (q tick : Nat) (r : Decimal) :=
  Pricing.down (q * r.1) (10 ^ r.2) tick

def product (a b : Decimal) : Decimal := (a.1 * b.1, a.2 + b.2)

/-- The exact mathematical product must admit some scale and mantissa.
    A host can remove trailing decimal zeros before testing the bound. -/
def Fits (r : Decimal) :=
  ∃ m s : Nat, m < 2 ^ 511 ∧ s ≤ 28 ∧ m * 10 ^ r.2 = r.1 * 10 ^ s

end Projection

open Projection

def Canonical (digits n : Nat) (r : Decimal) :=
  r.2 ≤ digits ∧ r.1 ≤ n ∧ r.1 < 2 ^ 511 ∧ (r.2 = 0 ∨ ¬10 ∣ r.1) ∧
  (∀ t : Nat, 10 ^ digits ∣ n * 10 ^ t ↔ r.2 ≤ t) ∧ r.1 * 10 ^ (digits - r.2) = n

private theorem minimum {k z : Nat} (pos : 0 < z) (scale : 10 ^ k * z = denominator) (n : Nat) :
    ∃ s ≤ k, classify (10 ^ k / Nat.gcd n (10 ^ k)) = some s ∧
      ∀ t, 10 ^ k ∣ n * 10 ^ t ↔ s ≤ t := by
  obtain ⟨s, _, h, least⟩ := ExactPips.minimum (n * z)
  rw [reduced, ← scale, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ pos] at h
  have iff : ∀ t, 10 ^ k ∣ n * 10 ^ t ↔ s ≤ t := by
    intro t
    rw [← least, ← scale, Nat.mul_right_comm n z, Nat.mul_dvd_mul_iff_right pos]
  exact ⟨s, (iff k).mp (Nat.dvd_mul_left ..), h, iff⟩

private theorem canonical_digits {d n q s : Nat} (least : ∀ t, d ∣ n * 10 ^ t ↔ s ≤ t)
    (eq : q * d = n * 10 ^ s) : s = 0 ∨ ¬10 ∣ q := by
  cases s with
  | zero => exact .inl rfl
  | succ k =>
    right
    rintro ⟨m, h⟩
    rw [h, Nat.mul_assoc, Nat.pow_succ, ← Nat.mul_assoc n, Nat.mul_comm 10] at eq
    apply Nat.not_succ_le_self k
    apply (least k).mp
    exact ⟨m, (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 10) eq).symm.trans (Nat.mul_comm ..)⟩

/-- Multiplying the numerator and divisor by the same power of ten leaves
    the reduced denominator and minimum scale unchanged. This handles
    all nonnegative signed 512-bit inputs, including a zero numerator. -/
theorem exact_ratio {k z n : Nat} (pos : 0 < z) (scale : 10 ^ k * z = denominator)
    (fits : n < 2 ^ 511) :
    ∃ r, divide (10 ^ k) n = some r ∧ Canonical k n r := by
  obtain ⟨s, bound, classed, least⟩ := minimum pos scale n
  have divides := (least s).mpr (Nat.le_refl _)
  let q := n * 10 ^ s / 10 ^ k
  have eq : q * 10 ^ k = n * 10 ^ s := Nat.div_mul_cancel divides
  have result : q * 10 ^ (k - s) = n := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 10) (n := s))
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel bound, eq]
  have small : q ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 10) (n := k))
    rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bound)
  have fit := Nat.lt_of_le_of_lt small fits
  have nz := canonical_digits least eq
  refine ⟨(q, s), ?_, bound, small, fit, nz, least, result⟩
  have noZeros : (s == 0 || q % 10 != 0) = true := by
    rcases nz with rfl | h
    · simp
    · have ne : q % 10 ≠ 0 := fun bad => h (Nat.dvd_of_mod_eq_zero bad)
      simp [ne]
  have positive : 10 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  simp only [divide, classed, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_zero_of_dvd divides]
  change (if 10 ^ k != 0 && (0 : Nat) == 0 && q < 2 ^ 511 &&
    (s == 0 || q % 10 != 0) then _ else _) = _
  rw [noZeros, decide_eq_true fit, bne_iff_ne.mpr positive]
  rfl

private theorem floor_eq {k n : Nat} {r : Decimal}
    (bound : r.2 ≤ k) (eq : r.1 * 10 ^ (k - r.2) = n) (q tick : Nat) :
    amount q tick r = Pricing.down (q * n) (10 ^ k) tick := by
  unfold amount Pricing.down
  rw [← Nat.mul_div_mul_right (q * r.1) (tick * 10 ^ r.2)
        (Nat.pow_pos (by decide : 0 < 10) (n := k - r.2)),
      Nat.mul_assoc q, eq, Nat.mul_assoc tick, ← Nat.pow_add, Nat.add_sub_of_le bound]

/-- Exact tick_price at every representable positive auction tick. The
    result is positive even at tick one, hence valid as a divisor. -/
theorem auction {tick : Nat} (pos : 0 < tick) (fits : tick < 2 ^ 511) :
    ∃ r, divide 1_000_000 tick = some r ∧ Canonical 6 tick r ∧
      0 < r.1 ∧ units r = AuctionUnits.price tick := by
  obtain ⟨r, run, ok⟩ := exact_ratio (k := 6) (z := 1) (by decide) rfl fits
  have bound := ok.1
  have eq := ok.2.2.2.2.2
  refine ⟨r, run, ok, Nat.pos_of_mul_pos_right (eq.symm ▸ pos), ?_⟩
  rw [units, show 28 - r.2 = (6 - r.2) + 22 by omega, Nat.pow_add, ← Nat.mul_assoc,
    eq, AuctionUnits.price]

/-- Exact bps_amount rate and the subsequent mathematical floor at any
    token tick. Covers a zero rate as well as uncapped collateral rates. -/
theorem basis_points {bps : Nat} (fits : bps < 2 ^ 511) :
    ∃ r, divide 10_000 bps = some r ∧ Canonical 4 bps r ∧
      ∀ q tick, amount q tick r = OptionsPurchase.Projection.amount q bps tick := by
  obtain ⟨r, run, ok⟩ := exact_ratio (k := 4) (z := 100) (by decide) rfl fits
  exact ⟨r, run, ok, floor_eq ok.1 ok.2.2.2.2.2⟩

open OptionsExercise.Projection (Terms valid price)

/-- The shout price uses the positive excess over strike. In the zero
    case the contract bypasses the rate calculation with the same result. -/
theorem shout {floor : Nat} {level : Int} (t : Terms)
    (bounded : floor < 2 ^ 511) (mark : level.toNat < 2 ^ 511) :
    let bps := max floor level.toNat - t.strike
    ∃ r, divide 10_000 bps = some r ∧ Canonical 4 bps r ∧
      ∀ q, amount q t.tick r = price t q floor (.mark level) ∧
        amount q t.tick r = price t q floor (.final (.shout level)) ∧
        (bps = 0 → amount q t.tick r = 0) := by
  intro bps
  have fits := Nat.lt_of_le_of_lt (Nat.sub_le (max floor level.toNat) t.strike)
    (Nat.max_lt.mpr ⟨bounded, mark⟩)
  obtain ⟨r, run, ok, rounded⟩ := basis_points fits
  refine ⟨r, run, ok, ?_⟩
  intro q
  rw [rounded]
  refine ⟨rfl, rfl, ?_⟩
  intro zero
  change OptionsPurchase.Projection.amount q bps t.tick = 0
  simp [OptionsPurchase.Projection.amount, zero, Pricing.down]

/-- Reference factorization of the outperformance price. The divisions
    are individually exact. The product may exceed the host range, so
    the factory uses the bounded branches proved in Outperformance. -/
theorem outperformance {t : Terms} {mark quoteMark base quote : Int}
    (ok : valid t (.outperformance mark quoteMark base quote) = true)
    (fits : t.multiplier < 2 ^ 511) :
    ∃ a b, divide 10_000 (base - quote).toNat = some a ∧
      divide 10_000 t.multiplier = some b ∧
      Canonical 4 (base - quote).toNat a ∧ Canonical 4 t.multiplier b ∧
      (product a b).2 ≤ 8 ∧
      ∀ q floor, amount q t.tick (product a b) =
        price t q floor (.final (.outperformance mark quoteMark base quote)) := by
  have delta : (base - quote).toNat ≤ 2_000_000 := by
    simp only [valid, decide_eq_true_eq] at ok
    omega
  obtain ⟨a, ra, ca, _⟩ := basis_points (Nat.lt_of_le_of_lt delta (by decide +kernel))
  obtain ⟨b, rb, cb, _⟩ := basis_points fits
  have left := ca.1
  have right := cb.1
  have places : (product a b).2 ≤ 8 := by change a.2 + b.2 ≤ 8; omega
  have eq : (product a b).1 * 10 ^ (8 - (product a b).2) =
      (base - quote).toNat * t.multiplier := by
    rw [show 8 - (product a b).2 = (4 - a.2) + (4 - b.2) by
          change 8 - (a.2 + b.2) = _
          omega, Nat.pow_add]
    change a.1 * b.1 * _ = _
    rw [Nat.mul_mul_mul_comm, ca.2.2.2.2.2, cb.2.2.2.2.2]
  refine ⟨a, b, ra, rb, ca, cb, places, ?_⟩
  intro q floor
  rw [floor_eq places eq]
  simp only [price, OptionsExercise.Projection.fraction, Nat.mul_assoc]


/-- A sufficient product bound without using any normalization. -/
theorem fits_product {delta multiplier : Nat} {a b : Decimal}
    (left : Canonical 4 delta a) (right : Canonical 4 multiplier b)
    (bounded : delta * multiplier < 2 ^ 511) : Fits (product a b) := by
  have s := left.1
  have t := right.1
  exact ⟨a.1 * b.1, a.2 + b.2, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul left.2.1 right.2.1) bounded, by omega, rfl⟩

set_option exponentiation.threshold 512 in
set_option maxRecDepth 2048 in
/-- Even though both divisions are exact, the return bounds and the
    multiplier lower bound alone do not ensure product representability.
    This is an arithmetic example, with no claim about reachable positions. -/
theorem product_limit :
    let m := 2 ^ 511 - 1
    let terms : Terms := ⟨.outperformance, 1, 1, m, 1⟩
    10_000 ≤ m ∧ m < 2 ^ 511 ∧
    valid terms (.outperformance 0 0 1_000_000 (-1_000_000)) = true ∧
    divide 10_000 2_000_000 = some (200, 0) ∧
    divide 10_000 m = some (m, 4) ∧
    ¬ Fits (product (200, 0) (m, 4)) := by
  intro m terms
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨q, s, small, _, eq⟩
  change q * 10_000 = 200 * m * 10 ^ s at eq
  cases s with
  | zero =>
    have remainder : (200 * m * 10 ^ 0) % 10_000 ≠ 0 := by decide +kernel
    exact remainder (Nat.mod_eq_zero_of_dvd (eq ▸ Nat.dvd_mul_left 10_000 q))
  | succ s =>
    cases s with
    | zero =>
      have remainder : (200 * m * 10 ^ 1) % 10_000 ≠ 0 := by decide +kernel
      exact remainder (Nat.mod_eq_zero_of_dvd (eq ▸ Nat.dvd_mul_left 10_000 q))
    | succ s =>
      have bound : 2 ^ 511 * 10_000 ≤ 200 * m * 10 ^ 2 := by decide +kernel
      have large := Nat.le_trans bound (Nat.mul_le_mul_left (200 * m)
        (Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ s + 2 by omega)))
      rw [← eq] at large
      exact (Nat.not_le_of_lt small) (Nat.le_of_mul_le_mul_right large (by decide))

open OptionsPurchase.Projection (Series purchase premium collateral)
open OptionsCustody.Projection (Config Factory prepare)

/-- A funded position gives a collateral-rate bound in terms of custody
    immediately after purchase. The positive, tick-aligned premium covers
    the possible loss to rounding on collateral. The last inequality is
    an extra sufficient condition on cash relative to notional. The series
    capacity and premium checks alone do not require this condition. -/
theorem funded_bound {n m p : Nat} {c : Config n} {f next : Factory n m p}
    {auth who i key ctx expected q active} {s : Series}
    (terms : OptionsPurchase.Valid s)
    (bought : purchase c auth f who i key ctx s expected q = some (next, active)) :
    let cash := next.ledger.balance c.asset c.factory
    q * s.multiplier < cash * 10_000 ∧
    (cash * 20_000_000_000 ≤ q * 2 ^ 511 →
      ∀ {delta a b}, delta ≤ 2_000_000 → Canonical 4 delta a →
        Canonical 4 s.multiplier b → Fits (product a b)) := by
  intro cash
  have executed := (OptionsPurchase.purchase_iff.mp bought).2.1
  obtain ⟨_, _, _, paid, distinct, _, _, _, moved⟩ := OptionsCustody.purchased executed
  have backed : collateral s q ≤ f.ledger.balance c.asset c.factory := by
    obtain ⟨_, ready, _⟩ := OptionsCustody.unpack executed
    simp only [prepare] at ready
    split at ready
    · rename_i gate
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
        gate.2.2.2.2.2.2)
    · contradiction
  have credit := ((Ledger.exact_step moved).2.1 c.factory).2
  simp only [Ledger.debit, Ledger.credit, ite_eq_right (Ne.symm distinct), ite_true, Nat.add_zero] at credit
  have tick := Nat.le_of_dvd paid (OptionsPurchase.price terms q).2.2.1
  have room : collateral s q + s.tick ≤ cash := by
    exact Nat.le_trans (Nat.add_le_add backed tick) (Nat.le_of_eq credit.symm)
  have ratio : q * s.multiplier < cash * 10_000 :=
    Nat.lt_of_lt_of_le (Pricing.floor_spec (q * s.multiplier) 10_000 _ (by decide) terms.1).2.1
      (Nat.mul_le_mul_right _ room)
  refine ⟨ratio, ?_⟩
  intro bound delta a b spread left right
  apply fits_product left right
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right s.multiplier spread)
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  rw [Nat.mul_left_comm q]
  have scaled := Nat.mul_lt_mul_of_pos_left ratio (by decide : 0 < 2_000_000)
  rw [Nat.mul_left_comm 2_000_000 cash] at scaled
  exact Nat.lt_of_lt_of_le scaled bound

end SoraSwap.MarketRatios

theorem SoraSwap.LedgerScale.AtScale.fits {scale x : Nat} (ok : SoraSwap.LedgerScale.AtScale scale x) :
    SoraSwap.MarketRatios.Projection.Fits (x, 28) := by
  obtain ⟨digits, m, bound, exactValue⟩ := ok
  exact ⟨m, scale, bound, digits, exactValue⟩
