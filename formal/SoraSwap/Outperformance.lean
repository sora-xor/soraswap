/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MarketRatios

/-!
Outperformance exercise in units of 10⁻²⁸. The quantity and integer
branches each form one exact product, then use a fused multiply/divide
with an unbounded numerator and a single floor at the settlement tick.
Assume faithful lookup of the purchase terms, lock and settlement tick.
The final payout and the writer's residual have separate storage bounds.
-/
namespace SoraSwap.Outperformance

set_option exponentiation.threshold 512

open OptionsExercise.Projection (Terms price fraction valid)
open OptionsPurchase.Projection (amount)
open Pricing (down)

namespace Projection

/-- A quantity in scale-28 units can be stored at some supported scale. -/
def Fits (x : Nat) := MarketRatios.Projection.Fits (x, 28)

def payout (t : Terms) (q locked : Nat) (base quote : Int) :=
  let d := (base - quote).toNat
  if 10_000 ≤ d then locked
  else if q < 100_000_000 * 10 ^ 28 then
    down (q * d * t.multiplier) 100_000_000 t.tick
  else
    down (q * (t.multiplier * d)) 100_000_000 t.tick

/-- Test representability by searching the 29 allowed decimal scales.
    The search uses mathematical integers, as does the fused numerator. -/
def stores (x : MarketRatios.Projection.Decimal) :=
  (List.range 29).any fun s =>
    let m := x.1 * 10 ^ s / 10 ^ x.2
    decide (m < 2 ^ 511 ∧ m * 10 ^ x.2 = x.1 * 10 ^ s)

def store (x : Nat) := if stores (x, 28) then some x else none

/-- Given already decoded inputs, check the signed difference, casts
    and products evaluated by this branch, and the final fused result. -/
def checked (t : Terms) (q locked : Nat) (base quote : Int) :=
  let diff := base - quote
  if -(2 ^ 511 : Int) ≤ diff ∧ diff < 2 ^ 511 then
    let d := diff.toNat
    if 10_000 ≤ d then some locked
    else if q < 100_000_000 * 10 ^ 28 then
      let weighted := q * d
      if d < 2 ^ 511 ∧ stores (weighted, 28) ∧ t.multiplier < 2 ^ 511 then
        store (down (weighted * t.multiplier) 100_000_000 t.tick)
      else none
    else
      let factor := t.multiplier * d
      if factor < 2 ^ 511 then store (down (q * factor) 100_000_000 t.tick)
      else none
  else none

end Projection

open Projection

variable {t : Terms} {q locked d : Nat}

theorem stores_iff {x : MarketRatios.Projection.Decimal} :
    stores x = true ↔ MarketRatios.Projection.Fits x := by
  simp only [stores, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨s, digits, bound, eq⟩
    exact ⟨_, s, bound, Nat.le_of_lt_succ digits, eq⟩
  · rintro ⟨m, s, bound, digits, eq⟩
    refine ⟨s, Nat.lt_succ_of_le digits, ?_⟩
    rw [← eq, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    exact ⟨bound, rfl⟩

private theorem full (q m tick : Nat) :
    down (q * m * 10_000) 100_000_000 tick = amount q m tick := by
  change q * m * 10_000 / (tick * (10_000 * 10_000)) * tick = q * m / (tick * 10_000) * tick
  rw [← Nat.mul_assoc tick, Nat.mul_div_mul_right _ _ (by decide)]

/-- The stored lock already includes the floor at purchase. For a
    partial payout that floor must not be applied before the spread. -/
theorem capped (funded : locked = amount q t.multiplier t.tick)
    (floor : Nat) (mark quoteMark base quote : Int) :
    payout t q locked base quote =
      min (price t q floor (.final (.outperformance mark quoteMark base quote))) locked := by
  let delta := (base - quote).toNat
  let pay := fun bps => down (q * t.multiplier * bps) 100_000_000 t.tick
  have mono {a b : Nat} (le : a ≤ b) : pay a ≤ pay b :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ le))
  have lock : pay 10_000 = locked := (full ..).trans funded.symm
  have raw : price t q floor (.final (.outperformance mark quoteMark base quote)) = pay delta := by
    simp only [price, fraction, pay, delta, Nat.mul_right_comm q (base - quote).toNat]
  rw [raw]
  simp only [payout]
  split
  · rename_i high
    exact (Nat.min_eq_right (Nat.le_trans (Nat.le_of_eq lock.symm) (mono high))).symm
  rename_i high
  rw [Nat.min_eq_left (Nat.le_trans (mono (Nat.le_of_not_ge high)) (Nat.le_of_eq lock))]
  split
  · exact congrArg (fun n => down n 100_000_000 t.tick) (Nat.mul_right_comm ..)
  · exact congrArg (fun n => down n 100_000_000 t.tick) (Nat.mul_assoc ..).symm

/-- The product with an integral spread introduces no new fractional
    digits. Even at scale 28 its entire mantissa fits in the small branch. -/
theorem small (branch : q < 100_000_000 * 10 ^ 28) (spread : d < 10_000) :
    q * d < 2 ^ 511 ∧ Fits (q * d) := by
  have fit := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt branch) (Nat.le_of_lt spread))
    (by decide +kernel : 100_000_000 * 10 ^ 28 * 10_000 < 2 ^ 511)
  exact ⟨fit, q * d, 28, fit, Nat.le_refl _, rfl⟩

private theorem room (fits : Fits locked) (tick : t.tick ≤ 10 ^ 28) :
    locked + t.tick ≤ 2 ^ 511 * 10 ^ 28 := by
  obtain ⟨m, s, bound, _, eq⟩ := fits
  change m * 10 ^ 28 = locked * 10 ^ s at eq
  have le : locked ≤ m * 10 ^ 28 :=
    eq.symm ▸ Nat.le_mul_of_pos_right locked (Nat.pow_pos (by decide : 0 < 10))
  apply Nat.le_trans (Nat.add_le_add le tick)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ bound

/-- Above the quantity cutoff, funding bounds the integer product.
    The lock may be stored at any scale, including scale zero. -/
theorem large (funded : locked = amount q t.multiplier t.tick) (fits : Fits locked)
    (positive : 0 < t.tick) (tick : t.tick ≤ 10 ^ 28)
    (branch : 100_000_000 * 10 ^ 28 ≤ q) (spread : d < 10_000) :
    t.multiplier * d < 2 ^ 511 := by
  have upper := (Pricing.floor_spec (q * t.multiplier) 10_000 t.tick (by decide) positive).2.1
  change q * t.multiplier < (amount q t.multiplier t.tick + t.tick) * 10_000 at upper
  rw [← funded] at upper
  have limit := Nat.lt_of_lt_of_le upper (Nat.mul_le_mul_right _ (room fits tick))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t.multiplier (Nat.le_of_lt spread))
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right limit (by decide))
    (Nat.le_trans (Nat.le_of_eq (by decide +kernel)) (Nat.mul_le_mul_right _ branch))

private theorem fits_aligned {x scale : Nat}
    (digits : scale ≤ 28) (tick : t.tick = 10 ^ (28 - scale))
    (capacity : locked / t.tick < 2 ^ 511) (aligned : t.tick ∣ x) (le : x ≤ locked) :
    Fits x := by
  refine ⟨x / t.tick, scale, Nat.lt_of_le_of_lt (Nat.div_le_div_right le) capacity, digits, ?_⟩
  change x / t.tick * 10 ^ 28 = x * 10 ^ scale
  have base : 10 ^ 28 = t.tick * 10 ^ scale := by
    rw [tick, ← Nat.pow_add, Nat.sub_add_cancel digits]
  rw [base, ← Nat.mul_assoc, Nat.div_mul_cancel aligned]

/-- If the number of locked asset ticks fits the signed mantissa, both
    outputs can be stored at the asset scale. This is sufficient even
    when the scale-28 count of the locked quantity exceeds the limit. -/
theorem result_fits {scale : Nat} (funded : locked = amount q t.multiplier t.tick)
    (digits : scale ≤ 28) (tick : t.tick = 10 ^ (28 - scale))
    (capacity : locked / t.tick < 2 ^ 511) (base quote : Int) :
    Fits (payout t q locked base quote) ∧ Fits (locked - payout t q locked base quote) := by
  have aligned : t.tick ∣ locked := by
    rw [funded]
    exact Nat.dvd_mul_left ..
  have paid : t.tick ∣ payout t q locked base quote := by
    simp only [payout]
    split
    · exact aligned
    split
    · exact Nat.dvd_mul_left ..
    · exact Nat.dvd_mul_left ..
  have le : payout t q locked base quote ≤ locked := by
    rw [capped funded 0 0 0]
    exact Nat.min_le_right _ _
  exact ⟨fits_aligned digits tick capacity paid le,
    fits_aligned digits tick capacity (Nat.dvd_sub aligned paid) (Nat.sub_le ..)⟩

variable {mark quoteMark base quote : Int}

/-- For a valid oracle result and a faithfully funded stored lock, the
    only remaining arithmetic check is storage of the final payout. -/
theorem evaluated (ok : valid t (.outperformance mark quoteMark base quote) = true)
    (funded : locked = amount q t.multiplier t.tick) (fits : Fits locked)
    (positive : 0 < t.tick) (tick : t.tick ≤ 10 ^ 28) (rate : t.multiplier < 2 ^ 511) :
    checked t q locked base quote = store (payout t q locked base quote) := by
  have signed : -(2 ^ 511 : Int) ≤ base - quote ∧ base - quote < 2 ^ 511 := by
    simp only [valid, decide_eq_true_eq] at ok
    omega
  simp only [checked, payout, ite_eq_left signed]
  split
  · simp only [store, stores_iff.mpr fits, ite_true]
  rename_i below
  have spread := Nat.lt_of_not_ge below
  split
  · rename_i branch
    have cast := Nat.lt_trans spread (by decide +kernel : 10_000 < 2 ^ 511)
    have exactWeight := stores_iff.mpr (small branch spread).2
    rw [ite_eq_left ⟨cast, exactWeight, rate⟩]
  · rename_i branch
    rw [ite_eq_left (large funded fits positive tick (Nat.le_of_not_lt branch) spread)]

/-- Checked execution delivers exactly the capped price whenever that
    quantity is representable, including a spread of zero. -/
theorem checked_iff (ok : valid t (.outperformance mark quoteMark base quote) = true)
    (funded : locked = amount q t.multiplier t.tick) (fits : Fits locked)
    (positive : 0 < t.tick) (tick : t.tick ≤ 10 ^ 28) (rate : t.multiplier < 2 ^ 511)
    (floor paid : Nat) :
    checked t q locked base quote = some paid ↔
      paid = min (price t q floor (.final (.outperformance mark quoteMark base quote))) locked ∧
        Fits paid := by
  rw [evaluated ok funded fits positive tick rate, capped funded floor mark quoteMark, store]
  split
  · rename_i success
    simp only [Option.some.injEq]
    exact ⟨fun eq => ⟨eq.symm, eq ▸ stores_iff.mp success⟩, fun h => h.1.symm⟩
  · rename_i failed
    exact ⟨fun h => by contradiction, fun h => False.elim (failed (stores_iff.mpr (h.1 ▸ h.2)))⟩

open MarketRatios.Projection (divide product)

set_option maxRecDepth 4096 in
/-- Arithmetic of the large writer fixture at whole-unit settlement.
    Both old rates are exact but their product fits at no allowed scale.
    The revised computation pays the single floor and the writer's
    resulting balance, including the 625-unit premium, is representable. -/
theorem regression :
    let q := 625 * 10 ^ 28
    let m := 2 ^ 499
    let locked := 2 ^ 495 * 10 ^ 28
    let t : Terms := ⟨.outperformance, 10, 10_000, m, 10 ^ 28⟩
    let paid := 2 ^ 495 * 9_999 / 10_000 * 10 ^ 28
    divide 10_000 9_999 = some (9_999, 4) ∧ divide 10_000 m = some (m, 4) ∧
      ¬ MarketRatios.Projection.Fits (product (9_999, 4) (m, 4)) ∧
      amount q m t.tick = locked ∧ Fits locked ∧
      checked t q locked 9_999 0 = some paid ∧ Fits (locked - paid + q) := by
  intro q m locked t paid
  simp only [Fits, ← stores_iff]
  decide +kernel

set_option maxRecDepth 4096 in
/-- The same whole-unit fixture distinguishes rounding the lock first
    from rounding the full product, and exercises the cutoff itself. -/
theorem boundaries :
    let unit := 10 ^ 28
    let tiny : Terms := ⟨.outperformance, 10, 10_000, 19_999, unit⟩
    let atCutoff : Terms := ⟨.outperformance, 10, 10_000, 12_345, unit⟩
    amount unit tiny.multiplier unit = unit ∧ amount unit 9_999 unit = 0 ∧
      checked tiny unit unit 9_999 0 = some unit ∧
      amount (100_000_000 * unit) atCutoff.multiplier unit = 123_450_000 * unit ∧
      checked atCutoff (100_000_000 * unit) (123_450_000 * unit) 9_999 0 =
        some (123_437_655 * unit) := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- A representable lock alone does not guarantee a representable payout.
    At scale four the fractional result can need more mantissa digits.
    This is a numerical example independent of deployment reachability. -/
theorem final_limit :
    let q := 2 ^ 500 * 10 ^ 28
    let t : Terms := ⟨.outperformance, 10, 10_000, 10_000, 10 ^ 24⟩
    Fits q ∧ amount q t.multiplier t.tick = q ∧ payout t q q 9_999 0 < q ∧
      ¬ Fits (payout t q q 9_999 0) ∧ checked t q q 9_999 0 = none := by
  intro q t
  simp only [Fits, ← stores_iff]
  decide +kernel

end SoraSwap.Outperformance
