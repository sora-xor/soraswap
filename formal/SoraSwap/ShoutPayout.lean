/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Outperformance

/-! Shout exercise with the original purchase multiplier and settlement tick.
Amounts count units of 10⁻²⁸. Both early exercise and expiry use the higher
of the recorded floor and the selected mark. At or above the funded rate
the stored lock is already the entire payment. -/
namespace SoraSwap.ShoutPayout

open OptionsExercise.Projection (Terms price)
open OptionsPurchase.Projection (amount)
open Outperformance.Projection (Fits store)
open MarketRatios.Projection (divide)

set_option exponentiation.threshold 512

namespace Projection

def intrinsic (t : Terms) (floor : Nat) (level : Int) :=
  max (floor : Int) level - (t.strike : Int)

def quote (q tick bps : Nat) : Option Nat := do
  let r ← divide 10_000 bps
  store (MarketRatios.Projection.amount q tick r)

/-- The original helper computed the entire desired amount before
    close_position applied the funded ceiling. -/
def uncapped (t : Terms) (q floor : Nat) (level : Int) : Option Nat :=
  let diff := intrinsic t floor level
  if -(2 ^ 511 : Int) ≤ diff ∧ diff < 2 ^ 511 then
    if diff ≤ 0 then some 0
    else quote q t.tick diff.toNat
  else none

def checked (t : Terms) (q locked floor : Nat) (level : Int) : Option Nat :=
  let diff := intrinsic t floor level
  if -(2 ^ 511 : Int) ≤ diff ∧ diff < 2 ^ 511 then
    if diff ≤ 0 then some 0
    else if t.multiplier ≤ diff.toNat then some locked
    else quote q t.tick diff.toNat
  else none

def payout (t : Terms) (q locked floor : Nat) (level : Int) :=
  min (price t q floor (.mark level)) locked

end Projection

open Projection

variable {t : Terms} {q locked floor : Nat} {level : Int}

theorem signed (strike : t.strike < 2 ^ 511) (peak : floor < 2 ^ 511)
    (mark : level.toNat < 2 ^ 511) :
    -(2 ^ 511 : Int) ≤ intrinsic t floor level ∧ intrinsic t floor level < 2 ^ 511 := by
  unfold intrinsic
  omega

theorem reference (t : Terms) (q floor : Nat) (level : Int) :
    price t q floor (.mark level) = amount q (intrinsic t floor level).toNat t.tick := by
  have spread : (intrinsic t floor level).toNat = max floor level.toNat - t.strike := by
    unfold intrinsic
    omega
  rw [spread]
  rfl

theorem final (t : Terms) (q locked floor : Nat) (level : Int) :
    payout t q locked floor level = min (price t q floor (.final (.shout level))) locked := by
  rfl

private theorem paid {q tick value : Nat} (small : value < 2 ^ 511) :
    quote q tick value = store (amount q value tick) := by
  obtain ⟨r,rate,_,exactAmount⟩ := MarketRatios.basis_points small
  simp only [quote,rate,Option.bind_eq_bind,Option.bind_some,exactAmount]

private theorem nonpositive (zero : intrinsic t floor level ≤ 0) :
    amount q (intrinsic t floor level).toNat t.tick = 0 := by
  simp [amount,Pricing.down,show (intrinsic t floor level).toNat = 0 by omega]

private theorem stored {x : Nat} (fits : Fits x) : store x = some x := by
  simp only [store,Outperformance.stores_iff.mpr fits,ite_true]

private theorem stored_zero : store 0 = some 0 := by
  exact stored ⟨0,0,by decide,by decide,by simp⟩

theorem old_price (strike : t.strike < 2 ^ 511) (peak : floor < 2 ^ 511)
    (mark : level.toNat < 2 ^ 511) :
    uncapped t q floor level = store (price t q floor (.mark level)) := by
  have bound := signed strike peak mark
  simp only [uncapped,ite_eq_left bound,reference]
  split
  · rename_i zero
    rw [nonpositive zero,stored_zero]
  · exact paid (by omega)

theorem evaluated (funded : locked = amount q t.multiplier t.tick) (fits : Fits locked)
    (strike : t.strike < 2 ^ 511) (peak : floor < 2 ^ 511) (mark : level.toNat < 2 ^ 511) :
    checked t q locked floor level = store (payout t q locked floor level) := by
  have bound := signed strike peak mark
  have mono {a b : Nat} (le : a ≤ b) : amount q a t.tick ≤ amount q b t.tick :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ le))
  simp only [checked,ite_eq_left bound,payout,reference]
  split
  · rename_i zero
    rw [nonpositive zero,Nat.zero_min,stored_zero]
  split
  · rename_i high
    have le := Nat.le_trans (Nat.le_of_eq funded) (mono high)
    rw [Nat.min_eq_right le,stored fits]
  · rename_i low
    have le := Nat.le_trans (mono (Nat.le_of_not_ge low)) (Nat.le_of_eq funded.symm)
    rw [Nat.min_eq_left le]
    exact paid (by omega)

theorem result_fits {scale : Nat} (funded : locked = amount q t.multiplier t.tick)
    (digits : scale ≤ 28) (tick : t.tick = 10 ^ (28 - scale))
    (capacity : locked / t.tick < 2 ^ 511) :
    Fits (payout t q locked floor level) ∧ Fits (locked - payout t q locked floor level) := by
  have positive : 0 < t.tick := by rw [tick]; exact Nat.pow_pos (by decide)
  have aligned : t.tick ∣ payout t q locked floor level ∧
      t.tick ∣ locked - payout t q locked floor level := by
    rw [funded]
    exact OptionsExercise.aligned (t := t) positive q floor (.mark level)
  have fits {x : Nat} (multiple : t.tick ∣ x) (le : x ≤ locked) : Fits x := by
    apply LedgerScale.AtScale.fits (scale := scale)
    refine ⟨digits,x / t.tick,Nat.lt_of_le_of_lt (Nat.div_le_div_right le) capacity,?_⟩
    have base : 10 ^ 28 = t.tick * 10 ^ scale := by
      rw [tick,← Nat.pow_add,Nat.sub_add_cancel digits]
    rw [base,← Nat.mul_assoc,Nat.div_mul_cancel multiple]
  exact ⟨fits aligned.1 (Nat.min_le_right _ _),fits aligned.2 (Nat.sub_le ..)⟩

/-- The amount fed to the close routine is already capped. Whenever
    the old calculation succeeded, applying its original minimum gives
    exactly the same amount as the checked helper. -/
theorem agreement {desired : Nat} (funded : locked = amount q t.multiplier t.tick)
    (fits : Fits locked) (strike : t.strike < 2 ^ 511) (peak : floor < 2 ^ 511)
    (mark : level.toNat < 2 ^ 511) (old : uncapped t q floor level = some desired) :
    checked t q locked floor level = some (min desired locked) := by
  rw [old_price strike peak mark] at old
  rw [evaluated funded fits strike peak mark,payout]
  have same : price t q floor (.mark level) = desired := by
    unfold store at old
    split at old
    · exact Option.some.inj old
    · contradiction
  rw [← same]
  rcases Nat.le_total (price t q floor (.mark level)) locked with le | le
  · rw [Nat.min_eq_left le,old,same]
  · rw [Nat.min_eq_right le,stored fits]

set_option maxRecDepth 4096 in
/-- At whole-unit settlement the old desired payout is exactly one
    above the largest positive mantissa. The ratio itself is exact
    and the entire payment is the already funded 20,000 units. -/
theorem overflow :
    let unit := 10 ^ 28
    let q := 20_000 * unit
    let level : Int := 2 ^ 510 + 10_000
    let t : Terms := ⟨.shout,10,10_000,10_000,unit⟩
    level.toNat < 2 ^ 511 ∧ amount q t.multiplier t.tick = q ∧ Fits q ∧
      divide 10_000 (intrinsic t 0 level).toNat = some (2 ^ 510,4) ∧
      price t q 0 (.mark level) = 2 ^ 511 * unit ∧ ¬Fits (price t q 0 (.mark level)) ∧
      uncapped t q 0 level = none ∧ payout t q q 0 level = q ∧ checked t q q 0 level = some q := by
  intro unit q level t
  simp only [Fits,← Outperformance.stores_iff]
  decide +kernel

end SoraSwap.ShoutPayout
