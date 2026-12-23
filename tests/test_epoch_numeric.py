# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for the nonnegative auction helper arithmetic."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


class EpochNumericTest(unittest.TestCase):
    def test_helper_rounding_and_flow(self):
        build_lean_modules("SoraSwap.CodeEpochNumericBridge")
        proofs = """
import Lean
import SoraSwap.CodeEpochNumericBridge
open SoraSwap CodeEpochNumeric
open AuctionSettlement (Epoch Slot)
set_option maxRecDepth 4096

-- Two base decimals, one quote decimal, price 1.5 quote per base.
def market : Epoch := ⟨2,1500000,70,318,121,some 2,some 1⟩
def bid : Slot := ⟨true,22,1500000,1⟩
def ask : Slot := ⟨false,22,1500000,1⟩
def b := 10^26
def q := 10^27

theorem rounding :
    divide 0x10147 (.qty q) (.decimal 1500000 1000000) (.integer 2) (.raw 3) = .qty (7*b) ∧
    divide 0x10147 (.qty q) (.decimal 1500000 1000000) (.integer 2) (.raw 2) = .qty (6*b) ∧
    ticks (some 1) (.qty (7*b)) = none ∧ ticks (some 2) (.qty (7*b)) = some 7 ∧
    ticks none (.qty 31) = some 31 ∧ ticks none .invalid = none := by
  decide +kernel

theorem invalid :
    divide 0x10147 (.qty 9) (.decimal 0 1) (.integer 0) (.raw 2) = .invalid ∧
    divide 0x10147 (.qty 9) (.decimal 1 1) (.integer 29) (.raw 2) = .invalid ∧
    divide 0x10147 (.qty 9) (.decimal 1 1) (.integer 0) (.raw 1) = .invalid ∧
    returned {qty := .qty 21,matched := .qty 3,total := .qty 0,scale := .integer 28}
      leaf (some CodeEpochSizing.filledLog) = .invalid ∧
    returned {} leaf (some (CodeEpochCapacity.capacityLog false false false)) = .invalid ∧
    returned {} leaf (some (CodeEpochCapacity.capacityLog true false false)) = .invalid ∧
    eval {scale := .integer 2} (fun site => if site = 682 then .qty q else .invalid)
      CodeEpochCapacity.converted = .invalid := by
  decide +kernel

-- With no lot size capacity_for_order returns the converted deposit
-- itself, in base ticks. An ask keeps its base deposit.
theorem conversion {x} (ok : CodeEpochImage.Checked x) :
    capacityAt x market bid (.qty 0) = .qty (146*b) ∧
    capacityAt x market {bid with amount := 0} (.qty 0) = .qty 0 ∧
    capacityAt x market ask (.qty 0) = .qty (22*b) := by
  have h : 0 < market.tick := by decide
  have at0 := fun o => capacityAt_eq ok market h o 0
  simp only [Nat.zero_mul] at at0
  rw [at0,at0,at0]
  decide +kernel

-- 22 quote ticks buy 146 base ticks, rounded down to 20 whole lots.
-- A 22-tick ask can only supply three lots.
theorem directions {x} (ok : CodeEpochImage.Checked x) :
    ticks market.baseScale (lot x market) = some 7 ∧
    ticks market.baseScale (capacity x market bid) = some 140 ∧
    ticks market.baseScale (capacity x market ask) = some 21 ∧
    ticks market.baseScale (capacity x market {bid with amount := 0}) = some 0 := by
  have h : 0 < market.tick := by decide
  rw [lot_ticks ok market h,capacity_ticks ok market h,capacity_ticks ok market h,
    capacity_ticks ok market h]
  decide +kernel

theorem prefixAndCost {x} (ok : CodeEpochImage.Checked x) :
    filled x market 318 140 = .qty (30*b) ∧
    portion x market 318 140 = .qty (28*b) ∧
    price x market 28 = .qty (4*q) ∧ price x market 0 = .qty 0 ∧
    lot x {market with tick := 11000000} = .qty 0 ∧
    whole x (.qty (22*b)) (.qty 0) = .qty (22*b) := by
  have h : 0 < market.tick := by decide
  rw [filled_eq ok market 318 (by decide),portion_eq ok market h 318 (by decide),
    price_eq ok market h,price_eq ok market h,
    lot_eq ok {market with tick := 11000000} (by decide)]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,?_⟩
  simpa [AuctionSettlement.Projection.whole,AuctionSettlement.Projection.unit,b]
    using whole_eq ok (some 2) 22 0
"""
        check_bundle(proofs + theorem_audit(("rounding", "invalid", "conversion", "directions", "prefixAndCost")),
                     ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
