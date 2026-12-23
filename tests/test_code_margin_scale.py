# SPDX-License-Identifier: Apache-2.0
"""Settlement ticks and precision of aggregate and per-account collateral."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_history import MODEL as HISTORY
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMarginScale\n" + HISTORY + """
open CodeMarginScale (enforce)
def tick (a : Ledger.Asset) := if a = 10 then 100 else 1
set_option exponentiation.threshold 512
def sc (a : Ledger.Asset) := if a = 10 then 26 else 28
theorem units : LedgerScale.tick sc = tick := by
  funext a
  by_cases same : a = 10 <;> simp [LedgerScale.tick,tick,sc,same]

theorem precise : LedgerScale.Safe sc till := by
  refine ⟨backed,?_,?_,?_,?_⟩
  · intro a; unfold sc; split <;> decide
  · intro a
    rw [units]
    by_cases same : a = 10
    · subst a; decide +kernel
    · simp [till,same]
  · intro a i
    rw [units]
    by_cases same : a = 10
    · subst a
      have all : ∀ j : Fin 4, tick 10 ∣ till.balance 10 j := by decide +kernel
      exact all i
    · simp [till,same]
  · intro a
    rw [LedgerScale.limit,units]
    by_cases same : a = 10
    · subst a; decide +kernel
    · simp [till,same,tick]
theorem unit : cfg.tick = LedgerScale.tick sc cfg.asset := by rw [units]; rfl
def checked (xs : List (Attempt 4 3)) := run cfg start (xs.map (enforce sc))
"""


class MarginScaleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginScale")

    def test_amounts_and_exposure_dust(self):
        check_bundle(MODEL + """
def amounts := [deposit 201,deposit 500,withdraw 33,withdraw 100,approve 501,lock 501,liquidate]
def gross := run cfg start amounts
def exactRun := checked amounts
#guard gross.2 == [true,true,true,true,true,true,false]
#guard exactRun.2 == [false,true,false,true,true,true,true]
#guard currency exactRun.1 == [1100,100,1200,0]
#guard row exactRun.1 0 == some (0,0,0,501,10000*S,1)
example : LedgerScale.Safe sc exactRun.1.ledger :=
  (CodeMarginScale.checkedRun config unit precise safe amounts).2.1
""", ROOT / "formal")

    def test_vault_scale_and_surplus(self):
        check_bundle(MODEL + """
def attempt := calls ++ [act 2 1 (.deposit 200),act 2 1 (.deposit 11)]
def y := checked attempt
#guard currency y.1 == [1000,300,1100,0]
#guard outstanding y.1.account == 200 && free cfg y.1 == 100
example : LedgerScale.AtScale 26 (outstanding y.1.account) ∧
    LedgerScale.AtScale 26 (free cfg y.1) ∧
    ∀ i, LedgerScale.AtScale 26 (counted (y.1.account i)) :=
  (CodeMarginScale.checkedRun config unit precise safe attempt).2.2.2.2.2
""", ROOT / "formal")

    def test_arbitrary_checked_attempts(self):
        check_bundle(MODEL + """
example (xs : List (Attempt 4 3)) :
    let actions := xs.map (enforce sc)
    let t := (run cfg start actions).1
    Sound cfg t ∧ LedgerScale.Safe sc t.ledger ∧ t.ledger.supply = till.supply ∧
      CodeMarginScale.Fits sc (journal cfg start actions) ∧
      t.ledger.balance 10 1 = outstanding t.account + 100 + released cfg start actions :=
  CodeMarginScale.started config unit precise xs
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
