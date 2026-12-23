# SPDX-License-Identifier: Apache-2.0
"""Compare the perps funding index with exact arithmetic and mutate its source."""
from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_funding_accrual as proof
from lean_test_support import build_lean_modules


def reference(rate, interval, steps):
    """Add the exact share of every step. Return it in units of 1 / interval bps."""
    period = max(interval, 1)
    total = sum((Fraction(rate * min(passed, period), period)
                 for passed, running in steps if running), Fraction(0))
    return total * period


class FundingAccrual(unittest.TestCase):
    def test_index(self):
        cases = [(rate, interval, steps) for rate, interval in itertools.product(
            (0, 1, -1, 7, -7, 25, -10_000, 10**9), (0, 1, 3, 60, 7200))
            for steps in ([(1, True)] * 5, [(2, True), (1, False), (4, True)],
                          [(0, True), (10**6, True)], [(1, True)] * 60 + [(59, True)])]
        rows = ",\n".join("run ({}) ({}) [{}]".format(rate, interval, ",".join(
            f"({p},{int(r)})" for p, r in steps)) for rate, interval, steps in cases)
        build_lean_modules("SoraSwap.FundingAccrual")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", capture_output=True, text=True, input=f"""
import SoraSwap.FundingAccrual
open SoraSwap.FundingAccrual SoraSwap.FundingAccrual.Projection
def run (rate interval : Int) (steps : List (Int × Int)) : List Int :=
  let x := steps.foldl (fun x s => advance x rate (funded 1 0 s.2 s.1 interval) interval) ⟨0,0⟩
  [total x interval, x.whole, x.rest]
example : funded 0 0 1 9 5 = 0 ∧ funded 1 1 1 9 5 = 0 ∧ funded 1 0 0 9 5 = 0 ∧
    funded 1 0 1 9 5 = 5 ∧ funded 1 0 1 3 5 = 3 := by decide
#eval [{rows}]
""")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, (total, whole, rest) in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                exact, period = reference(*case), max(case[1], 1)
                self.assertEqual(total, exact)
                self.assertLess(abs(rest), period)
                self.assertLess(abs(whole - exact / period), 1)

    def test_changed_sources_are_rejected(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        call = "accrue_market_funding("
        for old, new, count in (
            ("PerpsLifecycleEnabled * (1 - PerpsAutomationSafeMode)", "PerpsLifecycleEnabled", 1),
            ("let funded = running * PerpsMarketActive.get(key: market_id).unwrap_or(default: 0);",
             "let funded = running;", 1),
            ("b: interval_slots,", "b: 1_000_000,", 1),
            ("let advance_bps = accrued / interval_slots;", "let advance_bps = accrued;", 1),
            ("PerpsMarketFundingSlot[market_id] = context::block_height();", "", 2),
            ("PerpsMarketFundingRemainder[market_id] = 0;", "", 3),
            ("require(enabled == 0 || enabled == 1, PerpsEngineError::InvalidEnabled);", "", 1),
            ("require(safe_mode == 0 || safe_mode == 1, PerpsEngineError::InvalidSafeMode);", "", 2),
        ):
            self.assertEqual(source.count(old), count, old)
            parts = source.split(old)
            for at in range(count):
                with self.subTest(old=old, at=at), self.assertRaises(ValueError):
                    proof.check(old.join(parts[:at+1]) + new + old.join(parts[at+1:]), model)
        # Removing the accrual from any one caller restores the old defect.
        sites = [i for i in range(len(source)) if source.startswith(call, i) and source[i-3:i] != "fn "]
        self.assertGreaterEqual(len(sites), 6)
        for at in sites:
            with self.subTest(at=at):
                end = source.index(");", at) + 2
                with self.assertRaises(ValueError):
                    proof.check(source[:at] + source[end:], model)
        with self.assertRaises(ValueError):
            proof.check(source, model.replace("* (1 - safe) ", ""))


if __name__ == "__main__":
    unittest.main()
