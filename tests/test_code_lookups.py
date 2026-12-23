# SPDX-License-Identifier: Apache-2.0
"""Regression checks for private lookup substitution and typed quote terms."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeLookups
import SoraSwap.CodeResolved
open SoraSwap SoraSwap.CodeFacts SoraSwap.CodeLookups SoraSwap.CodeRecipes
open SoraSwap.CodeResolved (decode)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
"""


class CodeLookupsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeLookups", "SoraSwap.CodeResolved")

    def test_call_descriptor(self):
        check_bundle(MODEL + """
example : splice 681 (.param 0) (.result 681 1 0 (.pair (.lit 4) (.num 0))) =
    some (.lit 4) := by decide +kernel
example : splice 681 (.param 0) (one 4087 1 0) = none := by decide +kernel
example : splice 681 (.param 0) (one 681 2 0) = none := by decide +kernel
example : splice 681 (.param 0) (one 681 1 1) = none := by decide +kernel
example : splice 681 (.param 0) (.result 681 1 0 (.pair (.lit 4) (.num 1))) =
    none := by decide +kernel
""", ROOT / "formal")

    def test_selection_and_substitution(self):
        check_bundle(MODEL + """
def caller : Bank := bank [(.reg 6,one 4087 1 0),(.reg 4,one 4087 1 0),
    (.stack 56,indexed 15 1 25 (one 681 1 0))]
def child (value : Word) := bank [(.out 0,value)]
example : inbound.resolve caller (child (indexed 31 3 57 (.param 0))) (.lit 66) =
    some (indexed 31 3 57 (.lit 66)) := by decide +kernel
example : outbound.resolve caller (child (.value 31 (.lit 45))) (.lit 66) =
    some (.value 31 (.lit 45)) := by decide +kernel
example : settle.resolve caller (child (indexed 1 1 30 (.param 0))) (.lit 66) =
    some (indexed 15 1 25 (indexed 1 1 30 (.lit 66))) := by decide +kernel
example : settle.resolve caller (child (.param 0)) (.lit 66) =
    some (indexed 15 1 25 (.lit 66)) := by decide +kernel
example : settle.resolve caller (bank [(.out 8,.param 0)]) (.lit 66) = none := by decide +kernel
""", ROOT / "formal")

    def test_public_types_and_quote_slots(self):
        check_bundle(MODEL + """
example : decode jobs[0] (.param 2) =
    some (.param ⟨"recipient",.account⟩) := by decide +kernel
example : decode jobs[1] (.param 2) =
    some (.param ⟨"recipient",.name⟩) := by decide +kernel
example : decode jobs[0] (.param 4) = none := by decide +kernel
example : decode jobs[3] (one 2821 6 2) =
    some (.redeemed 2 ⟨"n3x_amount",.quantity⟩) := by decide +kernel
example : decode jobs[3] (one 2821 6 3) = none := by decide +kernel
example : decode jobs[3] (one 2821 3 2) = none := by decide +kernel
example : decode jobs[4] (one 2821 6 0) = none := by decide +kernel
example : decode jobs[5] minted = some (.minted ⟨"usdt_in",.quantity⟩
    ⟨"usdc_in",.quantity⟩ ⟨"kusd_in",.quantity⟩) := by decide +kernel
example : decode jobs[3] minted = none := by decide +kernel
example : decode jobs[8] (indexed 15 1 25 (one 681 1 0)) =
    some (.indexed "MarketNavAsset" .asset (.redemptionMarket redemption)) := by decide +kernel
example : decode jobs[8] (indexed 15 1 25 .authority) = none := by decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
