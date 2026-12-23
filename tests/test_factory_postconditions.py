# SPDX-License-Identifier: Apache-2.0
"""Exercise both levels of factory import verification without running koto."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_factory_postconditions as factory
import pool_balance_clauses as pool


class SaleImports(unittest.TestCase):
    def test_cancels_exactly_the_factory_transfers(self):
        original = (ROOT / factory.FACTORY).read_text()
        extended = factory.annotated(original)
        factory.check_program(original, extended)
        self.assertEqual(extended.count("ensures("), original.count("ensures(") + 4)
        self.assertEqual(extended.count(pool.SUPPLY), 2)
        for name in factory.METHODS:
            header = extended.split(f"kotoage fn {name}(", 1)[1].split("{", 1)[0]
            claim = header.split("ensures(")[-1]
            self.assertIn("forall(AccountId who, AssetDefinitionId coin:", claim)
            self.assertNotIn("implies(", claim)
            self.assertEqual(claim.count(pool.DELTA), 2)
            self.assertEqual(claim.count("claim_inventory_amount"), 4 if name.startswith("finalize") else 0)
            self.assertEqual(claim.count("TreasuryPaymentReleased.get(sale)"), 4)
            for field in ("SeedPaymentUsed", "SeedSaleUsed"):
                self.assertEqual(claim.count(field + ".get(sale)"), 4)
        for before, after in (
            ("+ (who == context::authority()", "- (who == context::authority()"),
            ("- (who == FactoryAccount", "+ (who == FactoryAccount"),
            ("+ (who == FactoryAccount", "- (who == FactoryAccount"),
            ("- (who == Treasury.get(sale)", "+ (who == Treasury.get(sale)"),
            ("? claim_inventory_amount : 0", "? 0 : claim_inventory_amount"),
            ("? TreasuryPaymentReleased.get(sale)", "? SeedSaleUsed.get(sale)"),
            ("SeedPaymentUsed.get(sale).unwrap_or(0) + SeedSaleUsed.get(sale)", "SeedSaleUsed.get(sale)"),
            ("coin == (PaymentAsset.get(sale)", "coin == (SaleAsset.get(sale)"),
            ("amount: claim_inventory_amount,", "amount: zero_quantity(),"),
        ):
            with self.subTest(clause=before):
                self.assertIn(before, extended)
                with self.assertRaises(ValueError):
                    factory.check_program(original, extended.replace(before, after, 1))

    def test_executor_without_pool_cannot_discharge_factory_claims(self):
        units = []
        for name, count in factory.METHODS.items():
            claims = [{"id": f"SaleFactory::{name}/ensures/{i}", "kind": "ensures",
                       "title": str(i), "status": "unknown" if i >= count else "proved"}
                      for i in range(count + 2)]
            units.append({"name": name, "kind": "kotoage", "obligations": claims})
        failure = {"id": "SaleFactory::LaunchpadLiquidityExecutor/unsupported/0",
                   "status": "unsupported", "title": "specification that is not proved"}
        dependency = {"name": "LaunchpadLiquidityExecutor", "kind": "callee",
                      "obligations": [failure]}
        with patch.object(factory, "SPEC", factory.specification_hash(units)):
            for partial in (False, True):
                report = {"assumptions": [pool.QUEUED_RULE],
                          "units": units + ([dependency] if partial else [])}
                factory.check_missing(report, partial=partial)
                for entry in units:
                    for claim in entry["obligations"][-2:]:
                        with patch.dict(claim, status="proved"), self.assertRaises(ValueError):
                            factory.check_missing(report, partial=partial)
                with self.assertRaises(ValueError):
                    factory.check_missing(dict(report, assumptions=[]), partial=partial)
                with self.assertRaises(ValueError):
                    factory.check_missing(dict(report, assumptions=[pool.QUEUED_RULE, "calls enter X"]),
                                          partial=partial)
            with patch.dict(failure, title="unrelated failure"), self.assertRaises(ValueError):
                factory.check_missing(report, partial=True)
