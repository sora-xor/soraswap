# SPDX-License-Identifier: Apache-2.0
"""Reject deposits whose token supply test is missing, late or conditional."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_issued_supply as proof
import verify_contract_proofs as policy


class IssuedSupply(unittest.TestCase):
    def setUp(self):
        self.n3x = proof.hub.CONTRACT.read_text()
        self.manager = proof.vault.CONTRACT.read_text()
        self.model = proof.MODEL.read_text()

    def rejected(self, which, old, new):
        sources = {"n3x": self.n3x, "manager": self.manager, "model": self.model}
        self.assertEqual(sources[which].count(old), 1, old)
        sources[which] = sources[which].replace(old, new)
        with self.subTest(old=old), self.assertRaises(ValueError):
            proof.check(sources["n3x"], sources["manager"], sources["model"])

    def test_changed_sources_are_rejected(self):
        proof.check(self.n3x, self.manager, self.model)
        for which, old, new in (
            ("n3x", "assert_supply_issued_by_hub(N3xAsset, TotalN3x);", ""),
            ("n3x", "assert_supply_issued_by_hub(N3xAsset, TotalN3x);",
             "if TotalN3x > 0 { assert_supply_issued_by_hub(N3xAsset, TotalN3x); }"),
            ("n3x", "assert_supply_issued_by_hub(n3x_asset, 0);", "assert_supply_issued_by_hub(n3x_asset, 1);"),
            ("n3x", "definition.total_quantity <= issued", "definition.total_quantity >= issued"),
            ("manager", "definition.total_quantity <= issued", "definition.total_quantity < issued"),
            ("model", "decide (l.supply token ≤ issued)", "decide (l.supply token ≤ issued + 1)"),
        ):
            self.rejected(which, old, new)

    def test_policy_separates_supply_from_precision(self):
        self.assertEqual(policy.supply_reads(self.n3x), {"assert_supply_issued_by_hub": "n3x_asset"})
        self.assertEqual(policy.scale_reads(self.n3x), {"asset_scale": "asset"})
        for old, new in (("definition.total_quantity <= issued", "definition.total_quantity <= issued + 1"),
                         ("definition.total_quantity <= issued", "issued >= 0")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                policy.scale_reads(self.n3x.replace(old, new))


if __name__ == "__main__":
    unittest.main()
