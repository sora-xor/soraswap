# SPDX-License-Identifier: Apache-2.0
"""Fixed sponsor budget vectors with Lean and optional local Rust source."""
from collections import Counter
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sponsor_vectors as proof


class SponsorVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (ROOT / "formal/.lake/build/lib/lean/SoraSwap/SponsorCases.olean").is_file():
            build_lean_modules("SoraSwap.SponsorCases")
        cls.output = proof.lean()

    def test_inventory_and_lean(self):
        proof.compare(self.output, "Lean")
        self.assertEqual(len(set(proof.inputs().splitlines())), len(proof.VECTORS))
        outcomes = Counter(proof.decide(row)[1:] for row in proof.VECTORS)
        self.assertEqual(outcomes, {(1, 1): 152, (0, 1): 8, (0, 0): 201})
        for row in proof.VECTORS:
            self.assertGreater(row.period, 0)
            self.assertGreaterEqual(min(row), 0)
            self.assertLessEqual(max(row), proof.U64)
            self.assertLessEqual(row.tx, min(row.block, row.user))
            self.assertLessEqual(max(row.block, row.user), row.program)

    def test_protocol_requires_exact_results(self):
        lines = self.output.splitlines(keepends=True)
        for bad in (self.output[:-1], self.output + lines[0], b"".join(lines[1:]),
                    b"0 0 0\n" + b"".join(lines[1:]), self.output.replace(b" ", b"  ")):
            with self.assertRaises(ValueError):
                proof.compare(bad, "altered")

    def test_height_and_input_bounds(self):
        row = proof.VECTORS[0]
        for height, expected in ((0, 0), (1, 0), (10, 0), (11, 1), (20, 1), (21, 2)):
            self.assertEqual(proof.decide(row._replace(height=height, period=10))[0], expected)
        self.assertEqual(proof.decide(row._replace(height=proof.U64, period=1))[0], proof.U64 - 1)
        for bad in (row._replace(period=0), row._replace(height=-1), row._replace(gas=proof.U64 + 1)):
            with self.assertRaises(ValueError):
                proof.decide(bad)

    def test_aggregate_and_individual_limits(self):
        row = proof.Row(11, 10, 9, 10, 12, 11, 5, 14, 1, 3, 2, 6, 3)
        self.assertEqual(proof.decide(row), (1, 1, 1))
        self.assertEqual(proof.decide(row._replace(tx=8)), (1, 0, 1))
        self.assertEqual(proof.decide(row._replace(tx=5)), (1, 0, 0))
        for field in ("floor", "block_spent", "program_spent", "user_spent"):
            tight = row._replace(**{field: getattr(row, field) + 1})
            self.assertEqual(proof.decide(tight), (1, 0, 0))
            self.assertEqual(proof.decide(tight._replace(gas=5)), (1, 1, 1))
        self.assertEqual(proof.decide(row._replace(vault=0, gas=0, nexus=0)), (1, 1, 1))

    def test_guarded_native_capacity_and_posting(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native sponsor excerpts require an Iroha workspace")
        src = proof.guard.sources(iroha)
        rust = proof.probe_source(src)
        self.assertNotIn("// __", rust)
        self.assertTrue(proof.guard.sections(src)["capacity"] in rust)
        self.assertTrue(proof.guard.item(src["executor"], "    fn increment_fee_sponsor_counter(") in rust)
        for expression in ("actual > limit", "if vault_balance < required", "if amount > budget.per_transaction",
                           "block_height.saturating_sub(1) / budget.epoch_length_blocks.get()",
                           "vault.balance.checked_sub(amount)", "Self::increment_fee_sponsor_counter("):
            with self.subTest(expression=expression):
                self.assertTrue(expression in rust)
                changed = src["executor"].replace(expression, "other")
                with self.assertRaises(ValueError):
                    proof.probe_source({**src, "executor": changed})
