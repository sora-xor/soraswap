# SPDX-License-Identifier: Apache-2.0
"""Synthetic sponsor lock vectors and checks on the extracted Rust calculation."""
from collections import Counter
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sponsor_locks as proof
from check_sponsor_locks import MAX, Row, locked


class SponsorLocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (ROOT / "formal/.lake/build/lib/lean/SoraSwap/SponsorLocks.olean").is_file():
            build_lean_modules("SoraSwap.SponsorLocks")
        cls.output = proof.lean()

    def test_inventory_and_lean(self):
        proof.compare(self.output, "Lean")
        self.assertEqual(len(set(proof.inputs().splitlines())), 172)
        counts = Counter(locked(*case) for case in proof.VECTORS)
        self.assertEqual((sum(counts.values()), counts["error"], counts["0"]), (172, 93, 15))
        for height, rows in proof.VECTORS:
            self.assertTrue(0 <= height <= proof.U64 and len(rows) <= 256)
            for row in rows:
                self.assertTrue(0 <= row.program <= 255 and 0 <= row.asset <= 255)
                self.assertIn(row.decoded, (0, 1))
                self.assertTrue(all(0 <= v <= proof.U64 for v in (row.expiry, row.executed, row.settled)))
                self.assertTrue(proof.fits(row.allocation))

    def test_decode_precedes_selection_and_usage_follows_it(self):
        self.assertEqual(locked(10, ()), "0")
        bad = Row(executed=0, settled=0)
        self.assertEqual(locked(10, (bad,)), "error")
        for away in (bad._replace(expiry=9), bad._replace(program=1), bad._replace(asset=2)):
            self.assertEqual(locked(10, (away,)), "0")
            self.assertEqual(locked(10, (away._replace(decoded=0),)), "error")
        self.assertEqual(locked(proof.U64, (Row(expiry=proof.U64),)), "10")

    def test_usage_and_remaining(self):
        for executed, settled, expected in (
            (1, 1, "10"), (2, 2, "10"), (0, 1, "error"), (1, 0, "error"),
            (4, 7, "5"), (7, 4, "5"), (12, 12, "0"), (13, 12, "error"),
        ):
            self.assertEqual(locked(10, (Row(executed=executed, settled=settled),)), expected)
        self.assertEqual(locked(10, (Row(executed=4), Row(settled=5))), "15")

    def test_checked_decimal_subtraction_and_storage_order(self):
        self.assertEqual(locked(10, (Row(allocation=MAX * 10, executed=3),)), "error")
        rows = (Row(allocation=MAX), Row(allocation=1), Row(allocation=2))
        self.assertEqual(locked(10, rows), "error")
        self.assertEqual(locked(10, rows[1:] + rows[:1]), str(MAX + 3))
        self.assertEqual(locked(10, (Row(allocation=MAX * proof.UNIT),)), str(MAX * proof.UNIT))

    def test_exact_output(self):
        for bad in (self.output[:-1], self.output + b"0\n", self.output.replace(b"error", b"0"),
                    self.output.replace(b"\n", b"\r\n"), b""):
            with self.assertRaises(ValueError):
                proof.compare(bad, "altered")

    def test_native_guard(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native sponsor locks require an Iroha workspace")
        src = proof.guard.sources(iroha)
        code = proof.probe_source(src)
        method = proof.guard.item(src["world"], "    fn locked_fee_sponsor_vault_capacity(")
        self.assertEqual(code.count(method), 1)
        self.assertNotIn("// __LOCKED__", code)
        for old in ("&record.program_id != program_id", "&record.asset_definition_id != asset_definition_id",
                    "record.expires_at_height < at_height", "core::cmp::max(executed, settled)",
                    ".checked_sub(&spent)", "locked.checked_add(&remaining)"):
            with self.subTest(original=old):
                self.assertIn(old, method)
                changed = src["world"].replace(method, method.replace(old, "other"))
                with self.assertRaisesRegex(ValueError, "review Iroha sponsor fees in backing$"):
                    proof.probe_source({**src, "world": changed})
