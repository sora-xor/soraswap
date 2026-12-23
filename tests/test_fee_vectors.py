# SPDX-License-Identifier: Apache-2.0
"""Fixed execution fee checks without a native library build."""
from collections import Counter
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fee_vectors as proof


class FeeVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        modules = ("SoraSwap.FeeLimits", "SoraSwap.PinPricing")
        lib = ROOT / "formal/.lake/build/lib/lean"
        if not all((lib / (name.replace(".", "/") + ".olean")).is_file() for name in modules):
            build_lean_modules(*modules)
        cls.output = proof.lean()

    def test_exact_inventory(self):
        proof.compare(self.output, "Lean")
        self.assertEqual(len(set(proof.inputs().splitlines())), len(proof.VECTORS))
        self.assertEqual(Counter(op for op, _, _ in proof.VECTORS),
                         {"compare": 174, "fees": 44, "pin": 50, "limits": 268})
        scales = set()
        for op, args, _ in proof.VECTORS:
            if op == "compare":
                scales.update(args[1::2])
            if op == "limits":
                for units in (args[1], args[3], *args[6::3]):
                    self.assertTrue(proof.fits(units))
        self.assertEqual(scales, set(range(29)))

    def test_output_drift(self):
        rows = self.output.splitlines(keepends=True)
        for bad in (rows[1:], rows + rows[-1:], rows[::-1]):
            with self.assertRaises(ValueError):
                proof.compare(b"".join(bad), "changed")
        for i, row in enumerate(rows):
            changed = rows.copy()
            changed[i] = (b"1" if row[:1] == b"0" else b"0") + row[1:]
            with self.assertRaisesRegex(ValueError, f"vector {i} "):
                proof.compare(b"".join(changed), "changed")

    def test_mantissa_and_intermediate_overflow(self):
        m = proof.MAX
        self.assertTrue(proof.fits(m * proof.UNIT))
        self.assertFalse(proof.fits((m + 1) * proof.UNIT))
        self.assertTrue(proof.fits(2*m + 6))  # normalizes one decimal place
        self.assertFalse(proof.fits(2*m))
        self.assertEqual(proof.fees([6, 28, m, 28, 0, 0, 0, 0], [2, 0, 0, 0, 1]), "none 0")
        self.assertEqual(proof.fees([m, 28, 3, 28, 0, 0, 0, 0], [1, 0, 0, 0, 1]), f"{m+3} 0")
        self.assertEqual(proof.fees([0, 0]*4, [proof.U64]*5), f"0 {proof.U64**2 * proof.UNIT}")
        for malformed in ((0, 1), (10, 1), (m+1, 0), (1, 29)):
            with self.assertRaises(ValueError):
                proof.units(*malformed)

    def test_pin_rounding_and_window(self):
        half = proof.MONTH // 2
        for enabled, delta, nanos in ((0, -1, 0), (0, 0, 1), (0, 1, 1), (1, -1, 1)):
            result = proof.pin(enabled, 1, 9, proof.GIB, 1, 0, half + delta, 1)
            self.assertEqual(result, str(nanos * 10**19))
        self.assertEqual(proof.pin(1, 1, 9, proof.GIB, 1, 0, 1, proof.MONTH), str(10**19))
        self.assertEqual(proof.pin(1, 5, 1, proof.U64, 2, 0, proof.U64, 1), "none")
        self.assertNotEqual(proof.pin(0, 5, 1, proof.U64, 2, 0, proof.U64, 1), "none")

    def test_first_kind_and_zero_charge(self):
        self.assertEqual(proof.limits(0, 0, 0, 0), "1")
        self.assertEqual(proof.limits(1, 0, 1, 2, 1, 1, 2), "0")
        self.assertEqual(proof.limits(1, 2, 1, 2, 0, 1, 2, 1, 1, 2), "1")
        self.assertEqual(proof.limits(1, 2, 1, 2, 0, 1, 2, 1, 3, 2, 1, 1, 2), "0")

    def test_native_slice_guard(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native fee source checks require an Iroha workspace")
        src = proof.guard.sources(iroha)
        rust = proof.probe_source(src)
        for section in ("amount", "limits"):
            self.assertIn(proof.guard.sections(src)[section], rust)
        changed = src["executor"].replace("fee.checked_add(&delta)", "Ok(fee)")
        with self.assertRaises(ValueError):
            proof.probe_source({**src, "executor": changed})
