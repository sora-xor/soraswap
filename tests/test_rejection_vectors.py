# SPDX-License-Identifier: Apache-2.0
"""Synthetic rejection budget tests. Native library builds remain optional."""
from collections import Counter
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_rejection_vectors as proof


class RejectionVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        module = "SoraSwap.RejectionBudget"
        lib = ROOT / "formal/.lake/build/lib/lean"
        if not (lib / (module.replace(".", "/") + ".olean")).is_file():
            build_lean_modules(module)
        cls.output = proof.lean(proof.VECTORS)

    def test_lean_inventory(self):
        proof.compare(proof.VECTORS, self.output)
        self.assertEqual(len(set(proof.inputs(proof.VECTORS).splitlines())), 164)
        self.assertEqual(Counter(map(proof.decide, proof.VECTORS)), {0: 112, 1: 18, 2: 34})
        tags = tuple(proof.native_tags())
        self.assertEqual(len(set(tags)), len(tags))
        self.assertEqual(Counter(t.split("-")[0] for t in tags), {"regular": 138, "c10": 138})

    def test_result_drift(self):
        answers = self.output.splitlines(keepends=True)
        for bad in (answers[1:], answers + answers[-1:], answers[::-1]):
            with self.assertRaises(ValueError):
                proof.compare(proof.VECTORS, b"".join(bad))
        for i, answer in enumerate(answers):
            bad = answers.copy()
            bad[i] = b"0\n" if answer != b"0\n" else b"1\n"
            with self.assertRaisesRegex(ValueError, f"vector {i} "):
                proof.compare(proof.VECTORS, b"".join(bad))

    def test_receipt_and_lifecycle_fallback(self):
        row = proof.Row(1, 1, 1, 1, 33000, 17000, 16384, 17000, 51000, 150, 17000, 1, 17000)
        self.assertEqual(proof.decide(row), 2)
        self.assertEqual(proof.decide(row._replace(receipt=16385)), 0)
        self.assertEqual(proof.decide(row._replace(ceiling=16999)), 0)
        self.assertEqual(proof.decide(row._replace(ceiling=16999, lifecycle=0)), 2)
        self.assertEqual(proof.decide(row._replace(max_row=33000)), 1)
        for field in ("network", "rejected", "same", "clean"):
            self.assertEqual(proof.decide(row._replace(**{field: 0})), 0)

    def test_aggregate_boundary(self):
        for later in (0, 375):
            row = proof.Row(1, 1, 1, 1, 4096, 375, 300, 4096, proof.U64, 0, later, 1, 375)
            for room, expected in ((4096, 1), (4095, 2), (375, 2), (374, 0)):
                self.assertEqual(proof.decide(row._replace(prior=proof.U64 - later - room)), expected)

    def test_refuse_bad_native_evidence(self):
        # Use a small synthetic transcript to test the native output reader.
        full = b"regular-0-pin-exact 1 1 1 1 4400 400 290 4400 4950 150 400 0 400 1\n"
        tight = b"c10-1-call-ceiling 1 1 1 1 4400 400 290 4399 4950 150 399 1 399 0\n"
        tags = ("regular-0-pin-exact", "c10-1-call-ceiling")
        with patch.object(proof, "native_tags", return_value=tags):
            rows = proof.parse_native(full + tight)
            self.assertEqual(list(map(proof.decide, rows)), [1, 0])
            for invalid in (
                full, tight + full, full + tight + tight,
                full + tight.replace(b"290", b"0"),
                full + tight.replace(b"399 0\n", b"399 2\n"),
                full + tight.replace(b"4399", b"4400").replace(b"399 0\n", b"399 1\n"),
                full + tight.replace(b"1 399 0\n", b"0 399 0\n"),
                full + tight.replace(b"4950", b"-1"),
                full + tight.replace(b"4950", str(proof.U64 + 1).encode("ascii")),
            ):
                with self.assertRaises(ValueError):
                    proof.parse_native(invalid)


if __name__ == "__main__":
    unittest.main()
