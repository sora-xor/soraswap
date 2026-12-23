# SPDX-License-Identifier: Apache-2.0
"""Boundary and drift checks for the executable State generation vectors."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_queue_clock as proof
from check_queue_clock import MAX, VECTORS, expected


class QueueClock(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (ROOT / "formal/.lake/build/lib/lean/SoraSwap/QueueClock.olean").is_file():
            build_lean_modules("SoraSwap.QueueClock")
        cls.output = proof.lean()

    def test_inventory_and_lean(self):
        proof.compare(self.output, "Lean")
        self.assertEqual(len(set(VECTORS)), 2802)
        self.assertEqual(len(proof.inputs().splitlines()), 2802)
        writes = [v for v in VECTORS if v[0] == "write"]
        pairs = [v for v in VECTORS if v[0] == "pair"]
        self.assertEqual((len(writes), len(pairs)), (174, 2628))
        self.assertEqual(sum(expected(*v).startswith("none ") for v in writes), 88)
        self.assertEqual(sum(expected(*v) == "1" for v in pairs), 87)
        self.assertEqual(sum(v[1] % 2 for v in writes), 87)

    def test_odd_and_exhausted_writers(self):
        self.assertEqual(expected("write", 0), "1 2")
        self.assertEqual(expected("write", MAX - 3), f"{MAX - 2} {MAX - 1}")
        for g in (1, 3, MAX - 2, MAX - 1, MAX):
            self.assertIn(("write", g), VECTORS)
            self.assertEqual(expected("write", g), f"none {g}")
        # A completed final generation is readable despite refusing another write.
        self.assertEqual(expected("pair", MAX - 1, MAX - 1), "1")

    def test_reader_requires_equal_completed_samples(self):
        for before, after, answer in (
            (0, 0, "1"), (1, 1, "0"), (0, 1, "0"), (0, 2, "0"), (2, 0, "0"),
            (2**63, 2**63, "1"), (2**63, 0, "0"), (MAX - 3, MAX - 1, "0"),
            (MAX - 1, 0, "0"), (MAX, MAX, "0"),
        ):
            self.assertIn(("pair", before, after), VECTORS)
            self.assertEqual(expected("pair", before, after), answer)

    def test_range_and_arity(self):
        for case in (("write", MAX + 1), ("pair", -1, 1), ("pair", 0, MAX + 1),
                     ("write",), ("pair", 1), ("write", 1, 2), ("other", 0)):
            with self.assertRaises(ValueError):
                expected(*case)

    def test_exact_results(self):
        for bad in (self.output[:-1], self.output + b"0\n", self.output.replace(b"1 2\n", b"1 3\n", 1),
                    self.output.replace(b"none 1\n", b"none 2\n", 1),
                    self.output.replace(b"\n1\n", b"\n0\n", 1), self.output.replace(b"\n", b"\r\n"), b""):
            with self.assertRaises(ValueError):
                proof.compare(bad, "altered")

    def test_review_before_extraction(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native clock checks require an Iroha workspace")
        src = proof.guard.sources(iroha)
        code = proof.probe_source(src)
        self.assertNotIn("// __CLOCK__", code)
        for source, anchor in (
            ("state", "pub(crate) fn is_stable_state_view_generation("),
            ("generation", "impl<'state> StateViewPublication<'state> {"),
            ("generation", "impl Drop for StateViewGenerationWriteGuard<"),
            ("generation", "impl Drop for StateViewPublication<"),
        ):
            self.assertEqual(code.count(proof.guard.item(src[source], anchor)), 1)
        for source, old, new in (
            ("state", "before == after && after.is_multiple_of(2)", "before == after"),
            ("state", "before == after && after.is_multiple_of(2)", "after.is_multiple_of(2)"),
            ("generation", "before % 2, 0", "before % 2, 1"),
            ("generation", ".checked_add(2)", ".checked_add(1)"),
            ("generation", ".compare_exchange(before, before + 1,", ".compare_exchange(before, before + 2,"),
            ("generation", ".fetch_add(1, Ordering::AcqRel)", ".fetch_add(2, Ordering::AcqRel)"),
            ("generation", "*self.changed = true;", ""),
            ("generation", "self.publication.notify_waiters();", ""),
        ):
            with self.subTest(source=source, original=old, replacement=new):
                self.assertIn(old, code)
                mutated = src[source].replace(old, new)
                with self.assertRaisesRegex(ValueError, "review Iroha queue publication in generation$"):
                    proof.probe_source({**src, source: mutated})


if __name__ == "__main__":
    unittest.main()
