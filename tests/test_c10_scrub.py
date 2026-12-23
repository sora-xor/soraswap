# SPDX-License-Identifier: Apache-2.0
"""Offline controls for the differential IVM private cleanup fixtures."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import compare_scrub as scrub


class ScrubComparison(unittest.TestCase):
    def test_edges(self):
        rows = scrub.samples()
        self.assertEqual(rows, sorted(set(rows)))
        self.assertGreater(len(rows), 2000)
        h, s = scrub.HEAP, scrub.STACK
        seed = ((h + 3, h + 8), (h + 12, h + 15), (h + 20, h + 24), (s, s + 2), (s + 8, s + 11))
        for a, b in [(4, 7), (13, 14), (21, 23)]:
            self.assertIn(scrub.Case(seed, h + a, h + b, False), rows)
        for a, b in [(8, 12), (8, 20), (0, 24), (33, 32)]:
            self.assertIn(scrub.Case(seed, h + a, h + b, True), rows)
        self.assertIn(scrub.Case(seed, scrub.U64 - 1, scrub.U64, True), rows)
        self.assertIn(scrub.Case(seed, 0, 0, False, heap=24, stack=11, size=s + 10), rows)
        for tagged in (False, True):
            for cap in (16, 17):
                for mode in (0, 1, 2):
                    for ordinal in (scrub.U64 - 5, scrub.U64):
                        self.assertIn(scrub.Case(seed, 0, 0, tagged, recorder=mode,
                                                capacity=cap, ordinal=ordinal), rows)

    def test_all_fields_compared(self):
        rows = scrub.samples()[:2]
        first = ["false", "1-3", "1-3", "true", "1-3", "0,0", "true", "7:rows",
                 "", "true:words", "true", "true"]
        expected = ["|".join(first), "|".join(reversed(first))]
        scrub.compare(rows, expected, expected)
        for index in range(len(first)):
            changed = first.copy()
            changed[index] += "x"
            with self.subTest(index=index), self.assertRaises(ValueError):
                scrub.compare(rows, expected, ["|".join(changed), expected[1]])
        for bad in (expected[:1], expected * 2, expected[::-1], ["bad", "bad"]):
            with self.assertRaises(ValueError):
                scrub.compare(rows, bad, expected)
        with self.assertRaises(ValueError):
            scrub.compare([], [], [])

    def test_unique_rust_methods(self):
        def methods(names, visibility):
            return "".join(f"    {visibility}fn {name}() {{\n    }}\n" for name in names)

        tags = methods(scrub.METHODS, "pub(super) ")
        memory = ("    pub const HEAP_START: u64 = 1;\n    pub const STACK_START: u64 = 2;\n"
                  + methods(["stack_top"], "pub "))
        scrubber = methods(["scrub_private_ranges"], "pub(crate) ")
        recorder = methods(["record_private_scrub"], "pub(crate) ")
        registers = methods(["has_private", "scrub_private"], "pub(crate) ")
        owner = methods(["scrub_private_memory", "scrub_private_state"], "pub(super) ")
        sources = [tags, memory, scrubber, recorder, registers, owner]
        with patch.object(Path, "read_text", side_effect=sources):
            fixture = scrub.rust_source(ROOT)
        for line in "".join(sources).splitlines():
            if "fn " in line:
                self.assertEqual(fixture.count(line), 1)
        for index in range(len(sources)):
            for replacement in ("", sources[index] * 2):
                changed = sources.copy()
                changed[index] = replacement
                with self.subTest(index=index), patch.object(Path, "read_text", side_effect=changed):
                    with self.assertRaises(ValueError):
                        scrub.rust_source(ROOT)
