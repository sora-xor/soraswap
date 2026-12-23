# SPDX-License-Identifier: Apache-2.0
"""Offline controls for the differential IVM tag queries."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import compare_tags as tags


class TagComparison(unittest.TestCase):
    def test_edges(self):
        rows = tags.samples()
        self.assertEqual(rows, sorted(set(rows)))
        self.assertGreater(len(rows), 4000)
        for row in rows:
            self.assertTrue(all(a < b for a, b in row.labels))
            self.assertTrue(all(before[1] < after[0] for before, after in zip(row.labels, row.labels[1:])))
            self.assertFalse(row.mask & 1)
            a, b, length, *_ = map(int, row.line().split())
            self.assertEqual((a + length) & tags.U64, b)
        indexed = set(rows)
        for zk in (False, True):
            for base in (tags.HEAP, tags.STACK):
                labels = ((base, base + 8), (base + 10, base + 11),
                          (base + 14, base + 17), (base + 24, base + 32))
                for a, b in [(0, 8), (1, 7), (8, 10), (10, 11), (7, 15), (0, 32), (32, 32), (1, 0)]:
                    self.assertIn(tags.Case(labels, base + a, base + b, zk), indexed)
            s = tags.STACK
            mixed = ((tags.HEAP + 1, tags.HEAP + 10), (s, s + 8), (s + 16, s + 32))
            for stack in (7, 8, 9):
                self.assertIn(tags.Case(mixed, s, s + 8, zk, stack), indexed)
            for labels in ((), mixed, ((0, tags.U64),)):
                for a, b in ((0, tags.U64), (tags.U64 - 7, 0), (tags.U64, tags.U64)):
                    self.assertIn(tags.Case(labels, a, b, zk), indexed)
            for x, y in [(0, 0), (2, 1), (1, 2), (31, 31), (17, 31)]:
                for mask in (0, 2, 4, 6, 1 << 17, 1 << 31, 0xFFFF_FFFE):
                    self.assertIn(tags.Case(mixed, s, s + 8, zk, mask=mask, x=x, y=y), indexed)

    def test_all_fields_compared(self):
        rows = tags.samples()[:2]
        first = "8|true|true|false|true|true|false|false|true|true|true|false".split("|")
        expected = ["|".join(first), "|".join(reversed(first))]
        tags.compare(rows, expected, expected)
        for index in range(len(first)):
            changed = first.copy()
            changed[index] += "x"
            with self.subTest(index=index), self.assertRaises(ValueError):
                tags.compare(rows, expected, ["|".join(changed), expected[1]])
        for bad in (expected[:1], expected * 2, expected[::-1], ["bad", "bad"]):
            with self.assertRaises(ValueError):
                tags.compare(rows, bad, expected)
        with self.assertRaises(ValueError):
            tags.compare([], [], [])

    def test_unique_rust_methods(self):
        def methods(names, visibility=""):
            return "".join(f"    {visibility}fn {name}() {{\n    }}\n" for name in names)

        labels = methods(tags.RANGES, "pub(super) ")
        memory = "    pub const STACK_START: u64 = 1;\n" + methods(["stack_top"], "pub ")
        registers = methods(["tag"], "pub ")
        owner = methods(tags.METHODS)
        count = "    pub const REGISTER_COUNT: usize = 32;\n"
        sources = [labels, memory, registers, owner, count]
        with patch.object(Path, "read_text", side_effect=sources):
            fixture = tags.rust_source(ROOT)
        for line in "".join(sources).splitlines():
            if "fn " in line or "const " in line:
                self.assertEqual(fixture.count(line), 1)
        for index in range(len(sources)):
            for replacement in ("", sources[index] * 2):
                changed = sources.copy()
                changed[index] = replacement
                with self.subTest(index=index), patch.object(Path, "read_text", side_effect=changed):
                    with self.assertRaises(ValueError):
                        tags.rust_source(ROOT)
