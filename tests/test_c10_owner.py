# SPDX-License-Identifier: Apache-2.0
"""Offline controls for the synthetic IVM memory comparison."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import compare_owner as owner


class OwnerComparison(unittest.TestCase):
    def test_boundaries(self):
        rows = owner.samples()
        self.assertEqual(rows, sorted(set(rows)))
        self.assertGreater(len(rows), 500)
        full = (owner.HEAP, owner.INPUT - owner.HEAP, owner.STACK + 0x400000)
        for edge in (owner.HEAP, owner.INPUT, owner.OUTPUT, owner.OUTPUT + owner.CAP,
                     owner.STACK, full[2]):
            for addr, size in ((edge, 0), (edge - 1, 1), (edge - 1, 2), (edge, 1)):
                self.assertIn(owner.Case(*full, 0, addr, size), rows)
        for offset in (7, 8, 9):
            self.assertIn(owner.Case(*full, 8, owner.OUTPUT + offset, 0), rows)
        for size in (owner.U32, owner.U32 + 1):
            self.assertIn(owner.Case(0, 0, owner.U64, 7, owner.STACK, size), rows)
        self.assertTrue(any(row.addr + row.size > owner.U64 for row in rows))

    def test_observations(self):
        rows = [owner.Case(0, 0, 0x310000, 0, owner.OUTPUT, size) for size in (0, 1)]
        expected = ["true false 0 -", "true true 1 1"]
        owner.compare(rows, expected, expected)
        changes = [expected[:1], expected * 2, expected[::-1]]
        for row in ("false true 1 1", "true false 1 1", "true true - 1", "true true 1 -"):
            changes.append([expected[0], row])
        for changed in changes:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                owner.compare(rows, expected, changed)
        with self.assertRaises(ValueError):
            owner.compare([], [], [])

    def test_selected_fragments(self):
        abi = "pub struct Perm(u8);\nimpl Perm {\n}\nimpl BitOr for Perm {\n}\n"
        constants = ("HEAP_START STACK_START STACK_SLOP INPUT_START INPUT_SIZE "
                     "OUTPUT_START OUTPUT_SIZE").split()
        methods = ("region_perm check_perm checked_region_bounds_for "
                   "checked_output_append_cursor").split()
        bounds = "        let (start, end) = self.checked_region_bounds_for(addr, len, Perm::WRITE)?;\n"
        cursor = "        let output_cursor = self.checked_output_append_cursor(addr, len)?;\n"
        source = "".join(f"    pub const {key}: u64 = 0;\n" for key in constants)
        source += "".join(f"    fn {name}() {{\n    }}\n" for name in methods)
        source += "    fn store_bytes() {\n" + bounds + cursor + "        unrelated();\n    }\n"
        with patch.object(Path, "read_text", side_effect=[source, abi]):
            fixture = owner.rust_source(ROOT)
        self.assertIn(bounds + cursor, fixture)
        self.assertNotIn("unrelated", fixture)
        for name in methods:
            self.assertEqual(fixture.count(f"fn {name}("), 1)
        for bad in (source + "    fn check_perm() {\n    }\n", source.replace("fn region_perm(", "fn other("),
                    source.replace(bounds + cursor, cursor + bounds)):
            with patch.object(Path, "read_text", side_effect=[bad, abi]), self.assertRaises(ValueError):
                owner.rust_source(ROOT)
