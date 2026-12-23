# SPDX-License-Identifier: Apache-2.0
"""Exercise the local pool binding and changes to words, ABI and source locations."""

import os
from pathlib import Path
from struct import pack_into, unpack_from
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fill_posting as posting  # noqa: E402

reader = posting.reader
BUILD = os.environ.get("SORASWAP_C10_ARTIFACTS")
POOL = Path(BUILD) / "dlmm/dlmm_pool.to" if BUILD else reader.ARTIFACT


# Standalone discovery may precede compilation. The proof runner calls the
# checker directly after rebuilding and fails if any native output is absent.
@unittest.skipUnless(BUILD or POOL.is_file(), "requires a freshly compiled local DLMM pool")
class FillPostingArtifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.artifact = POOL.read_bytes()
        cls.code = cls.artifact[-4 * reader.LENGTH:]
        cls.post = posting.MODEL.read_text()
        cls.tail = posting.PAYMENTS.read_text()
        cls.source = (ROOT / posting.SOURCE).read_bytes()
        cls.budget, cls.mapping = posting.sidecars(POOL, cls.artifact)

    def test_local_build(self):
        posting.check(POOL)
        # Include the 23 reader words. No gap or duplicate in
        # the loop, payment tail, move helper or its shared abort stub.
        spans = [*reader.BLOCKS.values(), *posting.BLOCKS.values(), *posting.PAYMENT_BLOCKS.values()]
        self.assertEqual(sorted(pc for start, size in spans for pc in range(start, start + size)),
                         [*range(96, 102), *range(4257, 4325), *range(6802, 6971)])

    def test_instruction_changes(self):
        for name, (start, length) in (posting.BLOCKS | posting.PAYMENT_BLOCKS).items():
            for pc in range(start, start + length):
                changed = bytearray(self.code)
                changed[pc * 4] ^= 1
                with self.subTest(pc=pc), self.assertRaisesRegex(ValueError, name):
                    posting.fragments(changed, self.post, self.tail)
        for old, new in (("0x34500012", "0x34500014"), (".schema false", ".schema true"),
                         ("8 => some 3", "8 => some 4"), ("def quoteCode", "-- def quoteCode")):
            self.assertIn(old, self.post)
            with self.subTest(old=old), self.assertRaises(ValueError):
                posting.fragments(self.code, self.post.replace(old, new), self.tail)
        for old, new in (("0x6000002c", "0x60000051"), ("0x20380000", "20380000"),
                         ("17 => some 4", "17 => some 1"), (".lit 58", ".lit 60"),
                         ("then 16 else 59", "then 59 else 16"), (".raw 44", ".raw 42")):
            self.assertIn(old, self.tail)
            with self.subTest(old=old), self.assertRaises(ValueError):
                posting.fragments(self.code, self.post, self.tail.replace(old, new))
        with self.assertRaisesRegex(ValueError, "instruction stream"):
            # A byte outside all three spans still fails the parent reader gate.
            other = self.artifact[:-1] + bytes([self.artifact[-1] ^ 1])
            reader.check(other, reader.MODEL.read_text())

    def test_literal_operands(self):
        # Even synchronized code and model edits cannot introduce an
        # unreviewed slot or reserved bits in a C10 literal instruction.
        for new, error in ((0x3450000f, "unreviewed"), (0x34510012, "reserved")):
            changed = bytearray(self.code)
            pack_into("<I", changed, 4 * 6830, new)
            model = self.post.replace("0x34500012", f"0x{new:08x}")
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, error):
                posting.fragments(changed, model, self.tail)

    def test_literal_changes(self):
        base = posting.DIRECTORY
        table = unpack_from("<81Q", self.artifact, base + 16)
        positions = [base + (entry & ((1 << 56) - 1)) for entry in table]
        for i in (1, 8, 17):
            changed = bytearray(self.artifact)
            changed[positions[i]] ^= 1
            with self.subTest(slot=i), self.assertRaisesRegex(ValueError, f"scalar literal {i}"):
                posting.literals(changed)
        for i in (4, 6, 9, 15, 16, 18, 19, 20, 34, 37, 58, 59, 60):
            changed = bytearray(self.artifact)
            start, end = positions[i], positions[i + 1]
            changed[end - 33] ^= 1
            with self.subTest(slot=i), self.assertRaisesRegex(ValueError, "TLV"):
                posting.literals(changed)
            # Valid outer TLV checksum with different payload or nominal type.
            changed[end - 32:end] = posting.iroha_hash(changed[start + 7:end - 32])
            with self.subTest(payload=i), self.assertRaisesRegex(ValueError, f"literal {i}"):
                posting.literals(changed)
            changed = bytearray(self.artifact)
            changed[start + 1] ^= 1
            with self.subTest(tag=i), self.assertRaisesRegex(ValueError, f"literal {i}"):
                posting.literals(changed)

    def test_directory_boundary_and_kind(self):
        base = posting.DIRECTORY
        for offset in (48, 52, base, base + 4, base + 8, base + 12, base + 16,
                       base + 16 + 8 * 19 + 7, len(self.artifact) - 4 * reader.LENGTH - 1):
            changed = bytearray(self.artifact)
            changed[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                posting.literals(changed)
        changed = bytearray(self.artifact)
        first = base + 16 + 8 * 18
        changed[first + 8:first + 16] = changed[first:first + 8]
        with self.assertRaisesRegex(ValueError, "descriptor"):
            posting.literals(changed)

    def test_callable_roots_and_jumps(self):
        for offset in (13201, 14295, 15224):
            for field in (2, 11, 29, self.artifact[offset]):
                changed = bytearray(self.artifact)
                changed[offset + field] ^= 1
                with self.subTest(offset=offset, field=field), self.assertRaisesRegex(ValueError, "CNTR"):
                    posting.callable_roots(changed)
        for pc in (4288, 6866, 6919, 6936):
            offset = 4 * (pc - reader.LENGTH)
            word, = unpack_from("<I", self.artifact, offset)
            for bit in (0, 18, 19, 23, 24):
                changed = bytearray(self.artifact)
                pack_into("<I", changed, offset, word ^ (1 << bit))
                with self.subTest(pc=pc, bit=bit), self.assertRaisesRegex(ValueError, "jump"):
                    posting.callable_roots(changed)

    def test_compiler_locations(self):
        for name in ("swap_direction", "move_asset_if_needed", "credit_bin_fee"):
            bad = [dict(row, pc_start=row["pc_start"] + 4) if row["function_name"] == name else row
                   for row in self.budget]
            with self.subTest(function=name), self.assertRaisesRegex(ValueError, name):
                posting.locations(bad, self.mapping, self.source)
        for pc, _ in posting.STATEMENTS:
            bad = [dict(row, byte_start=0) if row["pc_start"] == 4 * pc else row for row in self.mapping]
            with self.subTest(pc=pc), self.assertRaisesRegex(ValueError, f"word {pc}"):
                posting.locations(self.budget, bad, self.source)
        with self.assertRaisesRegex(ValueError, "statement"):
            posting.locations(self.budget, self.mapping, self.source.replace(b"fill.3", b"fill.1"))

    def test_native_generation(self):
        with self.assertRaisesRegex(ValueError, "build record"):
            posting.sidecars(POOL, self.artifact[:-1])
        # Alter just the in-memory read. The actual output stays untouched.
        original = Path.read_bytes
        for name in ("source-map.json", "budget.json"):
            def read(path):
                return original(path) + (b" " if path.name == name else b"")

            with self.subTest(file=name), patch.object(Path, "read_bytes", read), \
                    self.assertRaisesRegex(ValueError, "stale compiler"):
                posting.sidecars(POOL, self.artifact)


if __name__ == "__main__":
    unittest.main()
