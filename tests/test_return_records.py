# SPDX-License-Identifier: Apache-2.0
"""Check the return comparison without building native dependencies."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_return_records as proof
from check_argument_record import marked, part, pointer, schema as argument_schema, sequence


def packed(size):
    return size + max(1, (size.bit_length() + 6) // 7)


class ReturnRecordSamples(unittest.TestCase):
    def test_compact_boundaries(self):
        rows = proof.native_cases().splitlines()
        self.assertEqual(len(rows), 4)
        for n, row in zip((1, 1, 6, 8), rows):
            lengths = list(map(int, row.split()))
            self.assertEqual(len(set(lengths)), 30)
            inner = [8 + length for length in lengths]
            atoms = [4 + packed(k) for k in inner]
            tail = (n - 1) * packed(4 + packed(8 + 89))
            vectors = [8 + packed(k) + tail for k in atoms]
            for cut in (128, 16384):
                for field in (inner, atoms, vectors):
                    if min(field) < cut:
                        self.assertTrue({cut - 1, cut, cut + 1} <= set(field))
            caps = {proof.LIMIT - 1, proof.LIMIT, proof.LIMIT + 1}
            self.assertTrue(caps <= {40 + packed(32) + packed(v) for v in vectors})
            self.assertTrue(caps <= {40 + 32 + n + k + 89 * (n - 1) for k in lengths})

    def test_reject_external_cache(self):
        with patch.object(proof.subprocess, "run") as run:
            for path in (ROOT / "tmp", ROOT / "tmp/../outside"):
                with self.assertRaisesRegex(ValueError, "target directory"):
                    proof.native(ROOT, path)
            run.assert_not_called()


class ReturnRecordComparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        imports = ["SoraSwap.CodeC10ReturnDispatch", "SoraSwap.ArgumentHash"]
        lib = ROOT / "formal/.lake/build/lib/lean"
        if not all((lib / (name.replace(".", "/") + ".olean")).is_file() for name in imports):
            build_lean_modules(*imports)
        cls.output = proof.lean()
        cls.rows = cls.output.splitlines()

    def test_ordered_atoms(self):
        self.assertEqual(proof.compare(self.output, self.output), (120, 60))
        schemas = {}
        for line in self.rows[1:]:
            fields = line.split()
            label = fields[1]
            if fields[0] == b"schema":
                schema = bytes.fromhex(fields[5].decode())
                digest = marked(b"KOTODAMA_ENTRYPOINT_RETURN_SCHEMA_V1\0" + schema)
                self.assertEqual(digest.hex().encode(), fields[4])
                schemas[label] = int(fields[2]), digest
            elif fields[0] == b"record" and fields[-1] != b"-":
                n, digest = schemas[label]
                atoms = [pointer(b"\x07" * int(fields[2]))] + [pointer(b"\x08" * 89)] * (n - 1)
                frame = bytes.fromhex(fields[-1].decode())
                self.assertEqual(frame[40:], part(digest) + part(sequence(atoms)))
        self.assertEqual(len({digest for _, digest in schemas.values()}), 4)

    def test_argument_schemas_and_quotes(self):
        trade = (("amount_in", 2), ("min_out", 2))
        query = (trade[0], ("input_is_base", 0), trade[1])
        expected = []
        for label, fields in (("trade", trade), ("quoteInput", query),
                              ("poolQuote", query + (("require_full_fill", 3),))):
            encoded, digest = argument_schema(fields)
            pointers = sum(kind != 3 for _, kind in fields)
            expected.append(f"arguments {label} {len(fields)} {pointers} {len(encoded)} "
                            f"{digest.hex()} {encoded.hex()}")
            for m in (0, 7, 128, 2**335, 2**343, 2**510):
                amount = 84 + (m.bit_length() // 8 + 1 if m else 0)
                total = amount + 85 + (84 if label != "trade" else 0)
                gas = 32 + len(encoded) + 123 * len(fields) + total
                expected.append(f"quote {label} {amount} {total} {gas}")
        self.assertEqual([line.decode() for line in self.rows if line.startswith((b"arguments ", b"quote "))],
                         expected)

    def test_incorrect_inline_flag_charge(self):
        for pointer_delta, gas_delta in ((0, -123), (84, 84)):
            rows = self.rows.copy()
            prefix, total, gas = rows[-1].rsplit(b" ", 2)
            self.assertEqual(prefix, b"quote poolQuote 148")
            rows[-1] = prefix + f" {int(total) + pointer_delta} {int(gas) + gas_delta}".encode()
            output = b"\n".join(rows)
            with self.assertRaisesRegex(ValueError, "argument charge"):
                proof.compare(output, output)

    def test_single_field_disagreements(self):
        for index in (1, 2, 30, 63, 124, 125, 126, -1):
            for column in range(len(self.rows[index].split())):
                with self.subTest(index=index, column=column):
                    rows = self.rows.copy()
                    fields = rows[index].split()
                    fields[column] += b"0"
                    rows[index] = b" ".join(fields)
                    with self.assertRaisesRegex(ValueError, "disagree"):
                        proof.compare(self.output, b"\n".join(rows))

    def test_shared_omissions(self):
        variants = [self.rows[:-1], self.rows + [self.rows[-1]],
                    self.rows[:2] + [self.rows[3]] + self.rows[3:]]
        for index, value in ((0, b"limit 1"), (2, self.rows[2].rsplit(b" ", 1)[0] + b" -"),
                             (124, self.rows[124].replace(b" false ", b" true "))):
            rows = self.rows.copy()
            rows[index] = value
            variants.append(rows)
        for rows in variants:
            output = b"\n".join(rows)
            with self.assertRaises(ValueError):
                proof.compare(output, output)


if __name__ == "__main__":
    unittest.main()
