# SPDX-License-Identifier: Apache-2.0
"""Offline source and byte controls for numeric argument frames."""
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_numeric_frame as proof


class NumericFrames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean = (proof.DEFAULT / "NumericVectors.lean").read_text(encoding="utf-8")
        cls.rows = [proof.vector(*case) for case in proof.CASES]
        cls.golden = {"format": "iroha.numeric.v1", "signed_bits": 512,
                      "maximum_scale": 28, "valid": cls.rows}

    def test_reference(self):
        self.assertEqual(proof.crc64(b"123456789"), 0x995DC9BBDF1939FA)
        self.assertEqual(len(self.rows), 18)
        proof.compare(self.golden, self.lean)
        expected = {"int_zero": "00000000", "int_128": "020000008000", "int_neg_129": "020000007fff",
                    "quantity_1_25": "010000007d02", "decimal_neg_1_25": "010000008302"}
        bodies = {r["id"]: r["body_hex"] for r in self.rows}
        for name, body in expected.items():
            self.assertEqual(bodies[name], body)

    def test_matching_fixture_and_declaration_changes(self):
        first, *rest = self.rows
        for key in ("canonical", "mantissa", "scale", "kind", "body_hex", "frame_hex", "envelope_hex"):
            with self.subTest(key=key):
                row = {**first, key: 1 if key == "scale" else first[key] + "1"}
                lean = self.lean.replace(proof.statement(first), proof.statement(row))
                with self.assertRaisesRegex(ValueError, "fixture"):
                    proof.compare({**self.golden, "valid": [row, *rest]}, lean)

    def test_assertions(self):
        for row in self.rows:
            with self.subTest(name=row["id"]):
                stmt = proof.statement(row)
                for changed in ("", stmt + "\n" + stmt, stmt.replace("+kernel", ""),
                                stmt.replace(row["envelope_hex"], "00")):
                    with self.assertRaises(ValueError):
                        proof.compare(self.golden, self.lean.replace(stmt, changed))


class NativeNumericFrames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("native controls require an Iroha workspace")
        cls.src = proof.sources(iroha)
        cls.golden = json.loads((iroha / proof.GOLDEN).read_text(encoding="utf-8"))

    def test_public_vectors(self):
        proof.compare(self.golden, (proof.DEFAULT / "NumericVectors.lean").read_text(encoding="utf-8"))

    def test_source_changes(self):
        proof.check(self.src)
        for key, old, new in (
            ("big", "signed_bits.div_ceil(8)", "signed_bits.div_ceil(7)"),
            ("big", "(!*byte).overflowing_add", "(*byte).overflowing_add"),
            ("big", "encoded_len.to_le_bytes()", "encoded_len.to_be_bytes()"),
            ("num", "MAX_MANTISSA_BITS: usize = 512", "MAX_MANTISSA_BITS: usize = 256"),
            ("abi", "iroha.numeric.IntValueV1", "iroha.numeric.IntValueV2"),
            ("abi", "0x07, 0xc0", "0x07, 0xc1"),
            ("abi", "value.scale()", "0"),
            ("abi", "frame_bare_with_header_flags::<T>(body, 0)", "alternate(body)"),
            ("schema", "schema_hash_for_name(&T::frame_name())", "schema_hash_for_name(name)"),
            ("core", "norito:v1:type-name", "norito:v1:type"),
            ("core", "self.checksum.to_le_bytes()", "self.checksum.to_be_bytes()"),
            ("fixed", "crc64(payload)", "crc64(&[])"),
            ("fixed", "header.set_layout_code(flags)", "header.set_layout_code(0)"),
            ("core", "self.flags = code;", "self.flags = 0;"),
            ("core", "self.minor = VERSION_MINOR_DENSE;", "self.minor = VERSION_MINOR;"),
            ("core", "write_padding(writer, padding)", "write_padding(writer, 0)"),
            ("core", "writer.write_all(&ZEROS[..chunk])", "writer.write_all(&[])"),
            ("crc", "gpu::try_crc64(data)", "gpu::try_crc64(&[])"),
            ("crc", "0x42F0_E1EB_A9EA_3693", "0x42F0_E1EB_A9EA_3692"),
            ("crc", "POLY.reverse_bits()", "POLY"),
            ("crc", "INIT: u64 = !0", "INIT: u64 = 0"),
            ("crc", "state >> 8", "state >> 7"),
            ("crypto", "hash[Self::LENGTH - 1] |= 1", "hash[0] |= 1"),
            ("pointers", "Int = 0x0011", "Int = 0x0012"),
            ("tlv", "envelope.push(1)", "envelope.push(2)"),
            ("tlv", "length.to_be_bytes()", "length.to_le_bytes()"),
            ("tlv", "Hash::new(frame)", "Hash::new(&[])"),
            ("args", "encode_quantity(&quantity)", "encode_decimal(&quantity)"),
            ("args", "encode_leaf_atom(kind, value)", "encode_other(kind, value)"),
            ("args", "for field in &schema.fields", "for field in schema.fields.iter().rev()"),
            ("args", "schema.validate_atoms(&atoms)", "true"),
            ("entry", "KOTODAMA_ENTRYPOINT_ARGUMENT_SCHEMA_V1", "OTHER_DOMAIN"),
            ("transaction", "MAX_CONTRACT_ARGUMENT_RECORD_BYTES: usize = 1024 * 1024", "LIMIT"),
        ):
            with self.subTest(field=key, old=old):
                self.assertIn(old, self.src[key])
                with self.assertRaises(ValueError):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
