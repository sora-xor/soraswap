# SPDX-License-Identifier: Apache-2.0
"""Public schema and record comparisons, including compact-length transitions."""
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_argument_record as proof


class WriterRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = (proof.DEFAULT / "AssetSignatures.lean").read_text(encoding="utf-8")
        cls.roots = proof.signatures(cls.text)

    def test_inventory(self):
        proof.inventory(self.roots)
        with self.assertRaisesRegex(ValueError, "signature list"):
            proof.signatures(self.text.replace(".integer", ".quantity", 1))
        for root, params in ((proof.POLICY, self.roots[proof.POLICY][::-1]), (proof.RESERVE, ()),
                             (proof.RESERVE, (("amount", "decimal"),))):
            with self.subTest(root=root), self.assertRaisesRegex(ValueError, "inventory"):
                proof.inventory({**self.roots, root: params})

    def test_compact_count(self):
        for n, head in ((0, "00"), (127, "7f"), (128, "8001"), (16383, "ff7f")):
            data = bytes(n)
            self.assertEqual(proof.part(data), bytes.fromhex(head) + data)
        self.assertEqual(proof.sequence([b"a", b"bc"]), b"\2" + bytes(7) + b"\1a\2bc")

    def test_numeric_records(self):
        examples = []
        for case, root, inputs in proof.CASES:
            params = self.roots[root]
            data = proof.live(params, inputs)
            self.assertEqual(data, proof.live(params, dict(reversed(inputs.items()))))
            examples.append(data)
        self.assertEqual([tuple(map(len, row)) for row in examples],
                         [(78, 32, 181), (349, 32, 872), (78, 32, 247)])
        reserve, policy, wide = examples
        self.assertEqual(reserve[:2], wide[:2])
        self.assertNotEqual(reserve[2], wide[2])
        self.assertNotEqual(policy[1], reserve[1])
        self.assertEqual(wide[2][83:85], b"\xa2\x01")  # framed 162-byte pointer atom
        with self.assertRaises(ValueError):
            proof.schema(())
        with self.assertRaises(ValueError):
            proof.live(self.roots[proof.RESERVE], {})


class NativeRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("native comparisons require an Iroha workspace")
        cls.src = proof.sources(iroha)
        cls.golden = json.loads((iroha / proof.GOLDEN).read_text(encoding="utf-8"))

    def test_shared(self):
        fixture = proof.shared(self.golden)
        self.assertEqual(tuple(map(len, fixture)), (268, 32, 659))
        for section, key in (("entrypoint_argument_schema_v1", "norito_hex"),
                             ("entrypoint_argument_schema_v1", "schema_hash_hex"),
                             ("entrypoint_argument_record_v1", "norito_hex"),
                             ("contract", "parameters"), ("torii_boundary", "payload")):
            changed = deepcopy(self.golden)
            changed[section][key] = ""
            with self.subTest(section=section, key=key), self.assertRaisesRegex(ValueError, "fixture"):
                proof.shared(changed)

    def test_lean(self):
        roots = proof.signatures((proof.DEFAULT / "AssetSignatures.lean").read_text(encoding="utf-8"))
        fixture = proof.shared(self.golden)
        lean = (proof.DEFAULT / "RecordVectors.lean").read_text(encoding="utf-8")
        proof.compare(roots, fixture, lean)
        literals = ["[" + ",".join(map(str, data)) + "]" for data in fixture]
        for old in (*literals, '("amount","1")', '("term_slots","50")', str(2**511-1), "by decide +kernel"):
            self.assertIn(old, lean)
            with self.assertRaisesRegex(ValueError, "RecordVectors"):
                proof.compare(roots, fixture, lean.replace(old, "", 1))

    def test_sources(self):
        proof.check(self.src)
        for key, old, new in (
            ("call", "Some(payload)", "None"),
            ("entry", "schema_hash: [u8; 32]", "schema_hash: [u8; 31]"),
            ("entry", "Leaf(EntrypointValueKindV1)", "Leaf(Other)"),
            ("entry", "pub atoms: Vec<EntrypointValueAtomV1>", "pub atoms: Vec<u8>"),
            ("codec", "norito::encode_canonical(value)", "other(value)"),
            ("indices", "Some(0_u32)", "Some(1_u32)"),
            ("indices", "explicit.or(next_rust_discriminant)", "next_rust_discriminant.or(explicit)"),
            ("indices", "codec_index.unwrap_or(rust_discriminant)", "rust_discriminant"),
            ("indices", 'meta.path.is_ident("index")', 'meta.path.is_ident("other")'),
            ("derive", "write_enum_tag(writer, #disc as u32)", "write_enum_tag(writer, 0)"),
            ("derive", "writer.write_all(#value)", "writer.write_all(&[])"),
            ("derive", "serialize_framed_field(quote!(&self.#member)", "serialize_framed_field(quote!(0)"),
            ("derive", "serialize_framed_field(binding, ty)", "serialize_framed_field(other, ty)"),
            ("derive", "write_enum_tag(writer, #tag)", "write_enum_tag(writer, 0)"),
            ("derive", 'path.path.is_ident("u8")', 'path.path.is_ident("u16")'),
            ("lib", "encode_canonical_with_prefix(value, &[])", "other(value)"),
            ("core", "COMPACT_LEN: u8 = 0x02", "COMPACT_LEN: u8 = 0x03"),
            ("core", "value & 0x7f", "value & 0xff"),
            ("core", "write_seq_len(writer, len)", "write_len(writer, len)"),
            ("core", "return bytes.serialize(writer)", "return Ok(())"),
            ("core", "impl_le_scalar!(u32)", "impl_le_scalar!(u64)"),
            ("core", "impl_checked_scalar!(bool as u8, |value| u8::from(value)",
             "impl_checked_scalar!(bool as u8, |value| u8::from(!value)"),
            ("core", "<$wire as SerializePayload>::serialize(&$to_wire, writer)", "Ok(())"),
            ("core", "writer.write_array(&self.to_le_bytes())", "writer.write_array(&self.to_be_bytes())"),
            ("core", "impl_text_payload!(String)", "impl_text_payload!(Other)"),
            ("core", "write_entry_count(writer, bytes.len())", "write_entry_count(writer, 0)"),
            ("core", "runs.try_for_each(|run| write_framed_byte_run(writer, run, flags))?",
             "runs.try_for_each(|run| write_framed_byte_run(writer, run, 0))?"),
            ("core", "flush_byte_run(writer, run, flags)?", "flush_byte_run(writer, &[], flags)?"),
            ("core", "write_element_sequence::<T, _>(writer, self.iter())", "other(writer)"),
            ("core", "matches!(self, Self::Vector) || is_dense_layout_code(flags)", "false"),
            ("core", "writer.write_all(&buf[..used])", "writer.write_all(&[])"),
            ("encoder", "else if length < 128", "else if length < 127"),
            ("encoder", "body_at + extra", "body_at"),
            ("encoder", "buffer.extend_from_slice(bytes)", "buffer.clear()"),
            ("encoder", "super::encode_varint(length", "super::encode_varint(0"),
        ):
            with self.subTest(key=key, change=old):
                self.assertIn(old, self.src[key])
                with self.assertRaises(ValueError):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
