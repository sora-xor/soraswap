# SPDX-License-Identifier: Apache-2.0
"""Public identifier frames and mixed argument records compared with native sources."""
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_identifier_frames as proof


class IdentifierRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.roots = proof.records.signatures((proof.DEFAULT / "AssetSignatures.lean").read_text(encoding="utf-8"))
        cls.leaves = (proof.DEFAULT / "IdentifierVectors.lean").read_text(encoding="utf-8")
        cls.mixed = (proof.DEFAULT / "MixedVectors.lean").read_text(encoding="utf-8")

    def test_frames(self):
        rows = [proof.encode(kind, raw) for _, kind, _, (_, raw) in proof.EXAMPLES]
        self.assertEqual([tuple(map(len, parts)) for parts in rows], [
            (6, 46, 85), (257, 297, 336), (21, 61, 100),
            (32, 72, 111), (58, 98, 137), (58, 98, 137)])
        self.assertEqual(rows[0][0], b"\x05Caf\xc3\xa9")
        self.assertEqual(rows[1][0], b"\xff\x01" + b"x" * 255)
        self.assertEqual(rows[2][0], b"\x09\x08soraswap\x0a\x09universal")
        self.assertEqual(rows[3][0][::2], b"\x01" * 16)
        self.assertEqual(rows[3][0][1::2], proof.BASE)
        self.assertEqual(rows[4][0][:8], (50).to_bytes(8, "little"))
        self.assertEqual(rows[4], rows[5])
        self.assertNotEqual(proof.account(369)[0], proof.account(753)[0])
        for (raw, frame, envelope), tag in zip(rows, [3, 3, 8, 2, 1, 1], strict=True):
            self.assertEqual(frame[39], 0 if tag == 1 else 2)
            self.assertEqual(frame[40:], raw)
            self.assertEqual(envelope[:3], bytes([0, tag, 1]))
            self.assertEqual(envelope[7:-32], frame)
            self.assertEqual(envelope[-1] & 1, 1)

    def test_asset_version_and_variant(self):
        self.assertEqual(proof.asset(proof.BASE)[0], "4Zust3cNxfvUrJRuFjSMmNXho9rF")
        for uuid in (proof.BASE[:-1], proof.BASE + b"\0", proof.BASE[:6] + b"\x36" + proof.BASE[7:],
                     proof.BASE[:8] + b"\x08" + proof.BASE[9:]):
            with self.subTest(uuid=uuid), self.assertRaisesRegex(ValueError, "UUIDv4"):
                proof.asset(uuid)

    def test_inventory(self):
        proof.inventory(self.roots)
        self.assertEqual([len(proof.row(self.roots[root])[1]) for _, root in proof.MIXED], [236, 406, 756, 1490])
        sale = proof.MIXED[-1][1]
        params = self.roots[sale]
        for changed in ((), params[::-1], tuple(("other" if k == "sale" else k, t) for k, t in params),
                        tuple((k, "name" if t == "domain" else t) for k, t in params)):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "inventory"):
                proof.inventory({**self.roots, sale: changed})
        with self.assertRaisesRegex(ValueError, "expected an identifier"):
            proof.row((("price", "decimal"),))

    def test_lean(self):
        proof.compare(self.roots, self.leaves, self.mixed)
        for old in ("Café", ".domain 369", ".asset 369", ".account 753", "[5,67", "[78,82",
                    "[0,3,1", "by decide +kernel"):
            self.assertIn(old, self.leaves)
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "IdentifierVectors"):
                proof.compare(self.roots, self.leaves.replace(old, "", 1), self.mixed)
        for old in ('"input_asset"', '"recipient"', '"soraswap.universal"', '"sample"', '"1.25"', "[78,82",
                    "by decide +kernel"):
            self.assertIn(old, self.mixed)
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "MixedVectors"):
                proof.compare(self.roots, self.leaves, self.mixed.replace(old, "", 1))


class NativeIdentifiers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("native comparisons require an Iroha workspace")
        cls.src = proof.sources(iroha)
        cls.golden = json.loads((iroha / proof.GOLDEN).read_text(encoding="utf-8"))

    def test_account_fixture(self):
        proof.verify_accounts(self.golden)
        for section, key in (("i105", "test"), ("i105", "sora"), ("controller", "public_key_hex"),
                             (None, "id_hex"), (None, "name")):
            changed = deepcopy(self.golden)
            case = next(x for x in changed["positive"] if x["name"] == "single-ed25519")
            (case[section] if section else case)[key] = ""
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "fixture"):
                proof.verify_accounts(changed)

    def test_sources(self):
        proof.check(self.src)
        for key, old, new in (
            ("args", "codec::encode_canonical_norito", "codec::encode_norito"),
            ("lock", 'name = "icu_normalizer"\nversion = "2.4.0"', 'name = "icu_normalizer"\nversion = "2.3.0"'),
            ("lock", 'name = "idna"\nversion = "1.1.0"', 'name = "idna"\nversion = "1.2.0"'),
            ("identity", "arguments.is_empty().then_some(&name)", "None"),
            ("schema", "entry.key == key", "true"),
            ("core", "compact_len_used: false", "compact_len_used: true"),
            ("core", "state.compact_len_used = true", "state.compact_len_used = false"),
            ("core", "flags: sanitize_layout_code(flags)", "flags: 0"),
            ("name", "MAX_NAME_BYTES: usize = 255", "MAX_NAME_BYTES: usize = 256"),
            ("name", "Self::validate_canonical(candidate)?", "Self::validate_str(candidate)?"),
            ("name", "['@', '#', '$']", "['@', '#', '%']"),
            ("name", "serialize(&self.as_ref(), writer)", 'serialize(&"", writer)'),
            ("name", "Hyphens::Check", "Hyphens::Allow"),
            ("domain", "dot_count != 1", "dot_count > 1"),
            ("domain", "self.name, self.dataspace", "self.dataspace, self.name"),
            ("domain", "pub(super) dataspace: Name", "pub(super) dataspace: String"),
            ("base58", "123456789ABCDEFGH", "123456789BACDEFGH"),
            ("asset", "ASSET_DEFINITION_ADDRESS_VERSION: u8 = 1", "ASSET_DEFINITION_ADDRESS_VERSION: u8 = 2"),
            ("asset", "blake3::hash(payload)", "blake3::hash(&[])"),
            ("asset", "bytes[6] >> 4", "bytes[6] >> 3"),
            ("asset", "serialize(&self.aid_bytes, writer)", "serialize(&[0;16], writer)"),
            ("account", "address::chain_discriminant()", "369"),
            ("account", "serialize(&self.id.as_ref(), writer)", "serialize(&[], writer)"),
            ("commitment", "impl AsRef<[u8]> for AccountIdBytes", "impl AsRef<[u16]> for AccountIdBytes"),
            ("core", "FIXED_BYTE_STRIDE: usize = byte_sequence::LENGTH_ONE.len() + 1",
             "FIXED_BYTE_STRIDE: usize = byte_sequence::LENGTH_ONE.len()"),
            ("core", "write_framed_byte_run(writer, run, flags)?", "write_framed_byte_run(writer, run, 0)?"),
            ("core", "frame_byte_run::<2>(writer, run)?", "frame_byte_run::<3>(writer, run)?"),
            ("core", "write_byte_block::<STRIDE, 40>(writer, run)", "write_byte_block::<2, 40>(writer, run)"),
            ("core", "element[0] = byte_sequence::LENGTH_ONE[0]", "element[0] = 0"),
            ("core", "element[STRIDE - 1] = byte", "element[STRIDE - 1] = 0"),
            ("core", "impl_text_payload!(&str);", ""),
            ("core", "write_byte_slice(writer, bytes, SequenceShape::Array)",
             "write_byte_slice(writer, bytes, SequenceShape::Vector)"),
            ("core", "write_byte_slice(writer, self, SequenceShape::Vector)",
             "write_byte_slice(writer, self, SequenceShape::Array)"),
            ("core", "!matches!(self, Self::Array)", "true"),
            ("core", "matches!(self, Self::Vector) || is_dense_layout_code(flags)", "true"),
            ("core", "write_entry_count(writer, bytes.len())?", "write_entry_count(writer, 0)?"),
            ("core", "count.checked_mul(stride)?", "count"),
            ("byte_sequence", "LENGTH_ONE: [u8; 8] = 1_u64", "LENGTH_ONE: [u8; 8] = 0_u64"),
            ("byte_sequence", "LENGTH_ONE.len() + 1", "LENGTH_ONE.len()"),
            ("core", "write_len_with_flags(writer, len, effective_layout_flags())", "write_len(writer, len)"),
        ):
            with self.subTest(key=key, change=old):
                self.assertIn(old, self.src[key])
                with self.assertRaises(ValueError):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
