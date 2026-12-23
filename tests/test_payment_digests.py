# SPDX-License-Identifier: Apache-2.0
"""Check public hash constants, boundary vectors and both marker outcomes."""
from hashlib import blake2b
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_payment_digests as proof


class PaymentDigests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src = proof.sources(ROOT / "formal" / "SoraSwap")

    def changed(self, module, name, new):
        source = self.src[module]
        old = proof.declaration(source, name)[1]
        self.assertNotEqual(old, new)
        return {**self.src, module: source.replace(old, new, 1)}

    def test_public_tables_and_examples(self):
        proof.check(self.src)

    def test_integer_roots(self):
        self.assertEqual(proof.root_bits(2, 2, 32), 0x6A09E667)
        self.assertEqual(proof.root_bits(2, 2, 64), 0x6A09E667F3BCC908)
        self.assertEqual(proof.root_bits(2, 3, 32), 0x428A2F98)

    def test_modified_initial_and_round_words(self):
        for module, name, error in (("BodyHash", "initial", "BodyHash initial"),
                                    ("SeedHash", "initial", "SeedHash initial"),
                                    ("BodyHash", "constants", "SHA-256 round")):
            with self.subTest(module=module, name=name):
                words = proof.numbers(self.src[module], name)
                words[-1] ^= 1
                with self.assertRaisesRegex(ValueError, error):
                    proof.check_tables(self.changed(module, name, str(words)))

    def test_blake_schedule_permutation(self):
        rows = proof.numbers(self.src["BlakeMix"], "sigma")
        rows[-1][:2] = rows[-1][:2][::-1]
        with self.assertRaisesRegex(ValueError, "sigma"):
            proof.check_tables(self.changed("BlakeMix", "sigma", str(rows)))

    def test_blake_parameters(self):
        for module, name, before, after, error in (
            ("BlakeBlock", "iv", "x.b", "x.a", "IV binding"),
            ("BlakeBlock", "initial", "0x01010020", "0x01010040", "parameter block"),
            ("BlakeMix", "mix", "rotateRight 24", "rotateRight 23", "rotations"),
        ):
            with self.subTest(name=name):
                definition = proof.declaration(self.src[module], name)[1]
                with self.assertRaisesRegex(ValueError, error):
                    proof.check_tables(self.changed(module, name, definition.replace(before, after, 1)))

    def test_changed_digest_byte(self):
        for module, names in (
            ("BodyHash", ("emptyHash", "abcHash", "twoHash")),
            ("PayloadVectors", ("empty", "abc", "payment", "n127", "n128", "n129", "n256")),
        ):
            for name in names:
                with self.subTest(name=name):
                    digest = proof.numbers(self.src[module], name)
                    digest[-1] ^= 1
                    with self.assertRaisesRegex(ValueError, name):
                        proof.check_vectors(self.changed(module, name, str(digest)))

    def test_truncation_is_not_digest_size(self):
        truncated = list(blake2b(bytes(range(128))).digest()[:32])
        with self.assertRaisesRegex(ValueError, "n128"):
            proof.check_vectors(self.changed("PayloadVectors", "n128", str(truncated)))

    def test_message_binding(self):
        alter = self.changed("PayloadVectors", "payload", '"different".toUTF8.data.toList')
        with self.assertRaisesRegex(ValueError, "payment"):
            proof.check_vectors(alter)

    def test_marker_binding_and_flipped_bit(self):
        with self.assertRaisesRegex(ValueError, "marker binding"):
            proof.check_vectors(self.changed("PayloadHash", "signing", "digest msg"))
        source = self.src["PayloadVectors"]
        for byte in ("0xa8", "0xab"):
            with self.subTest(byte=byte), self.assertRaisesRegex(ValueError, "marked"):
                proof.check_vectors({**self.src, "PayloadVectors": source.replace("[0xa9]", f"[{byte}]")})

    def test_declarations(self):
        data = "def result : List UInt8 :=\n   [1,  2,\n    0x03]\n"
        self.assertEqual(proof.numbers(data, "result"), [1, 2, 3])
        for bad in ("", data + data, data.replace("0x03", "1 + 2")):
            with self.subTest(source=bad), self.assertRaises(ValueError):
                proof.numbers(bad, "result")


if __name__ == "__main__":
    unittest.main()
