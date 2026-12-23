# SPDX-License-Identifier: Apache-2.0
"""Synthetic Ed25519 multihash strings, with both process calls intercepted."""
import base64
import json
from pathlib import Path
import random
import re
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_signing_result as proof
import iroha_canonical_request_auth as auth
from lean_test_support import build_lean_modules

PRIVATE_DER = bytes.fromhex("302e020100300506032b657004220420")
PUBLIC_DER = bytes.fromhex("302a300506032b6570032100")
MESSAGE = bytes(range(32))
CANDIDATE = bytes(range(64))
TEXT = base64.b64encode(CANDIDATE).decode()


def rows():
    rng = random.Random(913)
    data = "aB01CdEf" * 8
    yield ""
    for tag in ("802620", "ed0120", "ED0120", "eD0120", "Ed0120"):
        # Include every octet, payload case variants and leading zeroes.
        for i in range(0, 256, 32):
            body = bytes(range(i, i+32)).hex()
            yield tag + body
            yield tag + body.upper()
        for _ in range(6):
            body = rng.randbytes(32).hex()
            yield tag + "".join(rng.choice((c, c.upper())) for c in body)
        for body in ("", data, data[:-1], data + "0", data + data, " " + data,
                     data + "\n", data + "\r\n", data[:2] + " " + data[2:]):
            yield tag + body
        for bad in ("g", "G", " ", "\t", "\n", "\0", "K", "İ", "ſ", "ı", "ｅ", "３", "é", "🔐"):
            yield tag + data[:25] + bad + data[26:]
        for i in range(len(tag)):
            yield tag[:i] + "f" + tag[i+1:] + data
    for i in range(64):
        yield "802620" + data[:i] + "-" + data[i+1:]
        yield "ed0120" + data[:i] + "_" + data[i+1:]


def evaluate(texts):
    build_lean_modules("SoraSwap.SigningKeys")
    # Escape twice for JSON inside a Lean string, including embedded NULs.
    data = json.dumps(json.dumps(texts, ensure_ascii=False), ensure_ascii=False)
    program = f"""import Lean
import SoraSwap.SigningKeys
open Lean SoraSwap.SigningKeys SoraSwap.SigningKeys.Projection
def inputs : Except String (List String) := Json.parse {data} >>= fromJson?
def readKey (r : Role) (s : String) :=
  match parse r s with
  | none => Json.null
  | some k => Json.arr #[toJson (k.val.map UInt8.toNat), toJson [encode r false k, encode r true k]]
def readBoth (s : String) :=
  [readKey .secret s, readKey .verification s]
#eval IO.println (toJson ((inputs.toOption.getD []).map readBoth)).compress
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=program, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1400] + result.stderr)
    return json.loads(result.stdout)


class SigningKeys(unittest.TestCase):
    def observe(self, text, secret):
        completed = SimpleNamespace(returncode=0, stdout=CANDIDATE, stderr=b"")
        with patch.object(auth, "_run_openssl_pkeyutl", return_value=completed) as tool:
            try:
                if secret:
                    signature = auth.sign_ed25519_message(text, "ed0120" + "ab" * 32, MESSAGE,
                                                          context="detached transaction signing")
                    self.assertEqual(signature, TEXT)
                else:
                    self.assertTrue(auth.verify_ed25519_signature_b64(text, MESSAGE, TEXT))
            except ValueError:
                tool.assert_not_called()
                return None
            self.assertEqual(tool.call_count, 2 if secret else 1)
            command, inputs = tool.call_args_list[0].args
            self.assertEqual(command[0], "-sign" if secret else "-verify")
            self.assertEqual(inputs[1:], [MESSAGE] if secret else [MESSAGE, CANDIDATE])
            envelope = PRIVATE_DER if secret else PUBLIC_DER
            self.assertTrue(inputs[0].startswith(envelope))
            raw = inputs[0][len(envelope):]
            self.assertEqual(len(raw), 32)
            self.assertEqual(raw, bytes.fromhex(text[6:]))
            tag = "802620" if secret else "ed0120"
            return [list(raw), [tag + raw.hex(), tag.upper() + raw.hex().upper()]]

    def test_decoded_keys_match_private_and_public_process_inputs(self):
        texts = list(rows())
        for text, decoded in zip(texts, evaluate(texts), strict=True):
            with self.subTest(text=text):
                observed = [self.observe(text, True), self.observe(text, False)]
                self.assertEqual(decoded, observed)
                self.assertIn(None, decoded)
        self.assertIsNone(self.observe(None, False))

    def test_ignorecase_has_no_non_ascii_hex_alias(self):
        # Python IGNORECASE can admit non-ASCII aliases for some ranges.
        # The public prefix letters are both in the payload alphabet.
        non_ascii = "".join(map(chr, range(128, sys.maxunicode + 1)))
        self.assertIsNone(re.search("[0-9A-Fa-f]|e|d", non_ascii, re.IGNORECASE))

    def test_key_projection_drift(self):
        inputs = [p.read_text() for p in (proof.AUTH, proof.CONSOLE, proof.MODEL, proof.BOUNDARY,
                                          proof.KEYS, proof.ACCESS)]
        proof.check(*inputs)
        for i, old, new in [
            (0, "^802620(", "^802621("),
            (0, "^ed0120(", "^ED0121("),
            (0, ", re.IGNORECASE)", ")"),
            (0, "[0-9A-Fa-f]{64}", "[0-9A-Fa-f]{62}"),
            (0, "[0-9A-Fa-f]", "[0-9a-f]"),
            (0, ".fullmatch(private_key)", ".match(private_key)"),
            (0, ".fullmatch(public_key or", ".search(public_key or"),
            (0, "public_match.group(1).lower()", "public_match.group(0)"),
            (0, "private_match.group(1)", "private_match.group(1)[::-1]"),
            (4, "ED0120", "ed0120"),
            (4, "16 * hi + lo", "16 * lo + hi"),
            (4, "drop 6", "drop 5"),
            (4, "take 6", "take 7"),
            (4, "xs.length = 64", "xs.length ≥ 64"),
            (4, "xs.map Char.toLower", "xs"),
            (4, "bytes.length = 32", "bytes.length = 31"),
            (4, "parse .secret secret", "parse .verification secret"),
            (4, "parse .verification (pub", "parse .secret (pub"),
            (5, "c.toNat - 87", "c.toNat - 88"),
        ]:
            with self.subTest(old=old):
                altered = inputs.copy()
                self.assertIn(old, altered[i])
                altered[i] = altered[i].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check(*altered)


if __name__ == "__main__":
    unittest.main()
