# SPDX-License-Identifier: Apache-2.0
"""Standard padded Base64 and the signer's composite acceptance rule, offline."""
import base64
import json
from pathlib import Path
import random
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import iroha_canonical_request_auth as auth
from lean_test_support import build_lean_modules

PUBLIC = "ed0120" + "06" * 32
SECRET = "802620" + "05" * 32
MESSAGE = b"offline"
ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"


def encode(raw):
    return base64.b64encode(raw).decode("ascii")


def vectors():
    yield from (b"", b"f", b"fo", b"foo", b"foob", b"fooba", b"foobar")
    for i in range(256):
        yield bytes([i])
    yield bytes(range(256))
    yield bytes([255]) * 64
    yield bytes(64)
    rng = random.Random(251)
    for n in (*range(2, 10), 31, 32, 33, *range(60, 69), 127, 128, 129):
        yield rng.randbytes(n)


def spellings():
    s = encode(bytes(64))
    # The final sextet has two significant bits. Four choices are canonical.
    for ch in ALPHABET:
        yield s[:-3] + ch + "=="
    for n in (0, 1, 2, 3, 61, 62, 63, 64, 65, 66, 67):
        yield encode(bytes(range(n)))
    for bad in ("", "=", "====", s[:-1], s[:-2], s + "=", s + "AAAA", s + "\n", " " + s,
                s[:3] + "=" + s[4:], s[:9] + "\r\n" + s[9:], "Ａ" + s[1:], "\0" + s[1:],
                "-_" + s[2:], "_" * 86 + "==", "🔏" + s[1:]):
        yield bad
    yield encode(b"\xfb\xff\xff" * 21 + b"\xff")


def evaluate(rows, texts):
    build_lean_modules("SoraSwap.SignatureEncoding")
    data = json.dumps(json.dumps([[list(row) for row in rows], texts], ensure_ascii=False),
                      ensure_ascii=False)
    program = f"""import Lean
import SoraSwap.SignatureEncoding
open Lean SoraSwap SoraSwap.SignatureEncoding SoraSwap.SigningResult.Projection
def inputs : Except String (List (List Nat) × List String) := Json.parse {data} >>= fromJson?
def raw (bs : Option SigningFiles.Bytes) := toJson (bs.map (List.map UInt8.toNat))
def success : RunTool := fun _ => .exited 0 [] []
def key : SigningBoundary.Seed := ⟨List.replicate 32 6, by simp⟩
def observe (s : String) :=
  let passed := match verify codec success (some key) [] s with
    | .ok true => true
    | _ => false
  Json.arr #[raw (candidate s), toJson passed]
def output (ns : List Nat) :=
  let bs := ns.map Nat.toUInt8
  let tool : RunTool := fun _ => .exited 0 bs []
  let release := SigningKeys.Projection.sign codec tool "test" "{SECRET}" (some "{PUBLIC}") [1]
  let text := match release with
    | .ok s => toJson s
    | .error _ => Json.null
  Json.arr #[toJson (encode bs), raw (decode (encode bs)), text]
#eval IO.println (Json.arr #[toJson ((inputs.toOption.getD ([], [])).1.map output),
  toJson ((inputs.toOption.getD ([], [])).2.map observe)]).compress
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=program, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1800] + result.stderr)
    return json.loads(result.stdout)


class SignatureEncoding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, cls.texts = list(vectors()), list(spellings())
        cls.outputs, cls.observed = evaluate(cls.rows, cls.texts)

    def test_round_trip_and_release(self):
        for bs, output in zip(self.rows, self.outputs, strict=True):
            with self.subTest(size=len(bs), head=bs[:4]):
                expected = encode(bs)
                self.assertEqual(output, [expected, list(bs), expected if len(bs) == 64 else None])
                if len(bs) == 64:
                    done = SimpleNamespace(returncode=0, stdout=bs, stderr=b"")
                    with patch.object(auth, "_run_openssl_pkeyutl", return_value=done) as tool:
                        text = auth.sign_ed25519_message(SECRET, PUBLIC, MESSAGE,
                                                         context="detached transaction signing")
                        self.assertEqual(text, output[2])
                        self.assertEqual(tool.call_args_list[1].args[1][1:], [MESSAGE, bs])

    def test_composite_acceptance(self):
        self.assertEqual([i for i, (_, ok) in enumerate(self.observed[:64]) if ok], [0, 16, 32, 48])
        for text, observation in zip(self.texts, self.observed, strict=True):
            with self.subTest(text=text):
                try:
                    bs = base64.b64decode(text, validate=True)
                except ValueError:
                    bs = None
                expected = bs is not None and len(bs) == 64 and encode(bs) == text
                self.assertEqual(observation, [list(bs) if expected else None, expected])
                done = SimpleNamespace(returncode=0, stdout=b"", stderr=b"")
                with patch.object(auth, "_run_openssl_pkeyutl", return_value=done) as tool:
                    self.assertEqual(auth.verify_ed25519_signature_b64(PUBLIC, MESSAGE, text), expected)
                    if expected:
                        self.assertEqual(tool.call_args.args[1][1:], [MESSAGE, bs])
                    else:
                        tool.assert_not_called()


if __name__ == "__main__":
    unittest.main()
