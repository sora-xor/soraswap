# SPDX-License-Identifier: Apache-2.0
"""Replay account ID framing with public bytes, a fixed oracle and the concrete digest."""

from hashlib import blake2b
import json
from pathlib import Path
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from iroha_canonical_request_auth import canonical_ed25519_account_header

# Iroha account/commitment.rs single_key_vector_v1 uses the RFC 8032 test 1 public key.
PUBLIC = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
ID = bytes.fromhex("0401e8e885793cf8f8c9b48b2c06414ccadc8ca9490abe2fad797c796e0104e17753"
                   "6156d6a62d923013882c2307bc486e10")
PERSON = b"iroha:acct:id:v1"


def lean(program: str):
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
        input="""import SoraSwap.SignerCommitment
open SoraSwap.SigningFiles SoraSwap.SignerCommitment.Projection
""" + program, text=True, capture_output=True,
    )
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


class SignerCommitmentVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.SignerCommitment")

    def test_single_key_account_and_rejections(self):
        preimage = bytes.fromhex("04000120") + PUBLIC
        digest = blake2b(preimage, digest_size=48, person=PERSON).digest()
        self.assertEqual(ID, bytes([4, 1]) + digest)
        # The oracle provides the digest only for exactly the agreed personalization and bytes.
        got = lean(f"""
def oracle : Hash := fun person input =>
  if person = {list(PERSON)} ∧ input = {list(preimage)} then {list(digest)} else List.replicate 48 0
def publicKey : Key := ⟨1, {list(PUBLIC)}⟩
def parsed : Option Bytes := some {list(ID)}
def run : List (List UInt8) :=
  [(account oracle publicKey).getD [], [
    (binds oracle parsed (some publicKey)).toUInt8,
    (binds oracle parsed none).toUInt8,
    (binds oracle none (some publicKey)).toUInt8,
    (binds oracle parsed (some ⟨4, publicKey.payload⟩)).toUInt8,
    (binds oracle parsed (some ⟨1, publicKey.payload.reverse⟩)).toUInt8,
    (binds oracle (some (8 :: {list(ID[1:])})) (some publicKey)).toUInt8]]
#eval run
""")
        self.assertEqual(got, [list(ID), [1, 0, 0, 0, 0, 0]])

    def test_canonical_header(self):
        got = lean(f"""
open SoraSwap.AccountHeader
#eval ({list(PUBLIC)} :: (List.range 256).map (fun n => List.replicate 32 n.toUInt8)).map encode
""")
        self.assertEqual(got[0], "0x" + ID.hex())
        keys = [PUBLIC] + [bytes([i]) * 32 for i in range(256)]
        for header, raw in zip(got, keys, strict=True):
            with self.subTest(public=raw):
                key = "ed0120" + raw.hex()
                self.assertEqual(header, canonical_ed25519_account_header(key))
                self.assertEqual(header, canonical_ed25519_account_header(key.upper()))
                self.assertEqual(len(header), 102)

    def test_digest_blocks(self):
        sizes = [0, 1, 36, 127, 128, 129, 255, 256, 257, 65541]
        got = lean(f"""
open SoraSwap.AccountHeader
#eval {sizes}.map fun n => blake personal ((List.range n).map Nat.toUInt8)
""")
        for size, digest in zip(sizes, got, strict=True):
            with self.subTest(size=size):
                data = bytes(i % 256 for i in range(size))
                self.assertEqual(bytes(digest), blake2b(data, digest_size=48, person=PERSON).digest())

    def test_short_extended_and_rejected_lengths(self):
        sizes = [0, 1, 32, 255, 256, 257, 65535, 65536]
        got = lean(f"""
def sample (n : Nat) : List Nat :=
  let payload := List.replicate n (171 : UInt8)
  match frame ⟨1, payload⟩ with
  | none => []
  | some input =>
    let width := input.length - n
    (input.drop width == payload).toNat :: (input.take width).map UInt8.toNat
#eval {sizes}.map sample
""")
        for n, actual in zip(sizes, got, strict=True):
            with self.subTest(length=n):
                if n > 65535:
                    self.assertEqual(actual, [])
                else:
                    width = 1 if n < 256 else 2
                    self.assertEqual(actual, [1, 4, 0 if n < 256 else 2, 1, *n.to_bytes(width, "big")])
