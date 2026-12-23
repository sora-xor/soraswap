# SPDX-License-Identifier: Apache-2.0
"""Synthetic network literals and intercepted local signing. No Torii or key files."""
import base64
import binascii
import hashlib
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
import check_request_signing as proof
import iroha_canonical_request_auth as auth
from lean_test_support import build_lean_modules


def literal(body):
    text = "hash:" + body
    return f"{text}#{binascii.crc_hqx(text.encode(), 0xffff):04X}"


def samples():
    secret = "802620" + bytes(range(32)).hex().upper()
    pub = "ed0120" + "12cf9a73" * 8
    body = b'{"data":"example"}'
    row = dict(net=literal("AB" * 32), secret=secret, pub=pub, body=list(body),
               digest=list(hashlib.sha256(body).digest()), timestamp=123,
               nonce="n-1", raw=list(range(64)), signCode=0, verifyCode=0)
    yield row
    yield dict(row, pub=pub.upper())
    # The first two networks share a checksum. The third needs leading zeroes.
    for i in (1674, 2657, 334):
        yield dict(row, net=literal(f"{i:064X}"))
    rng = random.Random(707)
    for i in range(12):
        data = rng.randbytes(i * 11)
        yield dict(row, pub=("eD0120" if i % 2 else "Ed0120") + rng.randbytes(32).hex(),
                   net=literal(rng.randbytes(32).hex().upper()),
                   timestamp=(0 if i == 0 else 2**64 - i), nonce="!N~" * (i+1),
                   body=list(data), digest=list(hashlib.sha256(data).digest()),
                   raw=list(rng.randbytes(64)))
    text = row["net"]
    for invalid in ("", text + "\n", " " + text, text[:-1], text + "0", text[5:],
                    text.replace("hash:", "Hash:"), text.replace("#", ":"),
                    text[:5] + "0" + text[6:], text[:-1] + ("0" if text[-1] != "0" else "1"),
                    literal("ab" * 32), literal("0" * 63), literal("0" * 65),
                    literal("０" * 64), literal(f"{334:064X}").replace("E9", "e9")):
        yield dict(row, net=invalid)
    yield dict(row, secret=pub)
    yield dict(row, pub=secret)
    yield dict(row, pub=pub[:-1])
    yield dict(row, signCode=1)
    yield dict(row, verifyCode=1)
    yield dict(row, raw=row["raw"][:-1])
    yield dict(row, raw=row["raw"] + [0])
    yield dict(row, raw=[0] * 64)
    yield dict(row, raw=[0] * 63 + [1])


PROGRAM = """import Lean
import SoraSwap.RequestSigning
open Lean SoraSwap.RequestSigning SoraSwap.RequestSigning.Projection SoraSwap.SigningFiles
structure SampleRow where
  net : String
  secret : String
  pub : String
  body : List Nat
  digest : List Nat
  timestamp : Nat
  nonce : String
  raw : List Nat
  signCode : Int
  verifyCode : Int
  deriving FromJson

def octets (s : String) := s.toUTF8.data.toList
def headers (h : Headers) := [h.account, h.publicKey, h.signature,
  String.ofList (h.timestamp.map fun b => Char.ofNat b.toNat),
  String.ofList (h.nonce.map fun b => Char.ofNat b.toNat)]
def examine (row : SampleRow) :=
  let target : Target := ⟨octets "POST", octets "/v1/contracts/call", [], row.body.map Nat.toUInt8,
    row.timestamp, octets row.nonce⟩
  let sha := fun (bs : Bytes) => if bs.map UInt8.toNat == row.body then row.digest.map Nat.toUInt8 else []
  let tool : SoraSwap.SigningResult.Projection.RunTool := fun args =>
    if args.length = 2 then .exited row.signCode (row.raw.map Nat.toUInt8) []
    else .exited row.verifyCode [] []
  let output := build sha tool row.net row.secret row.pub target
  Json.arr #[toJson ((network row.net).map (fun n => n.bytes.map UInt8.toNat)),
    toJson ((message sha row.net target).map (List.map UInt8.toNat)), toJson (output.map headers)]
def rows : Except String (List SampleRow) := Json.parse INPUT >>= fromJson?
#eval IO.println (toJson ((rows.toOption.getD []).map examine)).compress
"""


def evaluate(rows):
    build_lean_modules("SoraSwap.RequestSigning")
    data = json.dumps(json.dumps(rows, ensure_ascii=False), ensure_ascii=False)
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=PROGRAM.replace("INPUT", data),
                            capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1700] + result.stderr)
    return json.loads(result.stdout)


class RequestSigning(unittest.TestCase):
    def test_real_helper(self):
        rows = list(samples())
        output = evaluate(rows)
        self.assertEqual(output[0], output[1])  # Same key with mixed case.
        self.assertEqual(rows[2]["net"][-4:], rows[3]["net"][-4:])
        self.assertNotEqual(output[2][1], output[3][1])
        self.assertTrue(rows[4]["net"].endswith("#00E9"))
        for i, (row, (network, message, fields)) in enumerate(zip(rows, output, strict=True)):
            with self.subTest(sample=i):
                try:
                    raw_id = auth.canonical_network_id_bytes(row["net"])
                except ValueError:
                    raw_id = None
                self.assertEqual(network, list(raw_id) if raw_id is not None else None)
                if raw_id is None:
                    self.assertIsNone(message)
                else:
                    signed = b"iroha.app.request.network.v1\0" + raw_id + b"\n".join([
                        b"POST", b"/v1/contracts/call", b"", bytes(row["digest"]).hex().encode(),
                        str(row["timestamp"]).encode(), row["nonce"].encode()])
                    self.assertEqual(bytes(message), signed)
                valid = (raw_id is not None and row["secret"].startswith("802620")
                         and row["pub"][:6].lower() == "ed0120" and len(row["pub"]) == 70
                         and row["signCode"] == row["verifyCode"] == 0 and len(row["raw"]) == 64
                         and any(row["raw"]))
                self.assertEqual(fields is not None, valid)
                raw = bytes(row["raw"])
                replies = [SimpleNamespace(returncode=row["signCode"], stdout=raw, stderr=b""),
                           SimpleNamespace(returncode=row["verifyCode"], stdout=b"", stderr=b"")]
                with patch.object(auth, "_run_openssl_pkeyutl", side_effect=replies) as tool:
                    try:
                        headers = auth.build_account_request_headers(
                            network_id=row["net"], private_key=row["secret"], public_key=row["pub"],
                            method="post", request_url="https://offline.invalid/v1/contracts/call",
                            body=bytes(row["body"]), timestamp_ms=row["timestamp"], nonce=row["nonce"])
                    except ValueError:
                        headers = None
                    self.assertEqual(fields, list(headers.values()) if headers is not None else None)
                    if raw_id is None or row["secret"].startswith("ed"):
                        tool.assert_not_called()
                        continue
                    argv, inputs = tool.call_args_list[0].args
                    self.assertEqual(argv[0], "-sign")
                    self.assertEqual(inputs[0][-32:], bytes.fromhex(row["secret"][6:]))
                    self.assertEqual(inputs[1], bytes(message))
                    if fields is None:
                        continue
                    self.assertEqual(tuple(headers), auth.CANONICAL_ACCOUNT_AUTH_HEADERS)
                    argv, inputs = tool.call_args_list[1].args
                    self.assertEqual(argv[0], "-verify")
                    self.assertEqual(inputs[1:], [bytes(message), raw])
                    digest = hashlib.blake2b(bytes([4, 0, 1, 32]) + inputs[0][-32:],
                                             digest_size=48, person=b"iroha:acct:id:v1")
                    self.assertEqual(fields[0], "0x0401" + digest.hexdigest())
                    self.assertEqual(len(fields[0]), 102)
                    self.assertEqual(inputs[0][-32:], base64.b64decode(fields[1], validate=True))
                    self.assertEqual(base64.b64decode(fields[2], validate=True), raw)

    def test_source_binding(self):
        auth_source, model = proof.AUTH.read_text(), proof.MODEL.read_text()
        proof.check(auth_source, model)
        for old, new in (
            ("import base64", "import base64\nbase64 = other"),
            ("0x8000 else", "0x4000 else"),
            ("0x1021", "0x8005"),
            ("crc = 0xFFFF", "crc = 0"),
            ("range(8)", "range(7)"),
            ("{tag}:{body}", "{body}"),
            ("checksum != expected_checksum", "checksum == expected_checksum"),
            ("match.groups()", "reversed(match.groups())"),
            ("{64})#", "{63})#"),
            ('signature == base64.b64encode(bytes(64))', 'signature == base64.b64encode(bytes(63))'),
            ('"canonical request signature must be nonzero"', 'private_key'),
            ("04000120", "02000120"),
            ('"0401"', '"0400"'),
            ("digest_size=48", "digest_size=32"),
            ("iroha:acct:id:v1", "iroha:acct:id:v2"),
            ("+ key, digest_size", "+ key[::-1], digest_size"),
            ("+ digest).hex()", "+ key).hex()"),
            ("+ digest).hex()", "+ digest).hex().upper()"),
            ("network_id,\n        method,", "network_id,\n        private_key,"),
            ("canonical_ed25519_account_header(public_key)", "canonical_ed25519_account_header(private_key)"),
            ("bytes.fromhex(raw_ed25519_public_key_hex(public_key))",
             "bytes.fromhex(raw_ed25519_public_key_hex(private_key))"),
            ('"X-Iroha-Signature": signature', '"X-Iroha-Signature": private_key'),
            ("if not verify_ed25519_signature_b64(", "if verify_ed25519_signature_b64("),
            ("network_id: Any)", "network_id: Any, extra=None)"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, auth_source)
                with self.assertRaises(ValueError):
                    proof.check(auth_source.replace(old, new, 1), model)

    def test_commitment_model_binding(self):
        header = proof.HEADER.read_bytes()
        for token in (b"iroha:acct:id:v1", b"0x01010030", b"rotate (v[d]! ^^^ va) 32",
                      b"[4, 0, 1, 32]", b"[4, 1]", b"List.range 48", b"digits false id"):
            with self.subTest(token=token):
                self.assertIn(token, header)
                with self.assertRaisesRegex(ValueError, "review account"):
                    proof.check(proof.AUTH.read_text(), proof.MODEL.read_text(),
                                header=header.replace(token, b"changed", 1))

    def test_model_binding(self):
        auth_source, model = proof.AUTH.read_text(), proof.MODEL.read_text()
        for part in ("0x1021", "0x8000", "bitStep 8", "0xFFFF", "crc >>> 8",
                     '"hash:"', "body.all upper", "text.toList = format body", "drop 5",
                     "sha (request n t)", "AccountHeader.encode", "secret (some pub)", "List.replicate 64 0", "drop 6",
                     "Char.toLower", "let key ← decode raw", "SignatureEncoding.encode key",
                     "CanonicalRequest.decimal t.timestamp", "t.nonce⟩"):
            with self.subTest(part=part):
                self.assertIn(part, model)
                with self.assertRaises(ValueError):
                    proof.check(auth_source, model.replace(part, "changed", 1))


if __name__ == "__main__":
    unittest.main()
