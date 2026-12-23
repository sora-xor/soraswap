# SPDX-License-Identifier: Apache-2.0
"""Synthetic drafts through both signer gates. Intercept the verifier, child and HTTP opener."""
import base64
import binascii
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import MagicMock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_detached_signing as proof
import iroha_canonical_request_auth as auth
import serve_contract_console as console
from lean_test_support import build_lean_modules
from test_contract_console import contract_call_response

SECRET = "802620" + "05" * 32
PUBLIC = "eD0120" + "ABfc" * 16
LABEL = "hash:" + "41" * 32
NETWORK = f"{LABEL}#{binascii.crc_hqx(LABEL.encode(), 0xffff):04X}"
URL = "https://offline.invalid"
NOW = 1_800_000_000_000
TX = bytes(range(64))
HTTP = b"H" * 64


def b64(bs):
    return base64.b64encode(bs).decode("ascii")


def draft(bs, mode=0):
    raw = hashlib.blake2b(bs, digest_size=32).digest()
    signed = raw[:-1] + bytes([raw[-1] | 1])
    return dict(payload=b64(bs), message=b64(signed), preimage=list(bs), raw=list(raw), mode=mode)


def rows():
    for n in [1, 2, 3, 4, 31, 32, 33, 256]:
        yield draft(bytes(range(n)))
    yield draft(b"")
    d = draft(b"\0")
    for bad in ("AB==", "A===", "AA=", "A A==", "AA==\n", "AA==AA==", "_w==", "ＡＡ=="):
        yield dict(d, payload=bad)
    yield dict(draft(b"x"), message=d["message"])
    for bad in ("", b64(bytes(31)), b64(bytes(32)), b64(bytes(33)), d["message"] + "="):
        yield dict(d, message=bad)
    for mode in (1, 2, 3, 4, 5, 6):
        yield draft(b"two signing stages", mode)


PROGRAM = """import Lean
import SoraSwap.DetachedSigning
open Lean SoraSwap SoraSwap.SigningFiles SoraSwap.DetachedSigning.Projection

example : DetachedSigning.LastBit [1,254] [1,255] := by
  exact (DetachedSigning.mark_iff.mp (by decide)).resolve_left (by decide)
example : mark [1,254] ≠ mark [1,252] := by decide
example : mark [1,254] ≠ mark [0,254] := by decide

structure Row where
  payload : String
  message : String
  raw : List Nat
  mode : Nat
  preimage : List Nat
  body : List Nat
  bodyHash : List Nat
  deriving FromJson

def tx (r : Row) : SigningResult.Projection.RunTool := fun args =>
  if args.length = 2 then .exited (if r.mode = 1 then 1 else 0)
    ((List.range (if r.mode = 2 then 63 else 64)).map Nat.toUInt8) []
  else .exited (if r.mode = 3 then 1 else 0) [] []
def http (r : Row) : SigningResult.Projection.RunTool := fun args =>
  if args.length = 2 then .exited (if r.mode = 4 then 1 else 0)
    (List.replicate (if r.mode = 5 then 63 else 64) 72) []
  else .exited (if r.mode = 6 then 1 else 0) [] []
def observe (r : Row) :=
  let sha := fun (bs : Bytes) => if bs.map UInt8.toNat == r.body then r.bodyHash.map Nat.toUInt8 else []
  let blake := fun (bs : Bytes) => if bs.map UInt8.toNat == r.preimage then r.raw.map Nat.toUInt8 else []
  let original : Submission.Fields := fun k => if k = "authority" then some "alice" else none
  let i : Call := ⟨original, "fee", r.payload, r.message, "SECRET", "PUBLIC", "NETWORK", 123,
    "fixture-nonce".toUTF8.data.toList⟩
  let outputs := submit blake sha (fun _ => r.body.map Nat.toUInt8) (tx r) (http r) i
  let fields := match outputs with
    | none => Json.null
    | some w =>
      let m := RequestSigning.Projection.message sha i.network (target i w.body)
      Json.arr #[toJson (["authority","transaction_payload_b64","public_key_hex","signature_b64"].map w.fields),
        toJson [w.headers.account, w.headers.publicKey, w.headers.signature],
        toJson ((m.getD []).map UInt8.toNat)]
  Json.arr #[toJson ((digest blake (r.preimage.map Nat.toUInt8)).map UInt8.toNat), fields]

def params : Except String (List Row × List (Nat × String)) := Json.parse INPUT >>= fromJson?
def decodeCase (p : Nat × String) := (bounded p.1 p.2).map (List.map UInt8.toNat)
#eval IO.println (toJson (((params.toOption.getD ([], [])).1.map observe),
  ((params.toOption.getD ([], [])).2.map decodeCase))).compress
"""


def evaluate(cases, limits):
    build_lean_modules("SoraSwap.DetachedSigning")
    program = PROGRAM.replace("SECRET", SECRET).replace("PUBLIC", PUBLIC).replace("NETWORK", NETWORK)
    data = json.dumps(json.dumps([cases, limits], ensure_ascii=False), ensure_ascii=False)
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", text=True, input=program.replace("INPUT", data),
                            capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1800] + result.stderr)
    return json.loads(result.stdout)


class DetachedSigning(unittest.TestCase):
    def dispatch(self, row):
        signer = console.SignerBinding(
            environment="fixture", config_path=Path("unused"), authority="alice",
            torii_url=URL, network_id=NETWORK, private_key=SECRET, public_key=PUBLIC,
            basic_auth=None, warnings=[])
        prepared, admitted = [contract_call_response(contract_address="address", entrypoint="run",
                                                       creation_time_ms=NOW, submitted=s) for s in (False, True)]
        prepared.update(transaction_payload_b64=row["payload"], signing_message_b64=row["message"])
        original = dict(authority="alice", contract_address="address", entrypoint="run",
                        payload={"signature_b64": "nested", "name": "東京"},
                        fee_payment=console.authority_fee_payment_intent(console.DEFAULT_GAS_LIMIT))
        response = MagicMock(status=200, headers={"Content-Type": "application/json"})
        response.read.side_effect = [json.dumps(item).encode() for item in (prepared, admitted)]
        opener = MagicMock()
        opener.open.return_value.__enter__.return_value = response
        attempts = []
        mode = row["mode"]

        def child(argv, inputs):
            # Preparation has its own HTTP signature. Faults target only the
            # subsequent transaction and authenticated submission.
            message = inputs[1]
            transaction = len(message) == 32
            phase = 0 if transaction else 3
            status = 0
            if argv[0] == "-sign":
                self.assertEqual(inputs[0][-32:], bytes.fromhex(SECRET[6:]))
                raw = TX if transaction else HTTP
                if attempts and mode == phase + 1:
                    status = 1
                if attempts and mode == phase + 2:
                    raw = raw[:-1]
                attempts.append((message, raw))
            else:
                self.assertEqual(argv[0], "-verify")
                self.assertEqual(inputs[0][-32:], bytes.fromhex(PUBLIC[6:]))
                self.assertEqual(tuple(inputs[1:]), attempts[-1])
                if len(attempts) > 1 and mode == phase + 3:
                    status = 1
                raw = b""
            return SimpleNamespace(returncode=status, stdout=raw, stderr=b"")

        handler = object.__new__(console.ContractConsoleHandler)
        with (patch.object(console.urllib.request, "build_opener", return_value=opener),
              patch.object(console, "verify_local_call_intent", return_value="ab" * 32),
              patch.object(console, "browser_call_time_ms", return_value=NOW),
              patch.object(auth, "_run_openssl_pkeyutl", side_effect=child),
              patch.object(auth.time, "time_ns", return_value=123_000_000),
              patch.object(auth.secrets, "token_urlsafe", return_value="fixture-nonce")):
            result = console.execute_detached_contract_call(
                handler.execute_upstream_request, environment="fixture", signer=signer,
                torii_url=URL, request_payload=original, timeout=1)

        row["body"] = []
        row["bodyHash"] = []
        if opener.open.call_count == 1:
            self.assertFalse(result["ok"])
            self.assertEqual(len(attempts), 1 if not mode else 2 if mode <= 3 else 3)
            return None
        self.assertEqual(opener.open.call_count, 2)
        self.assertTrue(result["ok"])
        sent = opener.open.call_args_list[1].args[0]
        body = json.loads(sent.data)
        row["body"] = list(sent.data)
        row["bodyHash"] = list(hashlib.sha256(sent.data).digest())
        self.assertEqual(len(attempts), 3)
        self.assertEqual(attempts[1][0], base64.b64decode(row["message"]))
        self.assertEqual(body["fee_payment"], prepared["operation_receipt"]["fee_payment"])
        self.assertEqual(body["payload"], original["payload"])
        fields = [body[k] for k in ("authority", "transaction_payload_b64", "public_key_hex", "signature_b64")]
        headers = [sent.get_header(k.capitalize()) for k in ("X-Iroha-Account", "X-Iroha-Public-Key", "X-Iroha-Signature")]
        return [fields, headers, list(attempts[-1][0])]

    def test_two_signatures_and_limits(self):
        cases = list(rows())
        observed = [self.dispatch(row) for row in cases]
        self.assertEqual([x is not None for x in observed], [i < 8 for i in range(len(cases))])
        limits = [(n, b64(bytes(size))) for n in (0, 1, 2, 3, 4, 32)
                  for size in range(max(0, n-2), n+3)]
        limits += [(32, text) for text in ("AB==", "AAB=", "AA===", "=AAA", "\n", "AA==\n")]
        outputs, bounded = evaluate(cases, limits)
        for row, actual, (marked, wire) in zip(cases, observed, outputs, strict=True):
            self.assertEqual(actual, wire)
            self.assertEqual(marked, row["raw"][:-1] + [row["raw"][-1] | 1])
        for (n, text), expected in zip(limits, bounded, strict=True):
            try:
                raw = list(console.decode_canonical_base64(text, "vector", maximum=n))
            except ValueError:
                raw = None
            self.assertEqual(raw, expected)

    def test_source(self):
        source, model = proof.CONSOLE.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ("[A-Za-z0-9+/]+={0,2}", "[A-Za-z0-9+/]+={0,3}"),
            ("((maximum + 2) // 3)", "((maximum + 1) // 3)"),
            ("b64decode(value, validate=True)", "b64decode(value, validate=False)"),
            ("len(decoded) > maximum", "len(decoded) >= maximum"),
            ('b64encode(decoded).decode("ascii") != value', 'b64encode(decoded).decode("ascii") == value'),
            ("digest[-1] |= 1", "digest[0] |= 1"),
            ("blake2b(transaction_payload, digest_size=32)", "blake2b(transaction_payload, digest_size=31)"),
            ("maximum=16 * 1024 * 1024", "maximum=32 * 1024 * 1024"),
            ("if len(message) != 32", "if len(message) == 32"),
            ("if len(signing_message) != 32 or", "if len(signing_message) != 32 and"),
            ('public_key_hex = raw_ed25519_public_key_hex(signer.public_key)',
             'public_key_hex = raw_ed25519_public_key_hex(signer.private_key)'),
            ('"signature_b64": signature_b64', '"signature_b64": signer.private_key'),
            ("request_payload=submission_request,", "request_payload=request_payload,"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new, 1), model)

    def test_model(self):
        source, model = proof.CONSOLE.read_text(), proof.MODEL.read_text()
        for part in ("dataChar", "cs == ['=']", "4 * ((maximum + 2) / 3)", "bs.length > maximum",
                     "encode bs ≠ s", "x ||| 1", "16 * 1024 * 1024", "bounded 32 message64",
                     "signing ≠ digest blake payload", "i.pub.toList.drop 6",
                     "i.secret (some i.pub) signing", "Submission.assemble (parts i sig)",
                     "Submission.post", "i.network i.secret i.pub", "target i body"):
            with self.subTest(part=part):
                self.assertIn(part, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(part, "changed", 1))


if __name__ == "__main__":
    unittest.main()
