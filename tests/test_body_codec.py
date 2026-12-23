# SPDX-License-Identifier: Apache-2.0
"""Check the Lean codec against the actual signed POST path using synthetic data."""
from pathlib import Path
import json
import subprocess
import sys
import unittest
from unittest.mock import MagicMock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_body_codec as proof
import serve_contract_console as console
from lean_test_support import build_lean_modules


PROGRAM = r"""
import Lean
import SoraSwap.BrowserTransport
import SoraSwap.BrowserExample
namespace ExactCodec
set_option maxRecDepth 4096
open SoraSwap
open BrowserExample (submitted exchange input wire concrete success fragments)
open SignedExample (pk)
open BodyCodec (encode decode)

example : decode wire.body = submitted :=
  (BodyCodec.authenticated concrete success fragments).2.1

def recovered := BrowserTransport.observe (BrowserDisclosure.transport wire)

example : BrowserTransport.emit recovered = BrowserDisclosure.transport wire :=
  (BrowserTransport.sent concrete success fragments).2

def visibleOK : Bool :=
  recovered.1.verificationKey == pk.val && recovered.1.transaction == exchange.draft.payload &&
  recovered.1.authority == SignedExample.account && recovered.1.address == SignedExample.address &&
  recovered.1.entrypoint == SignedExample.method &&
  recovered.1.fee == BrowserExample.writeFee BrowserExample.quoted &&
  recovered.1.payload == some SignedExample.arguments &&
  recovered.1.created == input.prep.stable.created && recovered.1.ttl == input.prep.stable.ttl &&
  recovered.1.timestamp == input.timestamp && recovered.1.nonce == input.nonce &&
  recovered.2 == DetachedSigning.signatures wire
end ExactCodec

open Lean SoraSwap BodyCodec

structure Row where
  fields : List (String × String)
  bytes : List Nat
  deriving FromJson

def check (r : Row) :=
  let f : Submission.Fields := fun k => r.fields.lookup k
  let body := r.bytes.map Nat.toUInt8
  let same := (keys ++ ["", "private_key", "signature"]).all fun k => decode body k == f k
  let good := r.fields.all fun p => keys.contains p.1 && (!raw p.1 || framed p.2)
  (encode f == body) && same && good

-- The mocked transport below submits real compact JSON bodies with
-- different nested payloads. Supply synthetic account headers and
-- check the reader against the original Python values independently.
def observe (r : Row) :=
  let f : Submission.Fields := fun k => r.fields.lookup k
  if f "signature_b64" != some "YWJj" then true else
    let packet : BrowserTransport.Packet :=
      (r.bytes.map Nat.toUInt8, ⟨"account", "AAEC", "outer", [49,50,51], [65,66]⟩)
    let (p, sigs) := BrowserTransport.observe packet
    some p.authority == f "authority" && some p.entrypoint == f "entrypoint" &&
      p.payload == f "payload" && some p.fee == f "fee_payment" &&
      some (toString p.created) == f "creation_time_ms" &&
      some (toString p.ttl) == f "transaction_ttl_ms" && p.transaction == [120] &&
      p.verificationKey == [0,1,2] && p.timestamp == 123 && p.nonce == [65,66] &&
      sigs == ("YWJj", "outer")

def args : Except String (List Row × List String × List String) := Json.parse INPUT >>= fromJson?

-- Two fields collide under this synthetic constant digest, although
-- decoding these two UTF-8 byte strings produces different selectors.
def selector (s : String) : Submission.Fields := fun k =>
  if k = "entrypoint" then some s else none
def request (s : String) : CanonicalRequest.Request :=
  ⟨List.replicate 32 7, Submission.post, Submission.callPath, [], encode (selector s), 7, [78]⟩

example (s : String) : Valid (selector s) := by
  intro k v h
  unfold selector at h
  split at h
  · subst k
    exact ⟨by decide, by intro impossible; contradiction⟩
  · contradiction

def casesOK : Bool :=
  match args with
  | .error _ => false
  | .ok (rows, good, bad) =>
    let a := request "send"
    let b := request "mint"
    ExactCodec.visibleOK && rows.all check && rows.any (fun r => r.fields.lookup "signature_b64" == some "YWJj") &&
      rows.all observe && good.all framed && bad.all (!framed ·) &&
      a.body != b.body &&
      CanonicalRequest.signed (fun _ => [0]) a == CanonicalRequest.signed (fun _ => [0]) b &&
      CanonicalRequest.signed id a != CanonicalRequest.signed id b

#eval casesOK
"""


def samples():
    controls = "".join(map(chr, range(32)))
    nested = {
        "signature_b64": "nested only",
        "payload": [{"authority": "nested", "quoted": '"},]:' + controls + '\\'},
                    [True, False, None, -7, 3.125, [], {}]],
        '",}': "東京👋",
    }
    prepared = dict(entrypoint="transfer", contract_address="asset-01", authority="alice",
                    transaction_ttl_ms=900_000, creation_time_ms=1_800_000_000_000,
                    fee_payment=console.authority_fee_payment_intent(console.DEFAULT_GAS_LIMIT))
    yield prepared
    yield dict(prepared, payload=nested)
    submitted = dict(prepared, signature_b64="YWJj", transaction_payload_b64="eA==",
                     public_key_hex="ab" * 32, payload=nested)
    yield submitted
    yield dict(submitted, payload=0, entrypoint='\\":,}{[]/' + controls + "e\u0301🙂")
    yield dict(submitted, payload=False, authority='雪,"authority":"other')
    yield dict(submitted, payload=[[nested], nested], creation_time_ms=2**64-1)
    yield dict(submitted, payload='"},"signature_b64":"inner",{"\\')
    alias = dict(submitted, contract_alias="dex.soraswap")
    del alias["contract_address"]
    yield alias


def fields(payload):
    # Only raw JSON fragments pass through Python's encoder on the input
    # side. Lean escapes all strings and assembles the whole object itself.
    raw = {"payload", "fee_payment", "creation_time_ms", "transaction_ttl_ms"}
    return [(k, json.dumps(v, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
             if k in raw else v) for k, v in payload.items()]


class BodyCodec(unittest.TestCase):
    def test_signed_bytes(self):
        build_lean_modules("SoraSwap.BrowserTransport", "SoraSwap.BrowserExample")
        rows = [{"fields": [], "bytes": list(b"{}")}]
        for payload in samples():
            signer = console.SignerBinding(
                environment="fixture", config_path=Path("unused"), authority=payload["authority"],
                torii_url="https://offline.invalid", network_id="fixture", private_key="unused",
                public_key="unused", basic_auth=None, warnings=[])
            opener = MagicMock()
            opener.open.return_value.__enter__.return_value = MagicMock(
                status=200, headers={"Content-Type": "application/json"}, read=lambda *_: b"{}")
            with (patch.object(console.urllib.request, "build_opener", return_value=opener),
                  patch.object(console, "build_account_request_headers", return_value={}) as signed):
                console.proxy_torii_request(
                    signer.torii_url, "/v1/contracts/call", method="POST", payload=payload,
                    query=None, basic_auth=None, timeout=1, canonical_signer=signer,
                    environment=signer.environment)
            sent = opener.open.call_args.args[0].data
            self.assertEqual(sent, signed.call_args.kwargs["body"])
            self.assertEqual(json.loads(sent), payload)
            rows.append({"fields": fields(payload), "bytes": list(sent)})

        good = ["null", "{}", "[]", '"{}"', '[{"x":"},]"}]', "1.25e-4"]
        bad = ["", "}", "]", "{", "[", '"', '"trailing\\', '0,"authority":"other"',
               '[1,2],"signature_b64":"outer"', '{},"entrypoint":"other"']
        data = json.dumps(json.dumps([rows, [good, bad]], ensure_ascii=False), ensure_ascii=False)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PROGRAM.replace("INPUT", data),
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "true")

    def test_drift(self):
        originals = [path.read_text() for path in (proof.CONSOLE, proof.SHELL, proof.MODEL)]
        proof.check(*originals)
        for index, old, new in (
            (0, 'json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))',
             'json.dumps(payload, ensure_ascii=True, sort_keys=True, separators=(",", ":"))'),
            (0, 'json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))',
             'json.dumps(payload, ensure_ascii=False, sort_keys=False, separators=(",", ":"))'),
            (0, 'json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))',
             'json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ": "))'),
            (0, 'data=encoded_payload,', 'data=b"{}",'),
            (0, '"signature_b64": signature_b64,', '"renamed": signature_b64,'),
            (0, '"fee_payment": prepared["stable"]["fee_payment"],', ''),
            (1, '"contract_alias",', '"alternate",'),
            (2, '"entrypoint", "fee_payment",', '"fee_payment", "entrypoint",'),
            (2, '"fee_payment", "payload", "transaction_ttl_ms"', '"fee_payment", "transaction_ttl_ms"'),
        ):
            with self.subTest(old=old, new=new):
                sources = originals.copy()
                self.assertIn(old, sources[index])
                sources[index] = sources[index].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check(*sources)


if __name__ == "__main__":
    unittest.main()
