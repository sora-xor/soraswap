# SPDX-License-Identifier: Apache-2.0
"""Compare modeled outbound preflight packets to offline captures from both /api/call handlers."""

from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_browser_preflight as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules
from test_call_budget import CAP, TARGET, simulation


PROGRAM = r"""
import Lean
import SoraSwap.BrowserPreflight
import SoraSwap.BrowserExample
open Lean SoraSwap BrowserPreflight
open SignedExample (network sk pk call sha tool outer)

def intent : Intent := ⟨"alice",⟨"A","run"⟩,none⟩
def x := packet intent (.preparation CallBudget.cap 100)
def replies : List CallBudget.Reply :=
  [⟨intent.target,⟨"a","b"⟩,CallBudget.cap,some CallBudget.cap⟩]
def t := targetOf x 100 call.nonce
def msg := CanonicalRequest.signed sha (RequestSigning.Projection.request network t)

-- Actual successful modeled header construction, with the synthetic verifier.
def auth : Auth SignedExample.context intent x where
  scope := BrowserExample.prep.draft.scope
  reached := (Privacy.http_binding ..).mpr ⟨BrowserExample.scope,by decide,rfl⟩
  network := network
  parsed := RequestSigning.network_iff.mpr rfl
  tool := tool msg outer
  secret := call.secret
  pub := call.pub
  bound := SignedExample.sent.secret
  controller := SignedExample.sent.controller
  timestamp := 100
  nonce := call.nonce
  printable := SignedExample.sent.nonce
  headers := RequestSigning.fields pk outer t
  built := by
    refine RequestSigning.build_iff.mpr
      ⟨msg,sk,pk,outer,[],[],[],?_,SigningKeys.parse_encode ..,SigningKeys.parse_encode ..,
        ?_,by simp [outer],?_,by decide,rfl⟩
    · unfold RequestSigning.Projection.message
      rw [show RequestSigning.Projection.network BrowserExample.prep.draft.scope.network =
        some network from RequestSigning.network_iff.mpr rfl]
      rfl
    · simp [tool]
    · simp [tool]

theorem copy : NestedDisclosure.Copied id 1 [] intent.payload := by trivial
theorem sent : x ∈ traffic id [] intent 100 replies := by
  exact List.mem_cons_of_mem _ List.mem_cons_self

example : DetachedSigning.Attested auth.tool sk pk msg auth.headers.signature :=
  (authenticated auth copy sent).2.2.2.1

example : (other SignedExample.concrete auth copy sent).req.val.path = Submission.callPath := rfl

example : body (intention BrowserExample.delivery) (.preparation 1875000 100) =
    BodyCodec.encode BrowserExample.input.original := (delivered BrowserExample.delivery rfl).2

example : traffic id [("payload",.entry "password" false (.scalar "0") .empty)]
    intent 100 replies = [] :=
  blocked (key := "password") (v := .scalar "0") _ _ _ (by decide) (.child .here) (by decide)

structure Sample where
  gas : Nat
  used : Option Nat
  code : String
  deriving FromJson

structure Row where
  payload : Option String
  replies : List Sample
  packets : List (String × List Nat)
  deriving FromJson

def checkRow (r : Row) :=
  let i := {intent with payload := r.payload}
  let rs := r.replies.map fun s => (⟨i.target,⟨s.code,"b"⟩,s.gas,s.used⟩ : CallBudget.Reply)
  let sent := (phases i.target 100 rs).map (packet i)
  let expected := r.packets.map fun (route,bs) => (route.toUTF8.data.toList, bs.map Nat.toUInt8)
  sent == expected && sent.all fun p =>
    decide (observe p = i) && (BrowserPreflight.read p.1 p.2 "signature_b64").isNone

def rows : Except String (List Row) := Json.parse INPUT >>= fromJson?
#eval rows.toOption.any fun rs => !rs.isEmpty && rs.all checkRow
"""


class PreflightTests(unittest.TestCase):
    def capture(self, cls, payload, replies, *, blocked=False):
        signer = console.SignerBinding(
            environment="fixture", config_path=Path("unused"), authority="alice",
            torii_url="https://offline.invalid", network_id="fixture", private_key="unused",
            public_key="unused", basic_auth=None, warnings=[])
        record = {"torii_url": signer.torii_url, "mutation_policy": {"allowed": True}}
        resolve = Mock(return_value=(record, signer))
        instance = object.__new__(cls)
        instance.server = SimpleNamespace(state=SimpleNamespace(resolve_environment=resolve, repo_root=ROOT))
        instance.path = "/api/call"
        params = {**TARGET, "environment": "fixture", "authority": "alice",
                  "gas_limit": "auto", "payload": payload}
        data = json.dumps(params, ensure_ascii=False).encode()
        instance.headers = {"Content-Type": "application/json", "Content-Length": str(len(data))}
        instance.rfile = BytesIO(data)
        packets, samples = [], []
        remaining = list(replies)

        def transmit(request, *, timeout):
            route = urlsplit(request.full_url)
            self.assertIn(route.path, ["/v1/contracts/call", "/v1/contracts/call/simulate"])
            self.assertEqual(request.full_url, signer.torii_url + route.path)
            self.assertEqual(request.get_method(), "POST")
            self.assertEqual(request.get_header("X-iroha-signature"), "fixture-http-signature")
            self.assertEqual(headers.call_count, 1 + len(packets))
            self.assertEqual(headers.call_args.args, (signer,))
            self.assertEqual(headers.call_args.kwargs,
                             dict(method="POST", request_url=request.full_url, body=request.data))
            packets.append((route.path, list(request.data)))
            body = json.loads(request.data)
            if route.path == "/v1/contracts/call":
                # Preparation failed after the packet was released.
                status, result = 503, {}
            elif remaining:
                used = remaining.pop(0)
                changed = used == "changed-code"
                if changed:
                    used = 1
                status, result = 200, simulation(body, used)
                if changed:
                    result["code_hash_hex"] = "c" * 64
                samples.append(dict(gas=body["gas_limit"], used=used, code=result["code_hash_hex"]))
            else:
                raise OSError("offline fixture lost the response")
            reply = BytesIO(json.dumps(result).encode())
            reply.status = status
            reply.headers = {"Content-Type": "application/json"}
            return reply

        with (patch.object(console, "json_response") as response,
              patch.object(console, "browser_call_time_ms", return_value=100),
              patch.object(console, "sign_transaction_message_ed25519") as sign,
              patch.object(console, "verify_local_call_intent") as verify,
              patch.object(console, "canonical_account_request_headers",
                           return_value={"X-Iroha-Signature": "fixture-http-signature"}) as headers,
              patch.object(console.urllib.request, "build_opener") as opener):
            opener.return_value.open.side_effect = transmit
            instance.do_POST()
        response.assert_called_once()
        verify.assert_not_called()
        sign.assert_not_called()
        self.assertEqual(len(packets), headers.call_count)
        self.assertFalse(remaining)
        if blocked:
            resolve.assert_not_called()
            self.assertEqual(response.call_args.args[1], 400)
            self.assertEqual(packets, [])
        else:
            self.assertTrue(packets, response.call_args)
            self.assertLessEqual(len(packets), 19)
        return dict(payload=None if payload is None else json.dumps(
            payload, sort_keys=True, ensure_ascii=False, separators=(",", ":")),
            replies=samples, packets=packets)

    def test_differential_and_authenticated_witness(self):
        build_lean_modules("SoraSwap.BrowserPreflight", "SoraSwap.BrowserExample")
        escaped = {"雪": "q\\x\n,]}", "a": [{"signature_b64": "nested", "password": ""}, None]}
        rows = []
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            self.capture(cls, {"a": [{"p:ass-word": 0}]}, [], blocked=True)
            for payload, replies, count in [
                (escaped, [], 1), (None, [CAP], 2), ({}, [None], 1), (escaped, [1], 2),
                (escaped, [1, "changed-code"], 2),
                (escaped, [1, None, 1], 4), ({}, [0], 1), ({}, [CAP + 1], 1),
                (escaped, [1] + [None] * 16 + [1], 19), ({}, [1] + [None] * 17, 18),
            ]:
                with self.subTest(handler=cls.__name__, replies=replies):
                    row = self.capture(cls, payload, replies)
                    self.assertEqual(len(row["packets"]), count)
                    rows.append(row)
        literal = json.dumps(json.dumps(rows, ensure_ascii=False), ensure_ascii=False)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PROGRAM.replace("INPUT", literal),
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "true")

    def test_source_binding(self):
        sources = [proof.CONSOLE.read_text(), proof.TRADER.read_text(), proof.MODEL.read_text()]
        proof.check(*sources)
        for index, before, after in [
            (0, "canonical_signer=signer,", "canonical_signer=None,"),
            (1, "payload=request_payload,", 'payload={**request_payload,"key":signer.private_key},'),
            (1, 'else "POST",', 'else "GET",'),
            (2, '("gas_limit",toString gas)', '("token",toString gas)'),
            (2, "charge_limits", "other_limits"),
            (2, "Submission.post,x.1,[],x.2", "Submission.post,x.1,[],[]"),
        ]:
            with self.subTest(index=index, before=before):
                mutated = list(sources)
                self.assertIn(before, mutated[index])
                mutated[index] = mutated[index].replace(before, after)
                with self.assertRaises(ValueError):
                    proof.check(*mutated)
