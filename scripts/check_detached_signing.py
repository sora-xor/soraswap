#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind prepared transaction bytes and local signatures through HTTP framing.

The signer, hash functions and normalized target have the same runtime
assumptions as the checked HTTP request model. The callback must serialize
the assembled dictionary faithfully and use the reviewed signed transport.
Protocol.Exchange models the separate native payload comparison.
"""
from __future__ import annotations

import ast
import re

import check_call_budget as budget
import check_privacy as privacy
import check_request_signing as request

CONSOLE = request.CONSOLE
MODEL = request.MODEL.with_name("DetachedSigning.lean")


HELPERS = """from iroha_canonical_request_auth import (
    CANONICAL_ACCOUNT_AUTH_HEADERS, build_account_request_headers, canonical_account_request_message,
    canonical_ed25519_account_header, canonical_network_id_bytes, canonical_request_query,
    raw_ed25519_public_key_hex, sign_ed25519_message, verify_ed25519_signature_b64)
CANONICAL_BASE64_RE = re.compile('^[A-Za-z0-9+/]+={0,2}$')
def decode_canonical_base64(value: Any, field_name: str, *, maximum: int) -> bytes:
    if not isinstance(value, str) or not value or len(value) > 4 * ((maximum + 2) // 3):
        raise ValueError(f'{field_name} must be a non-empty canonical padded-base64 string')
    if not CANONICAL_BASE64_RE.fullmatch(value) or any((char.isspace() for char in value)):
        raise ValueError(f'{field_name} must be a non-empty canonical padded-base64 string')
    try:
        decoded = base64.b64decode(value, validate=True)
    except (ValueError, base64.binascii.Error) as exc:
        raise ValueError(f'{field_name} must be a non-empty canonical padded-base64 string') from exc
    if not decoded or len(decoded) > maximum or base64.b64encode(decoded).decode('ascii') != value:
        raise ValueError(f'{field_name} must be a non-empty canonical padded-base64 string')
    return decoded
def iroha_transaction_signing_message(transaction_payload: bytes) -> bytes:
    digest = bytearray(hashlib.blake2b(transaction_payload, digest_size=32).digest())
    digest[-1] |= 1
    return bytes(digest)
def sign_transaction_message_ed25519(private_key: str, public_key: str | None, message: bytes) -> str:
    if len(message) != 32:
        raise ValueError('signing message must be the exact 32-byte prepared transaction hash')
    return sign_ed25519_message(private_key, public_key, message, context='detached transaction signing')
def validate_prepared_transaction(response_json: dict[str, Any], *, context: str) -> dict[str, Any]:
    transaction_payload_b64 = response_json.get('transaction_payload_b64')
    signing_message_b64 = response_json.get('signing_message_b64')
    transaction_payload = decode_canonical_base64(transaction_payload_b64, 'transaction_payload_b64', maximum=16 * 1024 * 1024)
    signing_message = decode_canonical_base64(signing_message_b64, 'signing_message_b64', maximum=32)
    if len(signing_message) != 32 or signing_message != iroha_transaction_signing_message(transaction_payload):
        raise ValueError(f'{context} signing message does not match the exact canonical transaction payload')
    return {'transaction_payload_b64': transaction_payload_b64, 'signing_message': signing_message, 'signing_message_b64': signing_message_b64}"""


def helpers(console):
    module = ast.parse(console)
    expected_import, expected_regex, *functions = ast.parse(HELPERS).body
    imports = [n for n in module.body if isinstance(n, ast.ImportFrom) and
               n.module == "iroha_canonical_request_auth"]
    patterns = [n for n in module.body if privacy.same_target(n, "CANONICAL_BASE64_RE")]
    if (list(map(ast.dump, imports)) != [ast.dump(expected_import)] or
            list(map(ast.dump, patterns)) != [ast.dump(expected_regex)]):
        raise ValueError("unexpected signer import or Base64 alphabet")
    for fn in functions:
        actual = privacy.function(module, fn.name)
        if actual not in module.body or ast.dump(actual) != ast.dump(fn):
            raise ValueError(f"review representation or data flow in {fn.name}")
    fixed = {n.name for n in functions} | {n.name for n in expected_import.names}
    if any(isinstance(n, ast.Name) and n.id in fixed and isinstance(n.ctx, (ast.Store, ast.Del))
           for n in ast.walk(module)):
        raise ValueError("unexpected rebinding in the detached signer")
    return module


def check(console, model):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or code.count("end Projection") != 1
            or "\n" + PROJECTION + "\n" not in code):
        raise ValueError("review DetachedSigning.Projection")

    module = helpers(console)
    # Check every stage, the actual overwrites used by Submission.assemble
    # and the method/path linked by the HTTP proof.
    shared = privacy.OUTPUT.read_text()
    call = privacy.function(module, "execute_detached_contract_call")
    entries = privacy.projection(privacy.assigned(call, "submission_request"))
    fields = "def submission : List (String × Input) := [\n  " + ",\n  ".join(entries) + "\n]"
    if fields not in shared or "\n".join(privacy.detached_checks(module)) not in shared:
        raise ValueError("unexpected detached signing stages or wire fields")
    submission = MODEL.with_name("Submission.lean").read_text()
    if """
def callPath : Bytes := "/v1/contracts/call".toUTF8.data.toList
def post : Bytes := "POST".toUTF8.data.toList
""" not in submission:
        raise ValueError("review signed submission target")
    # Includes prepare-vs-submit validation and the signing block through
    # assembly. RequestSigning covers the HTTP signer and proxy handoff.
    budget.check(console, budget.MODEL.read_text())
    request.check(request.AUTH.read_text(), request.MODEL.read_text(), console)
    trader = ast.parse(CONSOLE.with_name("serve_trader_ui.py").read_text())
    shell = ast.parse(CONSOLE.with_name("current_torii_contract.py").read_text())
    privacy.signer_routes(module, trader, shell, CONSOLE.with_name("common.sh").read_text())
    for frontend in (module, trader, shell):
        proxy = privacy.only(privacy.calls(frontend, "proxy_torii_request"), "HTTP proxy")
        if frontend is shell:
            privacy.forwards(proxy, method="'POST'", query="None")
        else:
            privacy.forwards(proxy, method="'GET' if request_payload is None else 'POST'", query="query")


PROJECTION = """namespace Projection

def dataChar (c : Char) :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
    ('0' ≤ c && c ≤ '9') || c == '+' || c == '/'

def tailOK : List Char → Bool
  | [] => true
  | c :: cs => if c = '=' then cs == [] || cs == ['='] else dataChar c && tailOK cs

def spelling (s : String) := s.toList.head?.any dataChar && tailOK s.toList

def bounded (maximum : Nat) (s : String) : Option Bytes := do
  if s.length > 4 * ((maximum + 2) / 3) ∨ !spelling s then none else
  let bs ← decode s
  if bs = [] ∨ bs.length > maximum ∨ encode bs ≠ s then none else some bs

def mark (bs : Bytes) : Bytes :=
  match bs.reverse with
  | [] => []
  | x :: xs => xs.reverse ++ [x ||| 1]

def digest (blake : Bytes → Bytes) (payload : Bytes) := mark (blake payload)

def limit : Nat := 16 * 1024 * 1024

def prepare (blake : Bytes → Bytes) (payload64 message64 : String) : Option (Bytes × Bytes) := do
  let payload ← bounded limit payload64
  let signing ← bounded 32 message64
  if signing.length ≠ 32 ∨ signing ≠ digest blake payload then none else some (payload, signing)

structure Call where
  original : Submission.Fields
  fee : String
  payload64 : String
  message64 : String
  secret : String
  pub : String
  network : String
  timestamp : Nat
  nonce : Bytes

def parts (i : Call) (sig : String) : Submission.Parts :=
  ⟨i.original, i.payload64, i.fee, String.ofList ((i.pub.toList.drop 6).map Char.toLower), sig⟩

def target (i : Call) (body : Bytes) : Target :=
  ⟨Submission.post, Submission.callPath, [], body, i.timestamp, i.nonce⟩

structure Wire where
  fields : Submission.Fields
  body : Bytes
  headers : Headers

def submit (blake sha : Bytes → Bytes) (json : Submission.Fields → Bytes)
    (tx http : RunTool) (i : Call) : Option Wire := do
  let (_, signing) ← prepare blake i.payload64 i.message64
  let sig ← (SigningKeys.Projection.sign SignatureEncoding.codec tx
    "detached transaction signing" i.secret (some i.pub) signing).toOption
  let fields := Submission.assemble (parts i sig)
  let body := json fields
  let headers ← build sha http i.network i.secret i.pub (target i body)
  return ⟨fields, body, headers⟩

end Projection"""


if __name__ == "__main__":
    check(CONSOLE.read_text(), MODEL.read_text())
    print("Checked detached signing, prepared transaction encoding and HTTP handoff")
