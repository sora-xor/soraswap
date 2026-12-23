#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the HTTP signer to the canonical network and identity fields.

Check the closed module interface, the conversion helpers, and the existing
signer and normalized-target projections. No import of the signing module,
client-file access or communication with an external process is required.
"""
from __future__ import annotations

import ast
import hashlib
import re
from string import Template

import check_canonical_request as canonical
import check_signing_result as signer

AUTH = canonical.AUTH
CONSOLE = canonical.CONSOLE
MODEL = canonical.LEAN.with_name("RequestSigning.lean")
HEADER = MODEL.with_name("AccountHeader.lean")
HEADER_SHA256 = "c81b6478ec32ff72c9737aa97d48d3790b33641f311fcd1a419b32be43d8a604"


# Ban unexpected imports, extra bindings, decorators, reordered positional
# parameters and rebinding of any of the names used by the checked bodies.
INTERFACE = """from __future__ import annotations
import base64
from contextlib import ExitStack
import hashlib
import os
import re
import secrets
import shutil
import stat
import subprocess
import tempfile
import time
import urllib.parse
from typing import Any
ED25519_PRIVATE_MULTIHASH_RE = re.compile('^802620([0-9A-Fa-f]{64})$')
ED25519_PUBLIC_MULTIHASH_RE = re.compile('^ed0120([0-9A-Fa-f]{64})$', re.IGNORECASE)
CANONICAL_NETWORK_ID_RE = re.compile('^hash:([0-9A-F]{64})#([0-9A-F]{4})$')
CANONICAL_ACCOUNT_AUTH_HEADERS = ('X-Iroha-Account', 'X-Iroha-Public-Key', 'X-Iroha-Signature', 'X-Iroha-Timestamp-Ms', 'X-Iroha-Nonce')
def _check_signing_input(fd: int, expected_size: int) -> None: ...
def _anonymous_regular_file(files: ExitStack, payload: bytes) -> int: ...
def _run_openssl_pkeyutl(arguments: list[str], inputs: list[bytes]) -> subprocess.CompletedProcess[bytes]: ...
def raw_ed25519_public_key_hex(public_key: str | None) -> str: ...
def verify_ed25519_signature_b64(public_key: str | None, message: bytes, signature_b64: str) -> bool: ...
def sign_ed25519_message(private_key: str, public_key: str | None, message: bytes, *, context: str) -> str: ...
def _iroha_literal_crc16(tag: str, body: str) -> int: ...
def canonical_network_id_bytes(network_id: Any) -> bytes: ...
def canonical_ed25519_account_header(public_key: str | None) -> str: ...
def _canonical_form_decode(raw: str) -> str: ...
def _canonical_form_encode(value: str) -> str: ...
def canonical_request_query(raw_query: str) -> str: ...
def canonical_account_request_message(network_id: str, method: str, request_url: str, body: bytes, timestamp_ms: int, nonce: str) -> bytes: ...
def build_account_request_headers(*, network_id: str, private_key: str, public_key: str, method: str, request_url: str, body: bytes, timestamp_ms: int | None=None, nonce: str | None=None) -> dict[str, str]: ..."""

HELPERS = """def _iroha_literal_crc16(tag: str, body: str) -> int:
    crc = 0xFFFF
    for byte in f'{tag}:{body}'.encode('ascii'):
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ POLYNOMIAL) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return crc
def canonical_network_id_bytes(network_id: Any) -> bytes:
    match = CANONICAL_NETWORK_ID_RE.fullmatch(network_id if isinstance(network_id, str) else '')
    if match is None:
        raise ValueError('network_id must be canonical hash:<64 uppercase hex>#<4 uppercase hex>')
    body, checksum = match.groups()
    expected_checksum = f"{_iroha_literal_crc16('hash', body):04X}"
    if checksum != expected_checksum:
        raise ValueError(f'network_id checksum mismatch (expected {expected_checksum})')
    return bytes.fromhex(body)
def canonical_ed25519_account_header(public_key: str | None) -> str:
    key = bytes.fromhex(raw_ed25519_public_key_hex(public_key))
    digest = hashlib.blake2b(
        bytes.fromhex("04000120") + key, digest_size=48, person=b"iroha:acct:id:v1"
    ).digest()
    return "0x" + (bytes.fromhex("0401") + digest).hex()"""


def project(auth):
    module = ast.parse(auth)
    if ast.get_docstring(module) is not None:
        del module.body[0]
    reviewed = ast.parse(HELPERS)
    bodies = {}
    for node in module.body:
        if isinstance(node, ast.FunctionDef):
            bodies[node.name] = node.body
            node.body = [ast.Expr(ast.Constant(Ellipsis))]
    if ast.dump(module) != ast.dump(ast.parse(INTERFACE)):
        raise ValueError("unexpected signer bindings or parameters")

    def constants(actual, expected):
        if isinstance(expected, ast.Name) and expected.id == "POLYNOMIAL":
            if not isinstance(actual, ast.Constant):
                raise ValueError("expected a literal in the HTTP signer")
            value = actual.value
            if type(value) is not int or not 0 < value < 65536:
                raise ValueError("expected a 16-bit CRC polynomial")
            params["polynomial"] = f"0x{value:04X}"
            return
        if type(actual) is type(expected):
            if isinstance(expected, ast.AST):
                for field, child in ast.iter_fields(expected):
                    constants(getattr(actual, field), child)
                return
            if isinstance(expected, list) and len(actual) == len(expected):
                for x, y in zip(actual, expected, strict=True):
                    constants(x, y)
                return
            if actual == expected:
                return
        raise ValueError("review network checksum, literal parsing or controller encoding")

    params = {}
    for node in reviewed.body:
        constants(bodies[node.name], node.body)
    return PROJECTION.substitute(params)


def check(auth, model, console=None, *, header=None):
    header = HEADER.read_bytes() if header is None else header
    if hashlib.sha256(header).hexdigest() != HEADER_SHA256:
        raise ValueError("review account personalization, compression and hex encoding")
    expected = project(auth)
    if model.count("namespace Projection") != 1 or model.count("end Projection") != 1:
        raise ValueError("expected exactly one RequestSigning projection")
    prefix = model[:model.index("end Projection") + len("end Projection")]
    actual = re.sub(r"/-.*?-/|--[^\n]*", "", prefix, flags=re.S).strip()
    if actual != expected:
        raise ValueError("review network and HTTP header projection")
    # Include the complete header dictionary, signing and verification calls,
    # both multihash parsers, normalized message and console handoff.
    console = CONSOLE.read_text() if console is None else console
    canonical.check(auth, console, canonical.LEAN.read_text())
    signer.check(auth, console, signer.MODEL.read_text(), signer.BOUNDARY.read_text())


PROJECTION = Template("""import SoraSwap.SignatureEncoding
import SoraSwap.AccountHeader


namespace SoraSwap.RequestSigning

open SigningFiles SigningBoundary SigningResult.Projection
open SigningKeys (digits)
open SigningKeys.Projection (decode parse)
open AccessLog.Projection (hex)

namespace Projection

structure Network where
  bytes : Bytes
  size : bytes.length = 32

def upper (x : Char) := ('0' ≤ x && x ≤ '9') || ('A' ≤ x && x ≤ 'F')

def bitStep (x : UInt16) : UInt16 :=
  if x &&& 0x8000 ≠ 0 then (x <<< 1) ^^^ $polynomial else x <<< 1

def crcByte (state : UInt16) (x : Char) :=
  Nat.repeat bitStep 8 (state ^^^ (x.toNat.toUInt16 <<< 8))

def checksum (body : List Char) : List Char :=
  let crc := ("hash:".toList ++ body).foldl crcByte 0xFFFF
  digits true [(crc >>> 8).toUInt8, crc.toUInt8]

def format (body : List Char) := "hash:".toList ++ body ++ '#' :: checksum body

def network (text : String) : Option Network := do
  let body := (text.toList.drop 5).take 64
  if body.length = 64 ∧ body.all upper ∧ text.toList = format body then
    let bytes ← decode body
    if h : bytes.length = 32 then some ⟨bytes, h⟩ else none
  else none

structure Target where
  method : Bytes
  path : Bytes
  pairs : List CanonicalRequest.Pair
  body : Bytes
  timestamp : Nat
  nonce : Bytes

def request (n : Network) (t : Target) : CanonicalRequest.Request :=
  ⟨n.bytes, t.method, t.path, t.pairs, t.body, t.timestamp, t.nonce⟩

def message (sha : Bytes → Bytes) (literal : String) (t : Target) :=
  (network literal).map fun n => CanonicalRequest.signed sha (request n t)

structure Headers where
  account : String
  publicKey : String
  signature : String
  timestamp : Bytes
  nonce : Bytes

def account (raw : List Char) := AccountHeader.encode ((decode raw).getD [])

def build (sha : Bytes → Bytes) (tool : RunTool) (literal secret pub : String)
    (t : Target) : Option Headers := do
  let msg ← message sha literal t
  let sig ← (SigningKeys.Projection.sign SignatureEncoding.codec tool
    "canonical account request signing" secret (some pub) msg).toOption
  if sig = SignatureEncoding.encode (List.replicate 64 0) then none else
  let raw := (pub.toList.drop 6).map Char.toLower
  let key ← decode raw
  return ⟨account raw, SignatureEncoding.encode key, sig, CanonicalRequest.decimal t.timestamp, t.nonce⟩

end Projection""")


if __name__ == "__main__":
    check(AUTH.read_text(), MODEL.read_text())
    print("Checked HTTP signer network, controller and public-key headers")
