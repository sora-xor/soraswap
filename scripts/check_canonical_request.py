#!/usr/bin/env python3
"""Check selected HTTP signing syntax and compare the target expression to Lean.

Parse source only. URL parsing, decoding, sorting, clock, nonce generation,
digest and signing primitives are still trusted. Never load a client file.
"""
from __future__ import annotations

import ast
from pathlib import Path
import re
from textwrap import dedent

from check_privacy import check_wire_guard

ROOT = Path(__file__).resolve().parents[1]
AUTH = ROOT / "scripts/iroha_canonical_request_auth.py"
CONSOLE = ROOT / "scripts/serve_contract_console.py"
LEAN = ROOT / "formal/SoraSwap/CanonicalRequest.lean"


class StripErrors(ast.NodeTransformer):
    def visit_Raise(self, node):
        # Preserve failure control flow, ignore diagnostic wording.
        return ast.Raise(exc=None, cause=None)


def function(module, name):
    matches = [f for f in module.body if isinstance(f, ast.FunctionDef) and f.name == name]
    if len(matches) != 1 or matches[0].decorator_list:
        raise ValueError(f"expected one undecorated {name}")
    return matches[0].body


def block(label, statements, expected):
    if list(map(ast.dump, statements)) != list(map(ast.dump, ast.parse(dedent(expected)).body)):
        raise ValueError(f"unrecognized {label} in canonical request path")


def assignment(module, name):
    return [n for n in module.body if isinstance(n, ast.Assign) and len(n.targets) == 1
            and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name]


def target_lean(statement):
    """Translate the ordered ASCII concatenation, including its separators."""
    if not (isinstance(statement, ast.Assign) and len(statement.targets) == 1
            and isinstance(statement.targets[0], ast.Name) and statement.targets[0].id == "target"):
        raise ValueError("expected signing target assignment")
    node = statement.value
    terms = []
    while isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        terms.append(node.right)
        node = node.left
    terms = [node, *reversed(terms)]
    if len(terms) != 11 or any(not isinstance(n, ast.Constant) or n.value != b"\n" for n in terms[1::2]):
        raise ValueError("unexpected HTTP signing separators")
    fields = {
        "normalized_method": "r.method",
        "parsed.path": "r.path",
        "query": "(query r.pairs)",
        "body_digest": "(hex digest)",
        "str(timestamp_ms)": "(decimal r.timestamp)",
        "nonce": "r.nonce",
    }
    encodings = {ast.dump(ast.parse(f"{name}.encode('ascii')", mode="eval").body): field
                 for name, field in fields.items()}
    values = [encodings.get(ast.dump(n)) for n in terms[::2]]
    if set(values) != set(fields.values()):
        raise ValueError("missing, repeated or unknown HTTP signing field")
    expr = values[0]
    for field in values[1:]:
        expr = f"(line {expr} {field})"
    return "def target (r : Request) (digest : Bytes) : Bytes := " + expr[1:-1]


def check(auth_source: str, console_source: str, lean: str):
    auth = StripErrors().visit(ast.parse(auth_source))
    console = ast.parse(console_source)
    check_wire_guard(console)
    StripErrors().visit(console)
    block("network literal", assignment(auth, "CANONICAL_NETWORK_ID_RE"), """
        CANONICAL_NETWORK_ID_RE = re.compile(r"^hash:([0-9A-F]{64})#([0-9A-F]{4})$")
    """)
    block("network conversion", function(auth, "canonical_network_id_bytes"), """
        match = CANONICAL_NETWORK_ID_RE.fullmatch(network_id if isinstance(network_id, str) else "")
        if match is None:
            raise
        body, checksum = match.groups()
        expected_checksum = f"{_iroha_literal_crc16('hash', body):04X}"
        if checksum != expected_checksum:
            raise
        return bytes.fromhex(body)
    """)
    block("query escaping", function(auth, "_canonical_form_encode"), """
        output: list[str] = []
        for byte in value.encode("utf-8"):
            if (ord("A") <= byte <= ord("Z") or ord("a") <= byte <= ord("z")
                    or ord("0") <= byte <= ord("9") or byte in b"*-._"):
                output.append(chr(byte))
            elif byte == ord(" "):
                output.append("+")
            else:
                output.append(f"%{byte:02X}")
        return "".join(output)
    """)
    block("query framing", function(auth, "canonical_request_query"), """
        if len(raw_query.encode("utf-8")) > 64 * 1024:
            raise
        pairs: list[tuple[str, str]] = []
        for sequence in raw_query.split("&"):
            if not sequence:
                continue
            raw_key, separator, raw_value = sequence.partition("=")
            pairs.append((_canonical_form_decode(raw_key), _canonical_form_decode(raw_value if separator else "")))
            if len(pairs) > 64:
                raise
        pairs.sort()
        return "&".join(f"{_canonical_form_encode(key)}={_canonical_form_encode(value)}" for key, value in pairs)
    """)
    message = function(auth, "canonical_account_request_message")
    block("request preimage inputs", message[:-2], """
        if (isinstance(timestamp_ms, bool) or not isinstance(timestamp_ms, int)
                or not 0 <= timestamp_ms <= 2**64 - 1):
            raise
        if (not nonce or len(nonce) > 256 or not nonce.isascii()
                or any(ord(char) < 0x21 or ord(char) > 0x7E for char in nonce)):
            raise
        normalized_method = method.upper()
        if not normalized_method or len(normalized_method) > 32 or not normalized_method.isascii():
            raise
        parsed = urllib.parse.urlsplit(request_url)
        if not parsed.path.startswith("/") or len(parsed.path.encode("utf-8")) > 64 * 1024:
            raise
        query = canonical_request_query(parsed.query)
        body_digest = hashlib.sha256(body).hexdigest()
    """)
    block("domain and network binding", message[-1:], r"""
        return b"iroha.app.request.network.v1\0" + canonical_network_id_bytes(network_id) + target
    """)
    projected = target_lean(message[-2])
    matches = re.findall(r"^-- BEGIN checked target\n(.*?)^-- END checked target$", lean, re.S | re.M)
    if len(matches) != 1 or matches[0].split() != projected.split():
        raise ValueError("canonical target order disagrees with Lean")
    block("request headers", function(ast.parse(auth_source), "build_account_request_headers"), """
        if timestamp_ms is None:
            timestamp_ms = time.time_ns() // 1_000_000
        if nonce is None:
            nonce = secrets.token_urlsafe(12)
        message = canonical_account_request_message(network_id, method, request_url, body, timestamp_ms, nonce)
        signature = sign_ed25519_message(private_key, public_key, message, context="canonical account request signing")
        if signature == base64.b64encode(bytes(64)).decode("ascii"):
            raise ValueError("canonical request signature must be nonzero")
        return {"X-Iroha-Account": canonical_ed25519_account_header(public_key),
                "X-Iroha-Public-Key": base64.b64encode(bytes.fromhex(raw_ed25519_public_key_hex(public_key))).decode("ascii"),
                "X-Iroha-Signature": signature, "X-Iroha-Timestamp-Ms": str(timestamp_ms), "X-Iroha-Nonce": nonce}
    """)
    block("authenticated routes", assignment(console, "CANONICAL_ACCOUNT_AUTH_PATHS"), """
        CANONICAL_ACCOUNT_AUTH_PATHS = frozenset({
            "/v1/contracts/view", "/v1/contracts/view/batch", "/v1/contracts/call/simulate", "/v1/contracts/call"})
    """)
    block("signer handoff", function(console, "canonical_account_request_headers"), """
        if not signer.can_authenticate_requests:
            raise
        assert signer.network_id is not None
        assert signer.private_key is not None
        assert signer.public_key is not None
        require_json_seed_free(signer, body)
        return build_account_request_headers(network_id=signer.network_id, private_key=signer.private_key,
            public_key=signer.public_key, method=method, request_url=request_url, body=body,
            timestamp_ms=timestamp_ms, nonce=nonce)
    """)
    proxy = function(console, "proxy_torii_request")
    # Stop at the opener. Response and redirect handling have independent checks.
    block("signed and transmitted request", proxy[:-1], r"""
        configured_origin = url_origin(torii_url, require_https=basic_auth is not None, require_root=True)
        parsed_path = urllib.parse.urlsplit(path)
        if (not path.startswith("/") or path.startswith("//") or parsed_path.scheme or parsed_path.netloc
                or parsed_path.query or parsed_path.fragment or "\\" in path):
            raise
        request_url = f"{torii_url.rstrip('/')}{path}"
        if url_origin(request_url, require_https=basic_auth is not None) != configured_origin:
            raise
        query_string = encoded_query(query)
        if query_string:
            request_url = f"{request_url}?{query_string}"
        encoded_payload = (json.dumps(payload, ensure_ascii=False, sort_keys=True,
                                     separators=(",", ":")).encode("utf-8") if payload is not None else None)
        require_seed_free(canonical_signer, request_url.encode("utf-8"))
        require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(request_url))
        require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(request_url.replace("+", " ")))
        require_seed_free(canonical_signer, accept.encode("utf-8"))
        if basic_auth:
            require_seed_free(canonical_signer, f"{basic_auth[0]}:{basic_auth[1]}".encode("utf-8"))
        for login in protected_logins(canonical_signer, basic_auth):
            require_basic_request_free(login, request_url, accept, encoded_payload)
        headers = {"Accept": accept}
        if payload is not None:
            headers["Content-Type"] = "application/json"
        canonical_headers: dict[str, str] = {}
        if path in CANONICAL_ACCOUNT_AUTH_PATHS:
            if method.upper() != "POST" or encoded_payload is None:
                raise
            if query_string:
                raise
            if canonical_signer is None:
                raise
            require_bound_payload_signer(canonical_signer, environment, payload)
            canonical_headers = canonical_account_request_headers(
                canonical_signer, method=method, request_url=request_url, body=encoded_payload)
            headers.update(canonical_headers)
        elif encoded_payload is not None:
            require_json_seed_free(canonical_signer, encoded_payload)
        request = urllib.request.Request(url=request_url, data=encoded_payload, method=method, headers=headers)
        if basic_auth:
            token = base64.b64encode(f"{basic_auth[0]}:{basic_auth[1]}".encode("utf-8")).decode("ascii")
            request.add_header("Authorization", f"Basic {token}")
        opener = urllib.request.build_opener(NoRedirectHandler())
    """)
    if not (isinstance(proxy[-1], ast.Try) and proxy[-1].body and
            isinstance(proxy[-1].body[0], ast.With) and len(proxy[-1].body[0].items) == 1 and
            ast.dump(proxy[-1].body[0].items[0].context_expr) ==
            ast.dump(ast.parse("opener.open(request, timeout=timeout)", mode="eval").body)):
        raise ValueError("unexpected console request transmission")


if __name__ == "__main__":
    check(*(path.read_text(encoding="utf-8") for path in (AUTH, CONSOLE, LEAN)))
    print("Checked canonical request target, signing inputs and console transport handoff")
