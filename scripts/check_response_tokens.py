"""Check the console's selected request-token and upstream reply release paths.

Only read Python and Lean sources. This is a fail-closed check for the reviewed
AST shapes, not a general Python translation or a proof about the codecs.
"""
from __future__ import annotations

import ast
import json
import re
from textwrap import dedent

import check_client_echo as client
from check_privacy import ROOT, OUTPUT, assigned, check_wire_guard, function, only

CONSOLE = ROOT / "scripts/serve_contract_console.py"
MODEL = ROOT / "formal/SoraSwap/ResponseTokens.lean"
DECODED = MODEL.with_name("DecodedReply.lean")


def check_decoded(model: str) -> None:
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    for section in DECODED_TERMS.split("\n\n"):
        if lean.count("\n" + section + "\n\n") != 1:
            raise ValueError(f"review {section.split()[1]} in DecodedReply.lean")


def check(source: str, model: str):
    check_decoded(DECODED.read_text())
    module = ast.parse(source)
    check_wire_guard(module)
    client.check_escape_binding(module)

    def top(name):
        fn = function(module, name)
        if fn not in module.body or fn.decorator_list:
            raise ValueError(f"unreviewed console function {name}")
        return fn

    def match(nodes, expected, label):
        if list(map(ast.dump, nodes)) != list(map(ast.dump, ast.parse(dedent(expected)).body)):
            raise ValueError(f"unreviewed response credential handling in {label}")

    # The policy is also generated and checked by check_privacy.py.
    for py_name, lean_name in (("SENSITIVE_REQUEST_KEYS", "requestKeys"),
                               ("LARGE_SIGNING_REQUEST_KEYS", "largeKeys")):
        keys = ast.literal_eval(assigned(module, py_name))
        policy = f"def {lean_name} : List String :=\n  " + json.dumps(sorted(keys))
        if not isinstance(keys, set) or OUTPUT.read_text().count(policy) != 1:
            raise ValueError(f"review {lean_name} in PrivacySource.lean")
    match(top("_normalized_request_key").body,
          'return re.sub(r"[^a-z0-9]", "", str(key).lower())', "key normalization")
    match(top("sensitive_request_key").body,
          "return _normalized_request_key(key) in SENSITIVE_REQUEST_KEYS", "key policy")

    fn = top("_response_credential_tokens")
    header_loop = only((n for n in ast.walk(fn) if isinstance(n, ast.For)
                        and isinstance(n.target, ast.Name) and n.target.id == "header"), "header loop")
    names = ast.literal_eval(header_loop.iter)
    if not isinstance(names, tuple) or not all(isinstance(x, str) for x in names):
        raise ValueError("expected a literal header tuple")

    # Project the precise header names, Basic seeds and single-pass codec
    # selections, and pin the visitor and accumulator around those expressions.
    def select(node, choices):
        return only((term for expr, term in choices.items()
                     if ast.dump(node) == ast.dump(ast.parse(expr, mode="eval").body)), "reviewed encoding")

    basic = only((n for n in ast.walk(fn) if isinstance(n, ast.Call)
                  and ast.unparse(n.func) == "tokens.update"), "Basic seeds")
    if len(basic.args) != 1 or not isinstance(basic.args[0], ast.Set):
        raise ValueError("expected Basic seed set")
    seed_terms = [select(x, {"password": "password", "joined": "joined", "encoded": "encoded",
                             'f"Basic {encoded}"': '"Basic " ++ encoded'}) for x in basic.args[0].elts]
    calls = [s for s in ast.walk(fn) if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
             and ast.unparse(s.value.func) == "encoded_tokens.add"]
    forms = ["s"] + [select(s.value, {
        'encoded_tokens.add(json.dumps(token, ensure_ascii=True)[1:-1])': "c.jsonEscape s",
        'encoded_tokens.add(urllib.parse.quote(token, safe=""))': "c.urlQuote s",
        'encoded_tokens.add(base64.b64encode(token.encode("utf-8")).decode("ascii"))': "c.base64 s",
    }) for s in calls]
    additions = "\n        ".join(map(ast.unparse, calls))
    match([fn], '''
def _response_credential_tokens(basic_auth: tuple[str, str] | None,
        request_payload: dict[str, Any] | None,
        canonical_headers: dict[str, str] | None = None) -> set[str]:
    """Return exact secret encodings that an upstream response must never echo."""
    tokens: set[str] = set()
    if basic_auth is not None:
        login, password = basic_auth
        joined = f"{login}:{password}"
        encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
        tokens.update(BASIC)
    if canonical_headers is not None:
        for header in HEADERS:
            value = canonical_headers.get(header)
            if value:
                tokens.add(value)
    if request_payload is not None:
        for key, value in request_payload.items():
            if _normalized_request_key(key) in LARGE_SIGNING_REQUEST_KEYS and isinstance(value, str) and value:
                tokens.add(value)

    def visit(value: Any, *, sensitive: bool = False) -> None:
        if isinstance(value, dict):
            for key, entry in value.items():
                visit(entry, sensitive=sensitive or sensitive_request_key(str(key)))
        elif isinstance(value, list):
            for entry in value:
                visit(entry, sensitive=sensitive)
        elif sensitive and isinstance(value, str) and value:
            tokens.add(value)

    visit(request_payload)
    encoded_tokens = set(tokens)
    for token in tokens:
        ENCODE
    return {token for token in encoded_tokens if token}
'''.replace("BASIC", ast.unparse(basic.args[0])).replace("HEADERS", repr(names))
        .replace("ENCODE", additions), fn.name)
    # Both proxy paths scan the same immutable text that feeds the JSON
    # decoder and public status fields. Key strings are observable too.
    match([top("read_limited_text")], '''
def read_limited_text(response: Any, max_bytes: int = MAX_UPSTREAM_RESPONSE_BYTES) -> str:
    body = response.read(max_bytes + 1)
    if len(body) > max_bytes:
        raise OSError(f"upstream response exceeds {max_bytes} byte limit")
    return body.decode("utf-8", errors="replace")
''', "read_limited_text")
    match([top("_credential_scan_tree")], r'''
def _credential_scan_tree(response_text: str) -> Any:
    """Keep every decoded object key and value, including overwritten entries."""
    try:
        return json.loads(
            response_text,
            object_pairs_hook=lambda pairs: [item for pair in pairs for item in pair],
        )
    except json.JSONDecodeError:
        # Non-JSON replies still go through the raw-text checks.
        return None
    except (RecursionError, ValueError):
        raise OSError("upstream JSON exceeds credential scan limits") from None
''', "_credential_scan_tree")
    match([top("_decoded_credential_echo")], r'''
def _decoded_credential_echo(decoded: Any, tokens: set[str]) -> bool:
    pending = [decoded]
    while pending:
        current = pending.pop()
        if isinstance(current, dict):
            for key, value in current.items():
                pending.append(value)
                pending.append(key)
        elif isinstance(current, list):
            pending.extend(current)
        elif isinstance(current, str) and any(token in current for token in tokens):
            return True
    return False
''', "_decoded_credential_echo")
    match([top("require_basic_free")], r'''
def require_basic_free(basic_auth: tuple[str, str], raw: bytes) -> None:
    """Reject Basic credentials visible in any contiguous fragment of a field."""
    if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:
        raise OSError("upstream response could not be scanned")
    login, password = basic_auth
    try:
        assert_output_has_no_credentials(
            raw,
            {"account": {}, "basic_auth": {"web_login": login, "password": password}},
            secret_files=[],
            protect_prefixes=True,
        )
    except (ConfigError, ValueError):
        raise OSError("upstream response contained credential material and was suppressed") from None
''', "require_basic_free")
    match([top("require_json_basic_free")], r'''
def require_json_basic_free(basic_auth: tuple[str, str], encoded_payload: bytes) -> None:
    """Check Basic credentials in serialized JSON and the strings exposed by decoding."""
    require_basic_free(basic_auth, encoded_payload)
    if b"\\" in encoded_payload:
        require_basic_free(basic_auth, _decode_output_escapes(encoded_payload))
''', "require_json_basic_free")
    match([top("require_basic_request_free")], r'''
def require_basic_request_free(
    basic_auth: tuple[str, str],
    request_url: str = "",
    accept: str = "",
    encoded_payload: bytes | None = None,
) -> None:
    """Keep Basic credentials confined to the Authorization header."""
    try:
        if request_url:
            require_basic_free(basic_auth, request_url.encode("utf-8"))
            require_basic_free(basic_auth, urllib.parse.unquote_to_bytes(request_url))
            require_basic_free(basic_auth, urllib.parse.unquote_to_bytes(request_url.replace("+", " ")))
        if accept:
            require_basic_free(basic_auth, accept.encode("utf-8"))
        if encoded_payload is not None:
            require_json_basic_free(basic_auth, encoded_payload)
    except (OSError, UnicodeEncodeError):
        raise ValueError("Basic credentials are not allowed in Torii request fields") from None
''', "require_basic_request_free")
    match([top("reject_upstream_credential_echo")], r'''
def reject_upstream_credential_echo(
    response_text: str,
    *,
    basic_auth: tuple[str, str] | None,
    request_payload: dict[str, Any] | None,
    canonical_headers: dict[str, str] | None = None,
    content_type: str | None = None,
    signer: SignerBinding | None = None,
) -> None:
    try:
        require_json_seed_free(signer, response_text.encode("utf-8"))
        require_seed_free(signer, (content_type or "").encode("utf-8"))
    except UnicodeEncodeError:
        raise OSError("upstream response could not be scanned") from None
    tokens = _response_credential_tokens(basic_auth, request_payload, canonical_headers)
    logins = protected_logins(signer, basic_auth)
    for login in logins:
        if login != basic_auth:
            tokens.update(_response_credential_tokens(login, None))
    for token in tokens:
        if token in response_text or token in (content_type or ""):
            raise OSError("upstream response contained credential material and was suppressed")
    # JSON escapes can conceal a token until build_proxy_result decodes the text.
    if tokens and _decoded_credential_echo(_credential_scan_tree(response_text), tokens):
        raise OSError("upstream response contained credential material and was suppressed")
    # Check diagnostics, incomplete JSON and MIME parameters as separate
    # byte strings. Do not join independent response fields.
    if tokens:
        for text in (response_text, content_type or ""):
            try:
                decoded = _decode_output_escapes(text.encode("utf-8"))
                if any(token.encode("utf-8") in decoded for token in tokens):
                    raise OSError("upstream response contained credential material and was suppressed")
            except UnicodeEncodeError:
                raise OSError("upstream response could not be scanned") from None
    for login in logins:
        require_json_basic_free(login, response_text.encode("utf-8"))
        require_basic_free(login, (content_type or "").encode("utf-8"))
''', "reject_upstream_credential_echo")
    match([top("decode_json_maybe")], r'''
def decode_json_maybe(response_text: str) -> Any:
    if not response_text:
        return None
    try:
        parsed = json.loads(response_text)
    except (json.JSONDecodeError, RecursionError):
        return None
    if json_depth_exceeds(parsed, MAX_BROWSER_JSON_DEPTH):
        return None
    return parsed
''', "decode_json_maybe")
    match([top("json_depth_exceeds")], r'''
def json_depth_exceeds(value: Any, max_depth: int) -> bool:
    stack: list[tuple[Any, int]] = [(value, 1)]
    while stack:
        current, depth = stack.pop()
        if depth > max_depth:
            return True
        if isinstance(current, dict):
            stack.extend((entry, depth + 1) for entry in current.values())
        elif isinstance(current, list):
            stack.extend((entry, depth + 1) for entry in current)
    return False
''', "json_depth_exceeds")
    # Public request values must use the same escaping in the echo scan
    # below and in the browser response.
    match(top("json_response").body, r'''
encoded = json.dumps(payload, indent=2, sort_keys=False).encode("utf-8")
try:
    for profile in handler.state.signers.values():
        require_json_seed_free(profile, encoded)
        for login in protected_logins(profile):
            require_json_basic_free(login, encoded)
except (OSError, ValueError):
    # No partial JSON or diagnostic from the rejected body may be sent.
    status, encoded = HTTPStatus.BAD_GATEWAY, b""
handler.send_response(status)
handler.send_header("Content-Type", "application/json; charset=utf-8")
handler.send_header("Content-Length", str(len(encoded)))
handler.send_header("Cache-Control", "no-store")
send_browser_security_headers(handler)
handler.end_headers()
handler.wfile.write(encoded)
''', "browser JSON delivery")
    match([top("build_proxy_result")], r'''
def build_proxy_result(
    *,
    environment: str,
    torii_url: str,
    signer: SignerBinding,
    mode: str,
    path: str,
    query: dict[str, Any] | None,
    request_payload: dict[str, Any] | None,
    upstream_status: int,
    upstream_content_type: str | None,
    response_text: str,
) -> dict[str, Any]:
    response_json = decode_json_maybe(response_text)
    result: dict[str, Any] = {
        "ok": 200 <= upstream_status < 300,
        "environment": environment,
        "torii_url": torii_url,
        "mode": mode,
        "path": path,
        "query": query,
        "request": redact_request_payload(request_payload),
        "upstream_status": upstream_status,
        "upstream_content_type": upstream_content_type,
        "response_json": response_json,
        "response_text": response_text,
        "signer": signer_snapshot(signer),
    }
    if protected_keys(signer) or protected_logins(signer):
        # Queries may include fields omitted from the forwarded URL. Use
        # the browser's JSON escaping for the visible request fields.
        try:
            echo = json.dumps(
                (environment, mode, torii_url, path, query, result["request"]),
                indent=2, sort_keys=False,
            ).encode("utf-8")
            require_json_seed_free(signer, echo)
            for login in protected_logins(signer):
                require_basic_request_free(
                    login, f"{torii_url.rstrip('/')}{path}", encoded_payload=echo)
        except (TypeError, ValueError, RecursionError):
            raise ConnectionError("Torii request failed.") from None
    error_code = extract_error_code(response_json, response_text)
    if error_code:
        result["error_code"] = error_code
    tx_hash_hex = extract_tx_hash_hex(response_json)
    if tx_hash_hex:
        result["tx_hash_hex"] = tx_hash_hex
    submitted = extract_submitted_flag(response_json)
    if submitted is not None:
        result["submitted"] = submitted
    status_kind = extract_status_kind(response_json)
    if status_kind:
        result["status_kind"] = status_kind
    return result
''', "build_proxy_result")
    match([top("extract_error_code")], r'''
def extract_error_code(response_json: Any, response_text: str) -> str | None:
    if isinstance(response_json, dict):
        for key in ("code", "error_code"):
            value = response_json.get(key)
            if isinstance(value, str) and value.strip():
                return value.strip()
        error_value = response_json.get("error")
        if isinstance(error_value, dict):
            for key in ("code", "error_code"):
                value = error_value.get(key)
                if isinstance(value, str) and value.strip():
                    return value.strip()

    match = re.search(r"\b[a-z0-9]+(?:_[a-z0-9]+)+\b", response_text)
    if match:
        return match.group(0)
    return None
''', "extract_error_code")
    match([top("extract_tx_hash_hex")], r'''
def extract_tx_hash_hex(response_json: Any) -> str | None:
    if not isinstance(response_json, dict):
        return None
    tx_hash_hex = response_json.get("tx_hash_hex")
    if isinstance(tx_hash_hex, str) and tx_hash_hex.strip():
        return tx_hash_hex.strip()
    return None
''', "extract_tx_hash_hex")
    match([top("extract_submitted_flag")], r'''
def extract_submitted_flag(response_json: Any) -> bool | None:
    if not isinstance(response_json, dict):
        return None
    submitted = response_json.get("submitted")
    if isinstance(submitted, bool):
        return submitted
    return None
''', "extract_submitted_flag")
    match([top("extract_status_kind")], r'''
def extract_status_kind(response_json: Any) -> str | None:
    if not isinstance(response_json, dict):
        return None
    status = response_json.get("status")
    if isinstance(status, dict):
        kind = status.get("kind")
        if isinstance(kind, str) and kind.strip():
            return kind.strip()
    return None
''', "extract_status_kind")

    # Match both body return sites including their actual arguments. Bind
    # these to the same payload and headers used to construct the request.
    proxy = top("proxy_torii_request")
    payload = assigned(proxy, "encoded_payload")
    start = only((i for i, s in enumerate(proxy.body) if isinstance(s, ast.Assign)
                  and payload is s.value), "payload serialization")
    if sum(isinstance(n, ast.Return) for n in ast.walk(proxy)) != 2:
        raise ValueError("unreviewed proxy body return")
    match(proxy.body[start:], '''
encoded_payload = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8") if payload is not None else None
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
        raise ValueError("canonical account-authenticated Torii routes require a JSON POST body")
    if query_string:
        raise ValueError("canonical account-authenticated Torii routes do not accept query parameters")
    if canonical_signer is None:
        raise ValueError(f"canonical account request authentication is required for upstream route {path}")
    require_bound_payload_signer(canonical_signer, environment, payload)
    canonical_headers = canonical_account_request_headers(canonical_signer, method=method,
        request_url=request_url, body=encoded_payload)
    headers.update(canonical_headers)
elif encoded_payload is not None:
    require_json_seed_free(canonical_signer, encoded_payload)
request = urllib.request.Request(url=request_url, data=encoded_payload, method=method, headers=headers)
if basic_auth:
    token = base64.b64encode(f"{basic_auth[0]}:{basic_auth[1]}".encode("utf-8")).decode("ascii")
    request.add_header("Authorization", f"Basic {token}")
opener = urllib.request.build_opener(NoRedirectHandler())
try:
    with opener.open(request, timeout=timeout) as response:
        reject_incomplete_fanout_response(response.status, response.headers)
        body = read_limited_text(response)
        content_type = response.headers.get("Content-Type")
        reject_upstream_credential_echo(body, basic_auth=basic_auth, request_payload=payload,
            canonical_headers=canonical_headers, content_type=content_type, signer=canonical_signer)
        return response.status, body, content_type
except urllib.error.HTTPError as exc:
    try:
        body = read_limited_text(exc)
        content_type = exc.headers.get("Content-Type")
        reject_upstream_credential_echo(body, basic_auth=basic_auth, request_payload=payload,
            canonical_headers=canonical_headers, content_type=content_type, signer=canonical_signer)
        return exc.code, body, content_type
    finally:
        exc.close()
''', proxy.name)

    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    for section in ('''def visit (sensitive : Bool) : Tree → List String
  | .text s => if sensitive && !s.isEmpty then [s] else []
  | .entry key _ child rest =>
    visit (sensitive || requestKeys.contains key) child ++ visit sensitive rest
  | _ => []''', '''def signingSeeds : Tree → List String
  | .entry key _ value rest =>
    let chosen := match value with
      | .text s => if largeKeys.contains key && !s.isEmpty then [s] else []
      | _ => []
    chosen ++ signingSeeds rest
  | _ => []''', f'''def headerNames : List String := {json.dumps(names)}

def basicSeeds (c : Codecs) : Auth → List String
  | none => []
  | some (login, password) =>
    let joined := login ++ ":" ++ password
    let encoded := c.base64 joined
    [{", ".join(seed_terms)}]

def headerSeeds (hs : Headers) :=
  (headerNames.filterMap (fun key => hs.lookup key)).filter (fun s => !s.isEmpty)

def seeds (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) :=
  basicSeeds c auth ++ headerSeeds hs ++ (signingSeeds payload ++ visit false payload)''',
                    f'''def forms (c : Codecs) (s : String) :=
  [{", ".join(forms)}]

def tokens (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) :=
  ((seeds c auth hs payload).flatMap (forms c)).filter (fun s => !s.isEmpty)

def suppressed (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree) (body : String) :=
  (tokens c auth hs payload).any fun s => decide (List.IsInfix s.toList body.toList)

def suppressedReply (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) :=
  suppressed c auth hs payload body || suppressed c auth hs payload (contentType.getD "")'''):
        if lean.count("\n" + section + "\n\n") != 1:
            raise ValueError(f"review {section.split()[1]} in ResponseTokens.lean")


DECODED_TERMS = '''inductive Json where
  | other
  | text (s : String)
  | field (key : String) (value rest : Json)
  | item (value rest : Json)
  deriving DecidableEq, Repr

def strings : Json → List String
  | .other => []
  | .text s => [s]
  | .field key value rest => key :: (strings value ++ strings rest)
  | .item value rest => strings value ++ strings rest

def pairTree : Json → Json
  | .other => .other
  | .text s => .text s
  | .field key value rest => .item (.text key) (.item (pairTree value) (pairTree rest))
  | .item value rest => .item (pairTree value) (pairTree rest)

def assign (key : String) (value : Json) : Json → Json
  | .field k old rest =>
    if key = k then .field k value rest else .field k old (assign key value rest)
  | _ => .field key value .other

def accumulate : Json → Json → Json
  | .other, acc => acc
  | .text s, _ => .text s
  | .field key value rest, acc => accumulate rest (assign key (accumulate value .other) acc)
  | .item value rest, _ => .item (accumulate value .other) (accumulate rest .other)

def collapse (j : Json) := accumulate j .other

def blocked (c : Codecs) (auth : Auth) (hs : Headers) (payload : Tree)
    (body : String) (contentType : Option String) (decoded : Json) :=
  suppressedReply c auth hs payload body contentType ||
    (strings decoded).any (suppressed c auth hs payload)

def push : Json → List Json → List Json
  | .other, pending => pending
  | .text s, pending => .text s :: pending
  | .field key value rest, pending => push rest (.text key :: value :: pending)
  | .item value rest, pending => push rest (value :: pending)

def scan (hit : String → Bool) : Nat → List Json → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | n+1, .other :: pending => scan hit n pending
  | n+1, .text s :: pending => if hit s then some true else scan hit n pending
  | n+1, .field key value rest :: pending => scan hit n (push rest (.text key :: value :: pending))
  | n+1, .item value rest :: pending => scan hit n (push rest (value :: pending))

def VisibleText (body : String) (contentType : Option String) (decoded : Json) (s : String) :=
  s = body ∨ s = contentType.getD "" ∨ Occurs s decoded

abbrev Contains (s token : String) := List.IsInfix token.toList s.toList

def hit (ts : List String) (s : String) :=
  ts.any fun token => decide (Contains s token)

def gate (ts : List String) (body : String) (contentType : Option String)
    (decoded : Json) : Option Bool :=
  if ts.any (fun token => decide (Contains body token) ||
      decide (Contains (contentType.getD "") token)) then some true
  else if ts.isEmpty then some false
  else scan (hit ts) (weight decoded) [decoded]

def rawBytes (text : String) := text.toUTF8.data.toList

def escapedHit (ts : List String) (text : String) :=
  let decoded := OutputEscapes.decode (rawBytes text)
  ts.any fun token => decide (List.IsInfix (rawBytes token) decoded)

def wireGate (ts : List String) (body : String) (contentType : Option String)
    (decoded : Json) : Option Bool := do
  let prior ← gate ts body contentType decoded
  return prior || escapedHit ts body || escapedHit ts (contentType.getD "")

def lookup (key : String) : Json → Option Json
  | .field k value rest => if key = k then some value else lookup key rest
  | _ => none

def select (j : Json) : List String → Option Json
  | [] => some j
  | k :: ks => (lookup k j).bind fun child => select child ks

def trim (space : Char → Bool) (s : String) : String :=
  String.ofList (((s.toList.dropWhile space).reverse.dropWhile space).reverse)

def nonblank (space : Char → Bool) (j : Json) (path : List String) : Option String := do
  let .text s ← select j path | none
  let v := trim space s
  if v.isEmpty then none else some v

def errorPaths : List (List String) :=
  [["code"], ["error_code"], ["error","code"], ["error","error_code"]]

def errorCode (space : Char → Bool) (j : Json) (matched : Option String) :=
  (errorPaths.findSome? (nonblank space j)).or matched

def selected (space : Char → Bool) (j : Json) (matched : Option String) :=
  [errorCode space j matched,
   nonblank space j ["tx_hash_hex"],
   nonblank space j ["status","kind"]].filterMap id'''


if __name__ == "__main__":
    check(CONSOLE.read_text(), MODEL.read_text())
    print("Credential and signing field selection, parsed JSON and raw and unescaped replies match the Lean projection")
