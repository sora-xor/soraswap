"""Review the two trader event routes, including the authenticated opener and byte filter.

Assume ordinary Python bindings and urllib semantics, correct selected signer,
URL parsing, codecs and ordered stream operations. No upstream is contacted.
"""
from __future__ import annotations

import ast
import json
import re
from string import Template

import check_client_echo as client
import check_response_tokens as response
from check_privacy import ROOT, OUTPUT, assigned, only

CONSOLE = response.CONSOLE
TRADER = ROOT / "scripts/serve_trader_ui.py"
MODEL = ROOT / "formal/SoraSwap/EventStream.lean"


def declaration(module, name):
    return only((n for n in module.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))
                 and n.name == name), name)


def reviewed(module, expected):
    definitions = set()
    for node in ast.parse(expected).body:
        actual = declaration(module, node.name)
        if ast.dump(actual) != ast.dump(node):
            raise ValueError(f"review event stream boundary in {node.name}")
        definitions.add(actual)
    return definitions


def project(trader: str, console: str) -> str:
    ui, upstream = ast.parse(trader), ast.parse(console)
    handler = declaration(ui, "TraderUiHandler")
    if not isinstance(handler, ast.ClassDef) or handler.decorator_list:
        raise ValueError("unexpected trader handler")
    binding = ast.parse("import serve_contract_console as contract_console").body[0]
    console_import = only((n for n in ui.body if ast.dump(n) == ast.dump(binding)), "console binding")

    client.check_escape_binding(ui)

    constants = {}
    for alias, name in (
        ("limit", "MAX_SSE_LINE_BYTES"),
        ("text_limit", "DEFAULT_SSE_QUERY_TEXT_CAP"),
        ("int_limit", "DEFAULT_READ_PROXY_LIMIT_CAP"),
        ("offset_limit", "DEFAULT_READ_PROXY_OFFSET_CAP"),
    ):
        value = ast.literal_eval(assigned(ui, name))
        if type(value) is not int or value <= 0:
            raise ValueError(f"unexpected event stream limit {name}")
        constants[alias] = value
    text_keys = ast.literal_eval(assigned(ui, "SSE_TEXT_QUERY_KEYS"))
    if not isinstance(text_keys, set) or not all(isinstance(key, str) for key in text_keys):
        raise ValueError("unexpected event stream query keys")
    opening = declaration(ui, "open_event_stream")
    guard = opening.body[0] if opening.body else None
    if not (isinstance(guard, ast.If) and isinstance(guard.test, ast.Compare)
            and len(guard.test.comparators) == 1):
        raise ValueError("unreviewed event stream path guard")
    paths = ast.literal_eval(guard.test.comparators[0])
    if paths != ("/v1/events/sse", "/v1/contracts/events/sse"):
        raise ValueError("unexpected event stream path or line limit")
    route = declaration(handler, "handle_torii_events_sse")
    failure = only((n for n in ast.walk(route) if isinstance(n, ast.Call)
                    and len(n.args) == 3 and ast.unparse(n.args[1]) == "HTTPStatus.BAD_GATEWAY"),
                   "event stream opening failure")
    payload = ast.literal_eval(failure.args[2])
    if not isinstance(payload, dict) or not isinstance(payload.get("error"), str):
        raise ValueError("expected constant error text")
    message = payload["error"]
    reviewed(upstream, ORIGINS)
    definitions = reviewed(ui, STREAM.replace("PATHS", repr(paths)))
    definitions.update(reviewed(handler, HANDLERS.replace("MESSAGE", repr(message))))
    definitions.add(handler)

    # Reject direct substitutions for the reviewed names outside these bodies.
    names = {n.name for n in definitions}
    names.update({"require_seed_free", "require_basic_free", "require_basic_request_free",
                  "protected_keys", "protected_logins", "contract_console", "NoRedirectHandler",
                  "url_origin", "_response_credential_tokens", "bytes", "tuple", "dict", "zip", "len",
                  "base64", "urllib"})
    names.update({"set", "event_restart_tails"})
    imports = set(console_import.names)
    imports.add(only((alias for stmt in ui.body if isinstance(stmt, ast.ImportFrom)
                      and stmt.module == "secure_client_config" and stmt.level == 0
                      for alias in stmt.names if alias.name == "event_restart_tails" and not alias.asname),
                     "event restart collector"))
    for module in ("base64", "urllib.parse", "urllib.request", "urllib.error"):
        imports.add(only((alias for stmt in ui.body if isinstance(stmt, ast.Import)
                          for alias in stmt.names if alias.name == module and not alias.asname), module))
    for n in ast.walk(ui):
        if n in imports or n in definitions:
            continue
        if isinstance(n, ast.alias):
            name = n.asname or n.name.split(".")[0]
        elif isinstance(n, ast.arg):
            name = n.arg
        elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef,
                            ast.ExceptHandler, ast.MatchAs, ast.MatchStar)):
            name = n.name
        elif isinstance(n, ast.MatchMapping):
            name = n.rest
        elif isinstance(n, ast.Attribute) and isinstance(n.ctx, (ast.Store, ast.Del)):
            while isinstance(n, ast.Attribute):
                n = n.value
            name = n.id if isinstance(n, ast.Name) else None
        else:
            continue
        if name in names or name == "*":
            raise ValueError("shadowed event stream guard")
    names.add("_decode_output_escapes")  # The decoder has its own binding check above.
    for module in (ui, upstream):
        for n in ast.walk(module):
            if isinstance(n, (ast.Name, ast.Attribute)) and isinstance(n.ctx, (ast.Store, ast.Del)):
                if (n.id if isinstance(n, ast.Name) else n.attr) in names:
                    raise ValueError("rebound event stream dependency")
    response.check(console, response.MODEL.read_text())
    privacy = OUTPUT.read_text()
    if any(privacy.count("\n" + guard + "\n") != 1 for guard in (
        'def denyScheme (requireHttps : Bool) (scheme : String) : Bool := (requireHttps && (scheme != "https"))',
        'def denyOrigin (upstream configured : String) : Bool := (upstream != configured)',
    )):
        raise ValueError("unexpected HTTPS or origin guard")
    return PROJECTION.substitute(**constants, text_keys=json.dumps(sorted(text_keys)),
                                 paths=json.dumps(paths), message=json.dumps(message))


ORIGINS = r'''def url_origin(value: str, *, require_https: bool = False, require_root: bool = False) -> str:
    if not value or any(char.isspace() for char in value) or "\\" in value:
        raise ValueError("Torii URL is invalid")
    try:
        parsed = urllib.parse.urlsplit(value)
        port = parsed.port
    except ValueError as exc:
        raise ValueError("Torii URL is invalid") from exc
    if parsed.scheme.lower() not in {"http", "https"} or not parsed.hostname:
        raise ValueError("Torii URL must be an absolute HTTP(S) URL")
    if require_https and parsed.scheme.lower() != "https":
        raise ValueError("Torii URL must use HTTPS")
    if parsed.username is not None or parsed.password is not None:
        raise ValueError("Torii URL must not contain userinfo")
    if parsed.query or parsed.fragment:
        raise ValueError("Torii URL must not contain a query or fragment")
    if require_root and parsed.path not in {"", "/"}:
        raise ValueError("Torii URL must identify the Torii root")
    host = parsed.hostname.lower().rstrip(".")
    host_literal = f"[{host}]" if ":" in host else host
    default_port = 443 if parsed.scheme.lower() == "https" else 80
    origin = f"{parsed.scheme.lower()}://{host_literal}"
    if port is not None and port != default_port:
        origin += f":{port}"
    return origin

class NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Return upstream redirects to the console without issuing a second request."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):  # type: ignore[no-untyped-def]
        return None'''


STREAM = r'''def _first_query_value(value: str | list[str] | tuple[str, ...] | None) -> str | None:
    if value is None:
        return None
    if isinstance(value, list | tuple):
        return str(value[0]) if value else None
    return str(value)

def _bounded_int_query_value(
    value: str | list[str] | tuple[str, ...] | None,
    *,
    default: int,
    minimum: int,
    maximum: int,
) -> str:
    raw = _first_query_value(value)
    try:
        parsed = int(raw) if raw not in (None, "") else default
    except (TypeError, ValueError):
        parsed = default
    parsed = max(minimum, min(maximum, parsed))
    return str(parsed)

def _bounded_text_query_value(
    value: str | list[str] | tuple[str, ...] | None,
    *,
    maximum_length: int,
) -> str | None:
    raw = _first_query_value(value)
    if raw in (None, ""):
        return None
    return str(raw)[:maximum_length]

def bounded_sse_proxy_query(query_params: dict[str, list[str]]) -> dict[str, str]:
    query: dict[str, str] = {}
    for key in sorted(SSE_TEXT_QUERY_KEYS):
        value = _bounded_text_query_value(
            query_params.get(key),
            maximum_length=DEFAULT_SSE_QUERY_TEXT_CAP,
        )
        if value:
            query[key] = value

    if "limit" in query_params:
        query["limit"] = _bounded_int_query_value(
            query_params.get("limit"),
            default=DEFAULT_READ_PROXY_LIMIT_CAP,
            minimum=1,
            maximum=DEFAULT_READ_PROXY_LIMIT_CAP,
        )
    if "from" in query_params:
        query["from"] = _bounded_int_query_value(
            query_params.get("from"),
            default=0,
            minimum=0,
            maximum=DEFAULT_READ_PROXY_OFFSET_CAP,
        )
    if "offset" in query_params:
        query["offset"] = _bounded_int_query_value(
            query_params.get("offset"),
            default=0,
            minimum=0,
            maximum=DEFAULT_READ_PROXY_OFFSET_CAP,
        )
    return query

def read_bounded_sse_line(upstream: Any) -> bytes:
    line = upstream.readline(MAX_SSE_LINE_BYTES + 1)
    if len(line) > MAX_SSE_LINE_BYTES:
        raise OSError(f"SSE upstream line exceeds {MAX_SSE_LINE_BYTES} byte limit")
    return line

def checked_sse_tail(tail: bytes, line: bytes, tokens: tuple[bytes, ...]) -> bytes:
    """Reject exact credential echoes, including matches crossing reads."""
    window = tail + line
    if any(token in window for token in tokens):
        raise OSError("SSE response suppressed")
    keep = max((len(token) for token in tokens), default=0)
    return window[-keep:] if keep else b""

def checked_event_seeds(
    signer: contract_console.SignerBinding, tails: tuple[bytes, ...], line: bytes,
) -> tuple[bytes, ...]:
    """Keep bounded history separately for each reading of the stream."""
    if not contract_console.protected_keys(signer):
        return tails
    decoded = _decode_output_escapes(line)
    table = bytes.maketrans(b"-_", b"+/")
    views = (line, decoded, line.translate(table, b" \t\n\v\f\r"),
             decoded.translate(table, b" \t\n\v\f\r"))
    windows = tuple(tail + view for tail, view in zip(tails[:4], views, strict=True))
    for window in dict.fromkeys(windows):
        contract_console.require_seed_free(signer, window)
    # A fresh decoder may start inside an escape on an earlier line.
    # Subsequent complete lines append exactly their normal compact view.
    # A crossing frame uses at most 44 compact bytes on either side.
    packed = views[3]
    restarts = event_restart_tails(line)
    for tail in tails[4:]:
        if packed:
            contract_console.require_seed_free(signer, tail + packed[:44])
        if len(packed) < 44:
            restarts.add((tail + packed)[-44:])
    if len(restarts) > 1024:
        raise ValueError("too many event stream continuations")
    extra = tuple(t for t in restarts if not windows[3].endswith(t))
    return tuple(window[-256:] for window in windows) + extra

def open_event_stream(
    torii_url: str, upstream_path: str, query: dict[str, str],
    signer: contract_console.SignerBinding,
) -> Any:
    if upstream_path not in PATHS:
        raise ValueError("invalid SSE path")
    authenticated = signer.basic_auth is not None
    origin = contract_console.url_origin(torii_url, require_https=authenticated, require_root=True)
    target = f"{torii_url.rstrip('/')}{upstream_path}"
    if contract_console.url_origin(target, require_https=authenticated) != origin:
        raise ValueError("invalid SSE origin")
    if query:
        target += "?" + urllib.parse.urlencode(query)
    contract_console.require_seed_free(signer, target.encode("utf-8"))
    contract_console.require_seed_free(signer, urllib.parse.unquote_to_bytes(target))
    contract_console.require_seed_free(signer, urllib.parse.unquote_to_bytes(target.replace("+", " ")))
    contract_console.require_seed_free(signer, b"text/event-stream")
    for login in contract_console.protected_logins(signer):
        contract_console.require_basic_request_free(login, target, "text/event-stream")
    request = urllib.request.Request(target, headers={"Accept": "text/event-stream"}, method="GET")
    if signer.basic_auth is not None:
        if not signer.torii_url or contract_console.url_origin(
            signer.torii_url, require_https=True, require_root=True
        ) != origin:
            raise ValueError("SSE credential origin mismatch")
        login, password = signer.basic_auth
        contract_console.require_seed_free(signer, f"{login}:{password}".encode("utf-8"))
        token = base64.b64encode(f"{login}:{password}".encode("utf-8")).decode("ascii")
        request.add_unredirected_header("Authorization", f"Basic {token}")
    opener = urllib.request.build_opener(contract_console.NoRedirectHandler())
    try:
        return opener.open(request, timeout=300)
    except urllib.error.HTTPError as exc:
        exc.close()
        raise'''


HANDLERS = r'''def handle_torii_events_sse(
    self, parsed: urllib.parse.ParseResult, upstream_path: str = "/v1/events/sse"
) -> None:
    try:
        query_params = contract_console.parse_bounded_query(parsed.query)
    except ValueError as exc:
        contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
        return
    environment = str((query_params.pop("environment", [""])[0]) or "").strip()

    try:
        _, signer, torii_url = self.resolve_proxy_environment(environment)
    except KeyError as exc:
        contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
        return
    except ValueError as exc:
        contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
        return

    try:
        logins = contract_console.protected_logins(signer)
        tokens = tuple(
            token.encode("utf-8")
            for login in logins
            for token in contract_console._response_credential_tokens(login, None)
        )
        upstream = open_event_stream(torii_url, upstream_path, bounded_sse_proxy_query(query_params), signer)
    except (OSError, ValueError, HTTPException):
        contract_console.json_response(
            self,
            HTTPStatus.BAD_GATEWAY,
            {"ok": False, "error": MESSAGE},
        )
        return

    try:
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", "text/event-stream; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Connection", "close")
        contract_console.send_browser_security_headers(self)
        self.end_headers()

        tail = decoded_tail = b""
        seed_tails = (b"",) * 4
        while True:
            line = read_bounded_sse_line(upstream)
            if not line:
                break
            tail = checked_sse_tail(tail, line, tokens)
            if tokens:
                decoded_tail = checked_sse_tail(decoded_tail, _decode_output_escapes(line), tokens)
            seed_tails = checked_event_seeds(signer, seed_tails, line)
            for login in logins:
                contract_console.require_basic_free(login, line)
            if self.wfile.write(line) != len(line):
                break
            self.wfile.flush()
            if not line.endswith(b"\n"):
                break
    except (OSError, ValueError, HTTPException):
        return
    finally:
        upstream.close()

def do_GET(self) -> None:  # noqa: N802
    parsed = urllib.parse.urlparse(self.path)
    if parsed.path == "/api/catalog":
        contract_console.json_response(self, HTTPStatus.OK, self.state.load_catalog())
        return
    if parsed.path.startswith("/api/assets/definitions/"):
        selector, selector_error = contract_console.normalize_asset_definition_selector(
            parsed.path.removeprefix("/api/assets/definitions/")
        )
        if selector_error:
            contract_console.json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": selector_error},
            )
            return
        encoded_selector = urllib.parse.quote(selector or "", safe="")
        self.handle_torii_read_proxy(
            parsed,
            f"/v1/assets/definitions/{encoded_selector}",
        )
        return
    if parsed.path == "/api/contracts/activity":
        self.handle_torii_read_proxy(parsed, "/v1/contracts/activity")
        return
    if parsed.path == "/api/contracts/events":
        self.handle_torii_read_proxy(parsed, "/v1/contracts/events")
        return
    if parsed.path == "/api/contracts/rollups/swaps/fills":
        self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/swaps/fills")
        return
    if parsed.path == "/api/contracts/rollups/swaps/candles":
        self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/swaps/candles")
        return
    if parsed.path == "/api/contracts/rollups/trader/activity":
        self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/trader/activity")
        return
    if parsed.path == "/api/contracts/rollups/trader/account":
        self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/trader/account")
        return
    if parsed.path == "/api/events/sse":
        self.handle_torii_events_sse(parsed)
        return
    if parsed.path == "/api/contracts/events/sse":
        self.handle_torii_events_sse(parsed, "/v1/contracts/events/sse")
        return
    if parsed.path == "/api/pipeline/transactions/status":
        self.handle_pipeline_transaction_status(parsed)
        return
    if parsed.path == "/api/status/blocks":
        self.handle_chain_height(parsed)
        return
    self.serve_static(parsed.path)'''


PROJECTION = Template('''namespace Projection

abbrev Bytes := List UInt8

def utf8 (s : String) : Bytes := s.toUTF8.data.toList

def secrets (c : Codecs) (auth : Auth) :=
  (tokens c auth [] .empty).map utf8

def width (ts : List Bytes) := (ts.map List.length).max?.getD 0

def suffix (n : Nat) (seen : Bytes) := seen.drop (seen.length - n)

def checked (ts : List Bytes) (tail line : Bytes) : Option Bytes :=
  let window := tail ++ line
  if ts.any (fun t => decide (List.IsInfix t window)) then none
  else some (suffix (width ts) window)

def lineLimit : Nat := $limit

def emit (ts : List Bytes) (tail : Bytes) : List Bytes → Bytes
  | [] => []
  | line :: more =>
    if line.length > lineLimit || line.isEmpty then []
    else match checked ts tail line with
      | none => []
      | some next => line ++ emit ts next more

def relay (ts : List Bytes) (tail plain : Bytes) : List Bytes → Bytes
  | [] => []
  | line :: more =>
    if line.length > lineLimit || line.isEmpty then []
    else match checked ts tail line, checked ts plain (OutputEscapes.decode line) with
      | some next, some decoded =>
        line ++ if line.getLast? = some 10 then relay ts next decoded more else []
      | _, _ => []

open Privacy.Source

def paths := $paths

structure Endpoint where
  valid : Bool
  scheme : String
  origin : String

structure Route where
  path : String
  deployment : Endpoint
  target : Endpoint
  signer : Option Endpoint

def authorized (r : Route) (auth : Auth) :=
  paths.contains r.path && r.deployment.valid && r.target.valid &&
  !denyScheme auth.isSome r.deployment.scheme && !denyScheme auth.isSome r.target.scheme &&
  !denyOrigin r.target.origin r.deployment.origin &&
  match auth with
  | none => true
  | some _ => match r.signer with
    | none => false
    | some s => s.valid && !denyScheme true s.scheme && !denyOrigin s.origin r.deployment.origin

def outgoing (c : Codecs) (r : Route) (auth : Auth) :=
  if authorized r auth then
    let header := auth.map (fun p => "Basic " ++ c.base64 (p.1 ++ ":" ++ p.2))
    [(r.target.origin, r.path, header)]
  else []

abbrev Params := String → Option (List String)

def textKeys := $text_keys
def queryKeys := textKeys ++ ["limit", "from", "offset"]

def field (parse : String → Option Int) (key raw : String) : Option String :=
  if key ∈ textKeys then
    if raw = "" then none else some (String.ofList (raw.toList.take $text_limit))
  else
    let (lo, hi, fallback) := if key = "limit" then ((1 : Int), $int_limit, $int_limit) else (0, $offset_limit, 0)
    let parsed := if raw = "" then fallback else (parse raw).getD fallback
    some (toString (max lo (min hi parsed)))

def query (parse : String → Option Int) (params : Params) :=
  (queryKeys.map fun k =>
    ((params k).map List.head?).bind (fun first =>
      (field parse k (first.getD "")).map (fun value => (k, value)))).filterMap id

def requests (c : Codecs) (r : Route) (auth : Auth)
    (parse : String → Option Int) (params : Params) :=
  (outgoing c r auth).map fun req => (req, query parse params)

inductive OpenResult where
  | error (detail : String)
  | stream (chunks : List Bytes)

inductive Reply where
  | badGateway (message : String)
  | stream (body : Bytes)

def failure := Reply.badGateway $message

def expose (c : Codecs) (r : Route) (auth : Auth) (result : OpenResult) : Reply :=
  if authorized r auth then
    match result with
    | .error _ => failure
    | .stream chunks => .stream (relay (secrets c auth) [] [] chunks)
  else failure

end Projection''')


def check(trader: str, console: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if lean.count("namespace Projection") != 1 or "\n" + project(trader, console) + "\n" not in lean:
        raise ValueError("review the trader SSE projection against EventStream.lean")


if __name__ == "__main__":
    check(TRADER.read_text(), CONSOLE.read_text(), MODEL.read_text())
    print("Trader event stream credentials, destination, errors and chunk filter match the Lean projection")
