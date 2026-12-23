"""Offline tests of the real trader SSE handler and the Lean byte-stream guard."""
import base64
import io
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch
import urllib.error
import urllib.parse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_event_stream as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

HOST = "https://events.invalid"
AUTH = ("sample-user", 'fixture/"雪+%')
ROUTES = ("/events/sse", "/contracts/events/sse")


def signer(url=HOST, auth=AUTH):
    return console.SignerBinding("sandbox", None, None, url, None, None, None, auth, [])


def b64(s):
    return base64.b64encode(s.encode("utf-8")).decode("ascii")


def variants(s):
    return s, json.dumps(s, ensure_ascii=True)[1:-1], urllib.parse.quote(s, safe=""), b64(s)


def seeds(auth=AUTH):
    joined = ":".join(auth)
    return auth[1], joined, b64(joined), "Basic " + b64(joined)


def handler(route, binding, query, writer=None):
    """Give both SSE paths a synthetic signer, request and in-memory response."""
    h = object.__new__(trader.TraderUiHandler)
    h.server = Mock(state=trader.TraderUiState(ROOT, {"sandbox": binding}))
    h.resolve_proxy_environment = lambda environment: ({}, binding, HOST)
    h.path = "/api" + route + "?environment=sandbox&" + query
    h.send_response, h.send_header, h.end_headers = Mock(), Mock(), Mock()
    h.wfile = writer if writer is not None else io.BytesIO()
    return h


def intercept(raw, route=ROUTES[0], auth=AUTH, *, fault=None, writer=None, binding=None):
    """Execute do_GET with synthetic environment, captured headers and fake upstream."""
    h = handler(route, binding or signer(auth=auth), "authority=public&other=ignored", writer)
    opener = Mock()
    opener.open.return_value = raw
    opener.open.side_effect = fault
    with patch.object(trader.urllib.request, "build_opener", return_value=opener) as make:
        h.do_GET()
    no_redirect, = make.call_args.args
    assert isinstance(no_redirect, console.NoRedirectHandler)
    assert no_redirect.redirect_request(None, None, 302, "", {}, "https://else.invalid") is None
    opener.open.assert_called_once()
    request, = opener.open.call_args.args
    return h, request


def examples(forms):
    clean = b"data: public\n"
    yield []
    yield [clean, b"", clean]
    yield [clean, b"\xff\x00\n", b"\n"]
    for token in sorted(forms):
        yield [clean, b"prefix" + token + b"suffix", clean]
        yield [clean, *(bytes([x]) for x in token), clean]
        yield [token[:-1] + b"X", clean, token[1:]]
        yield [clean, *[token[i:i+3] for i in range(0, len(token), 3)], clean]
    rng = random.Random(722)
    for i in range(60):
        body = rng.randbytes(i)
        if i % 2:
            body += rng.choice(sorted(forms)) + clean
        lines = []
        while body:
            n = rng.randint(1, 9)
            lines.append(body[:n])
            body = body[n:]
        yield lines


def evaluate_bytes(program):
    build_lean_modules("SoraSwap.EventStream")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", text=True, input=program, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1400] + result.stderr)
    return [bytes(row) for row in json.loads(result.stdout)]


def evaluate(rows):
    # Supply finite tables of the codecs applied to the independent seed set.
    quote = lambda s: json.dumps(s, ensure_ascii=False)
    entries = ",\n".join("(" + ", ".join(map(quote, variants(s))) + ")" for s in seeds())
    lines = json.dumps([[list(chunk) for chunk in chunks] for chunks in rows], separators=(",", ":"))
    program = f"""import Lean
import SoraSwap.EventStream
open Lean SoraSwap.EventStream.Projection SoraSwap.ResponseTokens
def table : List (String × String × String × String) := [{entries}]
def lookup (s : String) := (table.lookup s).getD ("missing", "missing", "missing")
def codec : Codecs := ⟨fun s => (lookup s).1, fun s => (lookup s).2.1, fun s => (lookup s).2.2⟩
def auth : Auth := some ({quote(AUTH[0])}, {quote(AUTH[1])})
def rows : Except String (List (List (List Nat))) := Json.parse "{lines}" >>= fromJson?
def outputs : Except String (List (List Nat)) := do
  let inputs ← rows
  let ts := secrets codec auth
  return inputs.map (fun (row : List (List Nat)) => (emit ts [] (row.map (fun l => l.map UInt8.ofNat))).map UInt8.toNat)
#eval IO.println (toJson (outputs.toOption.getD [])).compress
"""
    return evaluate_bytes(program)


def evaluate_relay(cases):
    # Construct token bytes independently of the handler's selection and decoder.
    rows = []
    for _, auth, chunks, _ in cases:
        tokens = sorted({t.encode() for s in seeds(auth) for t in variants(s)}) if auth else []
        rows.append(([list(t) for t in tokens], [list(c) for c in chunks]))
    lines = json.dumps(rows, separators=(",", ":"))
    return evaluate_bytes(f"""import Lean
import SoraSwap.EventStream
open Lean SoraSwap.EventStream.Projection
abbrev Parts := List (List Nat)
def rows : Except String (List (Parts × Parts)) := Json.parse "{lines}" >>= fromJson?
def octets (parts : Parts) := parts.map (fun p => p.map UInt8.ofNat)
def outputs : Except String (List (List Nat)) := do
  let inputs ← rows
  return inputs.map fun (ts, chunks) => (relay (octets ts) [] [] (octets chunks)).map UInt8.toNat
#eval IO.println (toJson (outputs.toOption.getD [])).compress
""")


class EventStream(unittest.TestCase):
    def setUp(self):
        # An accidental fallback must fail locally.
        for name in ("urlopen", "OpenerDirector.open"):
            stub = patch("urllib.request." + name, side_effect=AssertionError("unexpected live open"))
            stub.start()
            self.addCleanup(stub.stop)

    def test_rolling_tail(self):
        forms = {t.encode("utf-8") for s in seeds() for t in variants(s)}
        tokens = tuple(t.encode("utf-8") for t in console._response_credential_tokens(AUTH, None))
        self.assertEqual(forms, set(tokens))
        limit = max(map(len, forms))
        rows = list(examples(forms))
        for chunks, lean in zip(rows, evaluate(rows), strict=True):
            with self.subTest(chunks=chunks[:3]):
                sent = tail = b""
                for chunk in chunks:
                    if not chunk:
                        break
                    if any(t in sent + chunk for t in forms):
                        with self.assertRaises(OSError):
                            trader.checked_sse_tail(tail, chunk, tokens)
                        break
                    tail = trader.checked_sse_tail(tail, chunk, tokens)
                    sent += chunk
                    self.assertEqual(tail, sent[-limit:])
                self.assertEqual(lean, sent)
        self.assertEqual(trader.checked_sse_tail(b"", b"public", ()), b"")
        self.assertEqual(trader.checked_sse_tail(b"p", b"ublic", (b"X",)), b"c")
        with self.assertRaises(OSError):
            trader.checked_sse_tail(b"", b"pX", (b"X",))

    def test_query(self):
        build_lean_modules("SoraSwap.EventStream")
        rows = []
        for number in ("-2", "0", "1", "499", "99999", "", "invalid"):
            raw = {"limit": [number], "offset": [number], "from": [number], "module": [""],
                   "authority": ["public", "unused"], "contract_address": ["app"], "cursor": ["雪" * 280]}
            rows.extend((raw, {**raw, "authority": ["public", "changed"],
                               "private_key": ["hidden"], "signature_b64": ["omitted"]}))
        table = ", ".join("[" + ", ".join(
            f"({json.dumps(key)}, {json.dumps(values, ensure_ascii=False)})" for key, values in row.items()
        ) + "]" for row in rows)
        program = f"""import Lean
import SoraSwap.EventStream
open Lean SoraSwap.EventStream.Projection
def rows : List (List (String × List String)) := [{table}]
#eval IO.println (toJson (rows.map fun row => query String.toInt? (fun k => row.lookup k))).compress
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=program, capture_output=True)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:800])
        expected = [trader.bounded_sse_proxy_query(row) for row in rows]
        for actual, want in zip(json.loads(result.stdout), expected, strict=True):
            self.assertEqual(actual, [list(pair) for pair in want.items()])
        self.assertEqual(expected[::2], expected[1::2])

    def test_get_routes(self):
        visible = b"data: ping\n\n"
        for route in ROUTES:
            for auth in (AUTH, None, ("login", "fixture\npartial\nlast")):
                with self.subTest(route=route, auth=bool(auth)):
                    echo = (auth or AUTH)[1].encode()
                    raw = io.BytesIO(visible + echo + b"\nignored\n")
                    h, request = intercept(raw, route, auth)
                    self.assertTrue(raw.closed)
                    self.assertEqual(request.full_url, HOST + "/v1" + route + "?authority=public")
                    self.assertEqual(request.get_method(), "GET")
                    self.assertIsNone(request.data)
                    self.assertNotIn("Authorization", request.headers)
                    expected = "Basic " + b64(":".join(auth)) if auth else None
                    self.assertEqual(request.unredirected_hdrs.get("Authorization"), expected)
                    h.send_response.assert_called_once_with(200)
                    h.send_header.assert_any_call("Cache-Control", "no-store")
                    h.send_header.assert_any_call("Connection", "close")
                    # Only complete matches stop delivery. Earlier fragments
                    # on preceding lines can remain visible.
                    allowed = visible + (echo.rpartition(b"\n")[0] + b"\n" if b"\n" in echo else b"")
                    if not auth:
                        allowed = visible + echo + b"\nignored\n"
                    self.assertEqual(h.wfile.getvalue(), allowed)
        for seed in seeds():
            for form in variants(seed):
                raw = io.BytesIO(visible + form.encode() + b"\nafter\n")
                h, _ = intercept(raw)
                self.assertEqual(h.wfile.getvalue(), visible)
                self.assertTrue(raw.closed)

    def test_relay(self):
        ping, after = b": ping\r\n", b"data: after\n"
        mixed = r'f\u0069xture\/\"雪+\u0025'.encode()
        second = br'fixture\u002F\u0022\u96EA+%'
        pair_auth = ("login", 'fixture/\b\f\r\t"\\🚀tail')
        pair = br'fixture\/\b\f\r\t\"\\\uD83d\ude80tail'
        for encoded, auth in ((mixed, AUTH), (second, AUTH), (pair, pair_auth)):
            self.assertEqual(json.loads(b'"' + encoded + b'"'), auth[1])
        encoded_header = b64(":".join(AUTH))
        # This login places the password on a Base64 block boundary.
        # Escape within the password too, so no raw variant is present.
        header = b"Basic " + encoded_header[:-3].encode() + (
            "\\u%04X%s" % (ord(encoded_header[-3]), encoded_header[-2:])
        ).encode()
        blocked = [
            ("duplicate first", AUTH, b'data: {"v":"' + mixed + b'","v":0}\n'),
            ("duplicate last", AUTH, b'data: {"v":0,"v":[{"x":"' + second + b'"}]}\r\n'),
            ("duplicate key", AUTH, b'data: {"' + mixed + b'":1,"' + second + b'":2}\n'),
            ("short and paired escapes", pair_auth, b'data: "' + pair + b'"\n'),
            ("basic header", AUTH, b'data: "' + header + b'"\n'),
            ("binary wrapper", AUTH, b": \xff" + mixed + b"\x00\n"),
        ]
        for name, auth, line in blocked:
            self.assertFalse(any(t.encode() in line for s in seeds(auth) for t in variants(s)), name)
        cases = [(name, auth, [ping, line, after], ping) for name, auth, line in blocked]
        first, middle, last = (part + b"\n" for part in
                               (br'data: fixt\u0075re', br'par\u0074ial', br'la\u0073t'))
        # The first two lines have already been sent when the match completes.
        binary = b"\xff\x00" + br'\uD800\u0000\q' + b"\n"
        literal = br'data: "\\u0066ixtureX\/\"\u96EA+%"' + b"\n"
        final = br'data: clean\u00'
        cases.extend([
            ("raw only", ("login", r'plain\text'), [ping, br'data: plain\text' + b"\n", after], ping),
            ("decoded tail", ("login", "fixture\npartial\nlast"), [first, middle, last, after], first + middle),
            ("partial echo at EOF", AUTH, [ping, b'data: "' + mixed], ping),
            ("binary and one layer", AUTH, [binary, literal, final], binary + literal + final),
            ("no auth", None, [ping, mixed + b"\n", after], ping + mixed + b"\n" + after),
            ("terminal short read", AUTH, [final, b"66\n", after], final),
        ])
        for row, lean in zip(cases, evaluate_relay(cases), strict=True):
            name, auth, chunks, expected = row
            short = any(not c.endswith(b"\n") for c in chunks[:-1])
            for route in ROUTES:
                with self.subTest(case=name, route=route):
                    if short:
                        source = Mock()
                        source.readline.side_effect = chunks
                    else:
                        source = io.BytesIO(b"".join(chunks))
                    h, _ = intercept(source, route, auth)
                    self.assertEqual(h.wfile.getvalue(), expected)
                    self.assertEqual(lean, expected)
                    if short:
                        source.readline.assert_called_once_with(trader.MAX_SSE_LINE_BYTES + 1)
                        source.close.assert_called_once()
                    else:
                        self.assertTrue(source.closed)

    def test_destination(self):
        path = "/v1/events/sse"
        with patch.object(trader.urllib.request, "build_opener") as build:
            for base, configured, request_path in (
                (HOST, None, path), (HOST, HOST + ":8443", path), (HOST, HOST + "/path", path),
                (HOST, "https://other.invalid", path), ("http://events.invalid", HOST, path),
                (HOST, "http://events.invalid", path), (HOST + "/extra", HOST, path),
                (HOST, HOST, "//other.invalid/events/sse"), (HOST, HOST, "/v1/contracts/call"),
                ("https://sample@events.invalid", HOST, path), (HOST, HOST + "?q=x", path),
            ):
                with self.subTest(base=base, signer=configured, path=request_path):
                    with self.assertRaises(ValueError):
                        trader.open_event_stream(base, request_path, {}, signer(configured))
            build.assert_not_called()
            for base, configured, auth in ((HOST + "/", "https://EVENTS.invalid:443", AUTH),
                                            ("http://example.invalid", None, None)):
                trader.open_event_stream(base, path, {"cursor": "//else.invalid?#"}, signer(configured, auth))
                request, = build.return_value.open.call_args.args
                self.assertEqual(request.full_url, base.rstrip("/") + path + "?cursor=%2F%2Felse.invalid%3F%23")
                self.assertEqual(request.has_header("Authorization"), bool(auth))

    def test_diagnostics_and_cleanup(self):
        sentinel = "synthetic-echo"
        content = io.BytesIO(sentinel.encode())
        redirect = urllib.error.HTTPError(HOST, 302, sentinel, {}, content)
        for err in (redirect, OSError(sentinel), trader.HTTPException(sentinel), ValueError(sentinel)):
            h, _ = intercept(None, fault=err)
            h.send_response.assert_called_once_with(502)
            self.assertEqual(json.loads(h.wfile.getvalue()), {"ok": False, "error": "SSE upstream unavailable"})
        self.assertTrue(content.closed)
        for stream_error in (OSError(sentinel), trader.HTTPException(sentinel)):
            source = Mock()
            source.readline.side_effect = [b"public\n", stream_error]
            h, _ = intercept(source)
            self.assertEqual(h.wfile.getvalue(), b"public\n")
            source.close.assert_called_once()
        limit = trader.MAX_SSE_LINE_BYTES
        raw = io.BytesIO(b"p" * (limit-1) + b"\n" + b"x" * limit + b"\nafter\n")
        h, _ = intercept(raw)
        self.assertEqual(h.wfile.getvalue(), b"p" * (limit-1) + b"\n")
        self.assertTrue(raw.closed)
        sink = Mock()
        sink.write.side_effect = BrokenPipeError(sentinel)
        raw = io.BytesIO(b"data: first\ndata: second\n")
        intercept(raw, writer=sink)
        sink.write.assert_called_once_with(b"data: first\n")
        self.assertTrue(raw.closed)

    def test_source_and_proof_drift(self):
        inputs = [p.read_text() for p in (proof.TRADER, proof.CONSOLE, proof.MODEL)]
        proof.check(*inputs)
        changes = [
            (
                ('SSE_TEXT_QUERY_KEYS = {"authority"', 'SSE_TEXT_QUERY_KEYS = {"secret"'),
                ("return str(value[0])", "return str(value[-1])"),
                ("DEFAULT_SSE_QUERY_TEXT_CAP = 256", "DEFAULT_SSE_QUERY_TEXT_CAP = 128"),
                ("MAX_SSE_LINE_BYTES = 1_048_576", "MAX_SSE_LINE_BYTES = 1_048_577"),
                ("if len(line) > MAX_SSE_LINE_BYTES", "if len(line) >= MAX_SSE_LINE_BYTES"),
                ("window = tail + line", "window = line"),
                ("token in window for token", "token in line for token"),
                ("window[-keep:]", "window[:keep]"),
                ("default=0)\n    return window", "default=1)\n    return window"),
                ("if not contract_console.protected_keys(signer):", "if True:"),
                ("decoded = _decode_output_escapes(line)", "decoded = line"),
                ('bytes.maketrans(b"-_", b"+/")', 'bytes.maketrans(b"-_", b"-_")'),
                ("views = (line, decoded,", "views = (decoded, decoded,"),
                (r'line.translate(table, b" \t\n\v\f\r")', "line"),
                (r'decoded.translate(table, b" \t\n\v\f\r")', "decoded"),
                ("tail + view for tail", "view for tail"),
                ("zip(tails[:4], views, strict=True)", "zip(tails[:4], views)"),
                ("restarts = event_restart_tails(line)", "restarts = set()"),
                ("for tail in tails[4:]", "for tail in tails[5:]"),
                ("if len(packed) < 44:", "if len(packed) < 41:"),
                ("tail + packed[:44]", "tail + packed[:41]"),
                ("restarts.add((tail + packed)[-44:])", "pass"),
                ("class TraderUiState:", "event_restart_tails = None\nclass TraderUiState:"),
                ("dict.fromkeys(windows)", "windows[:1]"),
                ("contract_console.require_seed_free(signer, window)", "pass"),
                ("window[-256:]", "window[-32:]"),
                ('contract_console.require_seed_free(signer, target.encode("utf-8"))', "pass"),
                ("contract_console.require_seed_free(signer, urllib.parse.unquote_to_bytes(target))", "pass"),
                ('target.replace("+", " ")', "target"),
                ('contract_console.require_seed_free(signer, f"{login}:{password}".encode("utf-8"))', "pass"),
                ('seed_tails = (b"",) * 4', 'seed_tails = (b"",) * 2'),
                ("seed_tails = checked_event_seeds(signer, seed_tails, line)", "pass"),
                ("if self.wfile.write(line) != len(line):", "if self.wfile.write(line) is None:"),
                ("class TraderUiState:", "import json as checked_event_seeds\nclass TraderUiState:"),
                ("class TraderUiState:", "import json as contract_console\nclass TraderUiState:"),
                ("class TraderUiState:", "contract_console.require_seed_free = None\nclass TraderUiState:"),
                ("class TraderUiState:", "async def checked_event_seeds(): pass\nclass TraderUiState:"),
                ("class TraderUiState:", "import json as open_event_stream\nclass TraderUiState:"),
                ("class TraderUiState:", "dict = None\nclass TraderUiState:"),
                ("class TraderUiState:", "urllib.parse.unquote_to_bytes = None\nclass TraderUiState:"),
                ("import urllib.parse", "import json as urllib"),
                ('upstream_path not in ("/v1/events/sse"', 'upstream_path in ("/v1/events/sse"'),
                ("require_https=authenticated", "require_https=False"),
                ("signer.torii_url, require_https=True", "signer.torii_url, require_https=False"),
                ("if not signer.torii_url or", "if not signer.torii_url and"),
                ("require_root=True", "require_root=False"),
                ("request.add_unredirected_header", "request.add_header"),
                ("build_opener(contract_console.NoRedirectHandler())", "build_opener()"),
                ("exc.close()\n        raise", "pass\n        raise"),
                ('"SSE upstream unavailable"', '"diagnostic"'),
                ('"SSE upstream unavailable"', 'str(signer.basic_auth)'),
                ("_response_credential_tokens(login, None)", "_response_credential_tokens(None, None)"),
                ("checked_sse_tail(tail, line, tokens)", 'checked_sse_tail(b"", line, tokens)'),
                ("from secure_client_config import _decode_output_escapes",
                 "from elsewhere import _decode_output_escapes"),
                ("checked_sse_tail(decoded_tail,", 'checked_sse_tail(b"",'),
                ("_decode_output_escapes(line), tokens)", "line, tokens)"),
                ("if tokens:\n                    decoded_tail", "if not tokens:\n                    decoded_tail"),
                (r'if not line.endswith(b"\n"):', r'if not line.endswith(b"\r"):'),
                ("from typing import Any", "from typing import Any\n_decode_output_escapes = None"),
                ("class TraderUiState:", "def _decode_output_escapes(x): return x\nclass TraderUiState:"),
                ("class TraderUiState:", "import json as _decode_output_escapes\nclass TraderUiState:"),
                ("self.wfile.write(line)", "self.wfile.write(line + line)"),
                ("upstream.close()", "pass"),
                ('self.handle_torii_events_sse(parsed, "/v1/contracts/events/sse")',
                 'self.handle_torii_events_sse(parsed, "/v1/events/sse")'),
                ('if parsed.path == "/api/events/sse"', 'if parsed.path == "/api/unused"'),
                ("from typing import Any", "from typing import Any\nchecked_sse_tail = None"),
            ),
            (
                ("if require_https and parsed.scheme.lower()", "if False and parsed.scheme.lower()"),
                ("redirect_request(self, req, fp, code, msg, headers, newurl)", "other_redirect(self)"),
                ("tokens.update({password, joined", "tokens.update({login, joined"),
            ),
            (
                ("s.toUTF8.data.toList", "s.toUTF8.data.toList.reverse"),
                ("ts.map List.length", "ts.map (fun _ => 0)"),
                ("(params k).map List.head?", "(params k).map List.getLast?"),
                ("let window := tail ++ line", "let window := line"),
                ("List.IsInfix t window", "List.IsPrefix t window"),
                ("line ++ emit ts next more", "line ++ emit ts [] more"),
                ("| none => []", "| none => line"),
                ("!denyScheme true s.scheme", "true"),
                ("!denyOrigin s.origin r.deployment.origin", "true"),
                ("checked ts tail line, checked ts plain", "checked [] tail line, checked ts plain"),
                ("checked ts plain (OutputEscapes.decode line)", "checked ts plain line"),
                ("line.getLast? = some 10", "line.getLast? = some 13"),
                ("relay ts next decoded more", "relay ts next [] more"),
                ("relay (secrets c auth) [] [] chunks", "emit (secrets c auth) [] chunks"),
                ('"SSE upstream unavailable"', '"diagnostic"'),
            ),
        ]
        for index, mutations in enumerate(changes):
            for old, new in mutations:
                with self.subTest(index=index, old=old, new=new):
                    self.assertIn(old, inputs[index])
                    altered = inputs.copy()
                    altered[index] = altered[index].replace(old, new, 1)
                    with self.assertRaises(ValueError):
                        proof.check(*altered)


if __name__ == "__main__":
    unittest.main()
