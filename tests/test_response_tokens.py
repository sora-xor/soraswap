"""Compare the console's token collector and body check with Lean on synthetic inputs."""
from __future__ import annotations

import base64
import io
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch, MagicMock
import urllib.error
import urllib.parse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_response_tokens as proof
from lean_test_support import build_lean_modules
import serve_contract_console as console


def b64(s):
    return base64.b64encode(s.encode("utf-8")).decode("ascii")


def forms(s):
    return [s, json.dumps(s, ensure_ascii=True)[1:-1], urllib.parse.quote(s, safe=""), b64(s)]


def examples():
    basic = ("example-login", 'example/"雪 +%')
    joined = ":".join(basic)
    signature, nonce = "sig-fixture+/=", "nonce-fixture"
    headers = {"X-Iroha-Signature": signature, "X-Iroha-Nonce": nonce,
               "X-Iroha-Account": "public-account", "X-Iroha-Timestamp-Ms": "12345"}
    key = "synthetic\nkey-Ω"
    nested = {"rows": [{"PRIV界ATE_KEY": ["", {"unclassified": [key, False, 42, None]}]},
                       {"public": "sibling"}], "next": [{"token": "fixture-token"}]}
    yield None, None, None, []
    yield basic, None, None, [basic[1], joined, b64(joined), "Basic " + b64(joined)]
    yield ("example", ""), None, {}, ["", "example:", b64("example:"), "Basic " + b64("example:")]
    yield None, headers, {"token": "", "password": None}, [signature, nonce]
    yield None, {"X-Iroha-Nonce": "", "x-iroha-signature": signature}, nested, [key, "fixture-token"]
    yield basic, headers, nested, [basic[1], joined, b64(joined), "Basic " + b64(joined),
                                   signature, nonce, key, "fixture-token"]
    yield None, headers, {"secret": {"duplicate": [nonce, nonce]}}, [signature, nonce]
    yield None, None, {"authorization": {"kind": "Permission", "value": "Role_X"}}, ["Permission", "Role_X"]
    yield None, None, {"password": [True, False, None, 0, 42, [], {}, ""]}, []
    yield None, None, {"signature_b64": "public-signature", "private_key_id": "key-reference"}, [
        "public-signature"]
    yield None, None, {
        "Destination-Proof.B64": "destination/fixture=",
        "NATIVE_proof_b64": "native+fixture=",
        "transaction payload_b64": "payload/雪",
        "Sig界nature_B64": "signature with spaces",
    }, ["destination/fixture=", "native+fixture=", "payload/雪", "signature with spaces"]
    yield None, None, {"signature_b64": "", "transaction_payload_b64": False,
                       "native_proof_b64": ["public-signature"], "destination_proof_b64": None}, []
    yield None, None, {"payload": {"signature_b64": "public-signature"},
                       "steps": [{"transaction_payload_b64": "nested"}], "signature_b64_id": "id"}, []
    yield None, headers, {"signature_b64": "signed", "SIGNATURE-B64": "another",
                          "payload": {"token": {"native_proof_b64": "nested-secret"}}}, [
        signature, nonce, "signed", "another", "nested-secret"]
    yield None, None, {k: {"name": "fixture-" + k} for k in console.SENSITIVE_REQUEST_KEYS}, [
        "fixture-" + k for k in console.SENSITIVE_REQUEST_KEYS]


def quote(s):
    return json.dumps(s, ensure_ascii=False)


def tree(value):
    if value is None:
        return ".null"
    if isinstance(value, str):
        return f"(.text {quote(value)})"
    if not isinstance(value, (dict, list)):
        return f'(.scalar "{json.dumps(value)}")'
    items = list(value.items()) if isinstance(value, dict) else [("", child) for child in value]
    tail = ".empty"
    for name, child in reversed(items):
        # Even an evidence-only exemption must not bypass this collector.
        native = "true" if name == "authorization" else "false"
        tail = f"(.entry (FieldNames.project {quote(name.lower())}) {native} {tree(child)} {tail})"
    return tail


def evaluate(rows):
    build_lean_modules("SoraSwap.FieldNames", "SoraSwap.ResponseTokens")
    # The Lean theorem permits arbitrary codecs. Instantiate them with finite
    # tables of actual stdlib results for the independently listed seeds.
    table = []
    for seed in sorted({s for *_, seeds in rows for s in seeds}):
        table.append("(" + ", ".join(map(quote, forms(seed))) + ")")
    samples = []
    for auth, headers, payload, _ in rows:
        basic = f"(some ({quote(auth[0])}, {quote(auth[1])}))" if auth else "none"
        hs = ", ".join(f"({quote(k)}, {quote(v)})" for k, v in (headers or {}).items())
        samples.append(f"({basic}, [{hs}], {tree(payload)})")
    code = """
import Lean
import SoraSwap.FieldNames
import SoraSwap.ResponseTokens
open SoraSwap SoraSwap.Privacy SoraSwap.ResponseTokens

def table : List (String × String × String × String) := [""" + ",\n".join(table) + """]
def lookup (s : String) := (table.lookup s).getD ("missing", "missing", "missing")
def codec : Codecs := ⟨fun s => (lookup s).1, fun s => (lookup s).2.1, fun s => (lookup s).2.2⟩
def rows : List (Auth × Headers × Tree) := [""" + ",\n".join(samples) + """]
def run (row : Auth × Headers × Tree) :=
  let (a,h,p) := row
  let ts := tokens codec a h p
  let bodies := ["public-account", "sibling", "public-signature"] ++
    (ts.take 4).map fun t => "before " ++ t ++ " after"
  (ts, bodies.map fun b => (b, suppressed codec a h p b))
#eval IO.println (Lean.toJson (rows.map run)).compress
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=code, text=True, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


class ResponseTokenProof(unittest.TestCase):
    def test_submission_values_and_handoff(self):
        build_lean_modules("SoraSwap.SubmissionReply")
        code = r"""
import Lean
import SoraSwap.SubmissionReply
open SoraSwap SoraSwap.SubmissionReply SoraSwap.CredentialRoute.Projection
def packet : BrowserTransport.Disclosure :=
  (⟨"user", "address", "deposit", some "{}", 1, 2, "{}", [97,98,99], [1], 3, [78,33]⟩,
   "signedTx", "signedHTTP")
def sent := BrowserDisclosure.publish BodyCodec.encode packet.1 packet.2
def seeds := ResponseTokens.seeds ⟨id,id,id⟩ none (headers sent.headers)
    (request (fun _ _ => .null) sent.fields)
def showResult (input : Upstream) :=
  match handoff seeds (fun _ => .other) input with
  | .ok (s,b,m) => [toString s,b,m.getD ""]
  | .error err => [err]
def samples : List Upstream :=
  [.ok (200,"public",none), .ok (401,"denied",some "text/plain"),
   .ok (200,"signedTx",none), .ok (401,"error YW\\u004aj",none),
   .ok (200,"public",some "text/plain; x=signedHTTP"), .ok (401,"N!",none),
   .error (.protocol,"private"), .error (.os,"private"), .error (.invalid,"private")]
#eval IO.println (Lean.toJson (values (BrowserTransport.observe (BrowserDisclosure.transport sent)),
  seeds, samples.map showResult)).compress
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=code, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        observed, (seeds, outcomes) = json.loads(result.stdout)
        self.assertEqual(observed, ["signedTx", b64("abc"), "signedHTTP", "N!"])
        self.assertCountEqual(seeds, observed)
        selected = console._response_credential_tokens(None,
            {"signature_b64": observed[0], "transaction_payload_b64": observed[1], "payload": {}},
            {"X-Iroha-Signature": observed[2], "X-Iroha-Nonce": observed[3]})
        self.assertEqual(selected, {token for value in seeds for token in forms(value)})
        self.assertEqual(outcomes, [["200", "public", ""], ["401", "denied", "text/plain"]]
                         + [["Torii request failed."]] * 7)

    def test_python_and_lean_select_and_suppress_the_same_tokens(self):
        rows = list(examples())
        answers = evaluate(rows)
        for index, ((auth, headers, payload, seeds), (lean, bodies)) in enumerate(zip(rows, answers, strict=True)):
            with self.subTest(row=index):
                expected = {s for seed in seeds for s in forms(seed) if s}
                self.assertEqual(expected, set(lean))
                self.assertEqual(expected, console._response_credential_tokens(auth, payload, headers))
                for body, blocked in bodies:
                    try:
                        console.reject_upstream_credential_echo(body, basic_auth=auth,
                            request_payload=payload, canonical_headers=headers)
                    except OSError:
                        self.assertTrue(blocked)
                    else:
                        self.assertFalse(blocked)

    def test_proxy_checks_each_source_on_success_and_http_error(self):
        url = "https://example.invalid"
        markers = ["example-password", "fixture/signature", "fixture nonce", "nested-value"]
        headers = {"X-Iroha-Signature": markers[1], "X-Iroha-Nonce": markers[2]}
        with patch.object(console.urllib.request, "build_opener") as opener, \
                patch.object(console, "require_bound_payload_signer"), \
                patch.object(console, "canonical_account_request_headers", return_value=headers):
            for status in (200, 401):
                for marker, header in itertools.product(markers, (False, True)):
                    with self.subTest(status=status, marker=marker, header=header):
                        body = b"safe" if header else ("begin " + b64(marker) + " end").encode()
                        metadata = {"Content-Type": "text/plain; x=" + b64(marker)} if header else {}
                        response = MagicMock(status=status, headers=metadata)
                        response.__enter__.return_value = response
                        response.read.return_value = body
                        opener.return_value.open.return_value = response
                        opener.return_value.open.side_effect = (
                            urllib.error.HTTPError(url, status, "test", metadata, io.BytesIO(body))
                            if status == 401 else None)
                        with self.assertRaisesRegex(OSError, "credential material") as denied:
                            console.proxy_torii_request(url, "/v1/contracts/call", method="POST",
                                payload={"token": [{"child": markers[3]}]}, query=None, timeout=1,
                                basic_auth=("fixture-login", markers[0]),
                                canonical_signer=console.SignerBinding(
                                    "fixture", None, None, None, None, "802620" + "a7" * 32, None, None, []))
                        self.assertNotIn(marker, str(denied.exception))

    def test_proxy_filters_escaped_diagnostics_and_content_type(self):
        url = "https://example.invalid"
        auth = ("fixture-login", 'sample/"雪🚀')
        headers = {"X-Iroha-Signature": "sample/signature", "X-Iroha-Nonce": "fixture nonce"}
        payload = {"token": [{"child": "nested-value"}]}
        basic = b64(":".join(auth))
        # None of the rejected bodies is a JSON document containing the marker.
        # Each case requires unescaping a diagnostic or a Content-Type field.
        blocked = [
            (r'failed: s\u0061mple\/\"\u96EA\uD83d\ude80 end', None),
            (r'{"result":"nested-\u0076alue', "application/json"),
            (r'bad JSON ] {"echo":"sample\/s\u0069gnature"}', "text/plain"),
            (r'nonce: fixture\u002520nonce', "text/plain"),
            ("{}", r'text/plain; note="fixture\u0020nonce"'),
            ("public", r'application/json; note="nested\u002Dvalue'),
            ("public", "text/plain; diagnostic=Basic \\u%04x%s" % (ord(basic[0]), basic[1:])),
        ]
        clean = [
            (r'{"result":"nested-\u0076alu', None),
            (r'error \\u006eested-value', r'text/plain; note="fixture\\u0020nonce"'),
            (r'unknown \q or partial \u00', "text/plain; charset=utf-8"),
            (r'keep \uD800 text 雪', r'text/plain; note="other\/signature"'),
            (r'nested\u002D', "value"),
        ]

        def request():
            return console.proxy_torii_request(url, "/v1/contracts/call", method="POST",
                payload=payload, query=None, timeout=1, basic_auth=auth,
                canonical_signer=console.SignerBinding(
                    "fixture", None, None, None, None, "802620" + "a7" * 32, None, None, []))

        tokens = console._response_credential_tokens(auth, payload, headers)
        with patch.object(console.urllib.request, "build_opener") as opener, \
                patch.object(console, "require_bound_payload_signer"), \
                patch.object(console, "canonical_account_request_headers", return_value=headers):
            for status, reject in itertools.product((200, 401), (True, False)):
                for body, content_type in (blocked if reject else clean):
                    with self.subTest(status=status, body=body, content_type=content_type):
                        self.assertFalse(any(t in body or t in (content_type or "") for t in tokens))
                        response = io.BytesIO(body.encode())
                        response.status = status
                        response.headers = {"Content-Type": content_type} if content_type else {}
                        opener.return_value.open.return_value = response
                        opener.return_value.open.side_effect = (
                            urllib.error.HTTPError(url, status, "fixture", response.headers, response)
                            if status == 401 else None)

                        if reject:
                            with self.assertRaises(OSError) as denied:
                                request()
                            self.assertEqual(str(denied.exception),
                                "upstream response contained credential material and was suppressed")
                        else:
                            self.assertEqual(request(), (status, body, content_type))
                        self.assertTrue(response.closed)

    def test_proxy_filters_signing_fields_only_after_submission(self):
        url = "https://example.invalid"
        tx = b"synthetic transaction payload"
        encoded = base64.b64encode(tx).decode()
        prepared = {
            "transaction_payload_b64": encoded,
            "signing_message_b64": base64.b64encode(console.iroha_transaction_signing_message(tx)).decode(),
        }
        fields = {"transaction_payload_b64": encoded, "signature_b64": b64("synthetic signature"),
                  "Native-Proof_B64": b64("native proof"), "destination_proof_b64": b64("destination proof")}
        initial = {"entrypoint": "demo", "payload": {"signature_b64": "nested-public"}}
        submitted = {**initial, **fields}
        self.assertIsNone(console.explicit_sensitive_key_error(submitted))
        summary = console.redact_request_payload(submitted)
        for key, value in fields.items():
            self.assertEqual(summary[key], f"[omitted-base64:{len(value)}]")
        self.assertEqual(summary["payload"]["signature_b64"], f"[omitted-base64:{len('nested-public')}]")
        with patch.object(console.urllib.request, "build_opener") as opener, \
                patch.object(console, "require_bound_payload_signer"), \
                patch.object(console, "canonical_account_request_headers",
                             return_value={"X-Iroha-Signature": "separate-http-signature"}):

            def exchange(payload, status, body, mime):
                response = io.BytesIO(body.encode())
                response.status = status
                response.headers = {"Content-Type": mime}
                opener.return_value.open.return_value = response
                opener.return_value.open.side_effect = (
                    urllib.error.HTTPError(url, status, "fixture", response.headers, response)
                    if status == 401 else None)
                try:
                    return console.proxy_torii_request(url, "/v1/contracts/call", method="POST",
                        payload=payload, query=None, timeout=1, basic_auth=None,
                        canonical_signer=console.SignerBinding(
                            "fixture", None, None, None, None, "802620" + "a7" * 32, None, None, []))
                finally:
                    self.assertTrue(response.closed)
                    sent = opener.return_value.open.call_args.args[0]
                    self.assertEqual(json.loads(sent.data), payload)

            # Preparation must deliver the newly created transaction to the signer.
            body = json.dumps(prepared)
            reply = exchange(initial, 200, body, "application/json")
            self.assertEqual(reply, (200, body, "application/json"))
            accepted = console.validate_prepared_transaction(json.loads(reply[1]), context="fixture")
            self.assertEqual(accepted["transaction_payload_b64"], encoded)
            for status in (200, 401):
                self.assertEqual(exchange(submitted, status, "nested-public", "text/plain"),
                                 (status, "nested-public", "text/plain"))
                for key, marker in fields.items():
                    escaped = "\\u%04X" % ord(marker[0]) + marker[1:]
                    for body, mime in (
                        (json.dumps(prepared) if key == "transaction_payload_b64" else marker, "application/json"),
                        ("public", "text/plain; x=" + marker),
                        ("truncated diagnostic: " + escaped, "text/plain"),
                        ("public", "text/plain; x=" + escaped),
                    ):
                        with self.subTest(status=status, key=key, mime=mime, body=body):
                            with self.assertRaises(OSError) as denied:
                                exchange(submitted, status, body, mime)
                            self.assertEqual(str(denied.exception),
                                "upstream response contained credential material and was suppressed")

    def test_decoded_keys_values_and_display_fields_are_checked_before_return(self):
        url = "https://example.invalid"
        markers = ["example-password", "fixture/signature", "fixture nonce", "nested-value"]
        headers = {"X-Iroha-Signature": markers[1], "X-Iroha-Nonce": markers[2]}
        payload = {"token": [{"child": markers[3]}]}
        auth = ("fixture-login", markers[0])
        tokens = console._response_credential_tokens(auth, payload, headers)
        with patch.object(console.urllib.request, "build_opener") as opener, \
                patch.object(console, "require_bound_payload_signer"), \
                patch.object(console, "canonical_account_request_headers", return_value=headers):
            for status, marker in itertools.product((200, 401), markers):
                for text in (marker, b64(marker), urllib.parse.quote(marker, safe="")):
                    for value in ([{"outer": [{"value": "abc" + text}]}], {"nested": [{text: None}]},
                                  {"error": {"code": " " + text + " "}}, {"status": {"kind": text}},
                                  {"tx_hash_hex": text}, text):
                        body = json.dumps(value).replace(text, "\\u%04x" % ord(text[0]) + text[1:])
                        with self.subTest(status=status, value=value):
                            self.assertFalse(any(token in body for token in tokens))
                            self.assertEqual(console.decode_json_maybe(body), value)
                            response = MagicMock(status=status, headers={})
                            response.__enter__.return_value = response
                            response.read.return_value = body.encode()
                            opener.return_value.open.return_value = response
                            opener.return_value.open.side_effect = (
                                urllib.error.HTTPError(url, status, "test", {}, io.BytesIO(body.encode()))
                                if status == 401 else None)
                            with self.assertRaises(OSError) as denied:
                                console.proxy_torii_request(url, "/v1/contracts/call", method="POST",
                                    payload=payload, query=None, timeout=1,
                                    basic_auth=auth,
                                    canonical_signer=console.SignerBinding(
                                        "fixture", None, None, None, None, "802620" + "a7" * 32, None, None, []))
                            self.assertEqual(str(denied.exception),
                                "upstream response contained credential material and was suppressed")

    def test_decoded_filter_includes_keys_and_leaves_without_joining_separate_strings(self):
        marker = "private/fixture"
        for text in (r'{"private\/fixture":false}', r'[{"a":["private\/fixture"]}]'):
            self.assertNotIn(marker, text)
            with self.assertRaisesRegex(OSError, "credential material"):
                console.reject_upstream_credential_echo(text, basic_auth=("fixture", marker),
                    request_payload=None)
        for text in ('{"private/":"fixture"}', '["private/", "fixture"]', "plain", "null", "42",
                     '{"error":{"code":"safe"}}'):
            console.reject_upstream_credential_echo(text, basic_auth=("fixture", marker),
                request_payload=None)
        # The scanner has no Python recursion dependency, even on a synthetic tree.
        tree = {marker: 0}
        for _ in range(2000):
            tree = [tree]
        self.assertTrue(console._decoded_credential_echo(tree, {marker}))
        self.assertFalse(console._decoded_credential_echo(tree, {"absent"}))

    def test_duplicate_keys_preserve_all_values_for_scanning_and_last_for_display(self):
        body = r'{"code":"d\u0065mo","status":{"kind":"sent"},"c\u006fde":"safe"}'
        self.assertEqual(console._credential_scan_tree(body),
                         ["code", "demo", "status", ["kind", "sent"], "code", "safe"])
        self.assertEqual(list(console.decode_json_maybe(body).items()),
                         [("code", "safe"), ("status", {"kind": "sent"})])
        headers = {"X-Iroha-Nonce": "demo"}
        tokens = console._response_credential_tokens(None, None, headers)
        for text, displayed in (
            (body, False),
            (r'{"code":"safe","code":"d\u0065mo"}', True),
            (r'{"x":[{"y":"first","y":"d\u0065mo","y":"last"}]}', False),
            (r'{"x":[{"d\u0065mo":false}],"x":"safe"}', False),
            (r'{"outer":{"d\u0065mo":"a"},"outer":{"public":"b"}}', False),
        ):
            with self.subTest(body=text):
                self.assertFalse(any(t in text for t in tokens))
                self.assertEqual(console._decoded_credential_echo(console.decode_json_maybe(text), tokens),
                                 displayed)
                with self.assertRaisesRegex(OSError, "credential material"):
                    console.reject_upstream_credential_echo(text, basic_auth=None,
                        request_payload=None, canonical_headers=headers)
                console.reject_upstream_credential_echo(text, basic_auth=None, request_payload=None)
        console.reject_upstream_credential_echo('{"code":"de","code":"mo"}', basic_auth=None,
            request_payload=None, canonical_headers=headers)

    def test_proxy_suppresses_overwritten_values_before_returning_raw_text(self):
        url = "https://example.invalid"
        body = br'{"result":[{"code":"d\u0065mo"}],"result":"public"}'
        with patch.object(console.urllib.request, "build_opener") as opener:
            for status in (200, 401):
                response = MagicMock(status=status, headers={})
                response.__enter__.return_value = response
                response.read.return_value = body
                opener.return_value.open.return_value = response
                opener.return_value.open.side_effect = (
                    urllib.error.HTTPError(url, status, "test", {}, io.BytesIO(body))
                    if status == 401 else None)
                with self.subTest(status=status), self.assertRaisesRegex(OSError, "credential material"):
                    console.proxy_torii_request(url, "/v1/fixture", method="GET", payload=None,
                        query=None, timeout=1, basic_auth=("fixture", "demo"))

    def test_scan_depth_is_independent_of_display_and_parser_limits_fail_closed(self):
        depth = console.MAX_BROWSER_JSON_DEPTH + 1
        body = "[" * depth + r'{"code":"d\u0065mo"}' + "]" * depth
        self.assertIsNone(console.decode_json_maybe(body))
        self.assertTrue(console._decoded_credential_echo(console._credential_scan_tree(body), {"demo"}))
        with self.assertRaisesRegex(OSError, "credential material"):
            console.reject_upstream_credential_echo(body, basic_auth=("fixture", "demo"), request_payload=None)
        console.reject_upstream_credential_echo(body, basic_auth=("fixture", "absent"), request_payload=None)
        self.assertIsNone(console._credential_scan_tree("plain text"))
        for error in (RecursionError, ValueError):
            with self.subTest(error=error), patch.object(
                    console.json, "loads", side_effect=error("private parser detail")) as parse:
                with self.assertRaises(OSError) as denied:
                    console.reject_upstream_credential_echo("[]", basic_auth=("fixture", "demo"),
                        request_payload=None)
                self.assertEqual(str(denied.exception), "upstream JSON exceeds credential scan limits")
                self.assertTrue(denied.exception.__suppress_context__)
                parse.assert_called_once()

    def test_unencodable_diagnostic_is_withheld(self):
        for body, mime in (("prefix\ud800", None), ("{}", "x/\udc00")):
            with self.assertRaises(OSError) as failure:
                console.reject_upstream_credential_echo(body, basic_auth=("login", "synthetic"),
                    request_payload=None, content_type=mime)
            self.assertTrue(failure.exception.__suppress_context__)
            self.assertEqual(str(failure.exception), "upstream response could not be scanned")

    def test_no_tokens_and_raw_matches_avoid_json_scanning(self):
        with patch.object(console, "_credential_scan_tree", side_effect=AssertionError) as parse:
            console.reject_upstream_credential_echo('{"x":"demo","x":42}', basic_auth=None,
                request_payload={"public": "demo"}, canonical_headers={"X-Iroha-Account": "demo"})
            for body, content_type in (("demo", None), ("{}", "text/demo")):
                with self.assertRaisesRegex(OSError, "credential material"):
                    console.reject_upstream_credential_echo(body, basic_auth=("fixture", "demo"),
                        request_payload=None, content_type=content_type)
            parse.assert_not_called()

    def test_decoded_policy_drift(self):
        model = proof.DECODED.read_text()
        proof.check_decoded(model)
        for old, new in [("key :: (strings", '"" :: (strings'),
                         (".item (.text key) (.item (pairTree value) (pairTree rest))", "pairTree rest"),
                         (".field k value rest else", ".field k old rest else"),
                         ("accumulate value .other", "value"),
                         ("accumulate j .other", "j"),
                         ("(strings decoded).any", "(strings decoded).all"),
                         (".text key :: value :: pending", "value :: pending"),
                         ("if hit s then some true", "if hit s then some false"),
                         ("else if ts.isEmpty", "else if !ts.isEmpty"),
                         ("scan (hit ts)", "scan (hit [])"),
                         ("OutputEscapes.decode (rawBytes text)", "rawBytes text"),
                         ("escapedHit ts body", "false"),
                         ('escapedHit ts (contentType.getD "")', 'false'),
                         ("return prior ||", "return false ||"),
                         ("if key = k then", "if key ≠ k then"),
                         ('["status","kind"]', '["kind"]'),
                         ("s.toList.dropWhile space", "s.toList.reverse")]:
            self.assertIn(old, model)
            with self.subTest(expr=old), self.assertRaises(ValueError):
                proof.check_decoded(model.replace(old, new))

    def test_incomplete_diagnostic_does_not_echo_numeric_header(self):
        marker = "98174532"
        with self.assertRaisesRegex(OSError, "nonzero") as denied:
            console.reject_incomplete_fanout_response(200, {"x-iroha-fanout-routes-failed": marker})
        self.assertNotIn(marker, str(denied.exception))

    def test_rejects_policy_and_body_return_drift(self):
        source = proof.CONSOLE.read_text()
        model = proof.MODEL.read_text()
        proof.check(source, model)
        changes = (
            ("tokens.update({password, joined,", "tokens.update({joined,"),
            ('f"Basic {encoded}"}', 'f"Basic {password}"}'),
            ('for header in ("X-Iroha-Signature", "X-Iroha-Nonce")', 'for header in ("X-Iroha-Signature",)'),
            ("sensitive or sensitive_request_key(str(key))", "sensitive_request_key(str(key))"),
            ("visit(entry, sensitive=sensitive)", "visit(entry, sensitive=False)"),
            ("sensitive: bool = False", "sensitive: bool = True"),
            ("visit(request_payload)", "visit(None)"),
            ("if _normalized_request_key(key) in LARGE_SIGNING_REQUEST_KEYS and isinstance(value, str) and value:",
             "if key in LARGE_SIGNING_REQUEST_KEYS and isinstance(value, str) and value:"),
            ("encoded_tokens = set(tokens)", "encoded_tokens = set()"),
            ("for token in tokens:", "for token in encoded_tokens:"),
            ("json.dumps(token, ensure_ascii=True)", "json.dumps(token, ensure_ascii=False)"),
            ('urllib.parse.quote(token, safe="")', 'urllib.parse.quote(token, safe="/")'),
            ('encoded_tokens.add(base64.b64encode(token.encode("utf-8")).decode("ascii"))', "pass"),
            ("token in response_text or", "token == response_text or"),
            ("pending.append(key)", "pending.append(value)"),
            ("pending.append(value)", "pending.append(key)"),
            ("pending.extend(current)", "pending.extend([])"),
            ("token in current for token", "token == current for token"),
            ("object_pairs_hook=lambda pairs: [item for pair in pairs for item in pair]",
             "object_pairs_hook=dict"),
            ('raise OSError("upstream JSON exceeds credential scan limits") from None', "return None"),
            ("except (RecursionError, ValueError):", "except RecursionError:"),
            ("_decoded_credential_echo(_credential_scan_tree(response_text), tokens)",
             "_decoded_credential_echo(decode_json_maybe(response_text), tokens)"),
            ("if tokens and _decoded_credential_echo", "if _decoded_credential_echo"),
            ("    _decode_output_escapes,", ""),
            ('(response_text, content_type or "")', '(response_text,)'),
            ('_decode_output_escapes(text.encode("utf-8"))', 'text.encode("utf-8")'),
            ('token.encode("utf-8") in decoded', 'token.encode("utf-8") == decoded'),
            ('except UnicodeEncodeError:\n                raise OSError("upstream response could not be scanned") from None',
             'except UnicodeEncodeError:\n                pass'),
            ("response_json = decode_json_maybe(response_text)", "response_json = json.loads(response_text)"),
            ("return kind.strip()", "return kind.strip() + kind.strip()"),
            ("content_type=content_type,", "content_type=None,"),
            ('return exc.code, body, content_type', 'return exc.code, body, "unreviewed"'),
            ("body = read_limited_text(response)", "return 200, '', None"),
            ("body = read_limited_text(exc)", "return 401, '', None"),
            ('request.add_header("Authorization", f"Basic {token}")', 'request.add_header("Authorization", token)'),
            ("canonical_headers=canonical_headers,", "canonical_headers=None,"),
        )
        for old, new in changes:
            with self.subTest(expression=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for old, new in (("visit sensitive rest", "visit false rest"), ("c.urlQuote s", "c.jsonEscape s"),
                         ("largeKeys.contains key", "requestKeys.contains key"),
                         ("X-Iroha-Nonce", "X-Iroha-Account"), ("s.toList body.toList", "body.toList s.toList"),
                         ('contentType.getD ""', 'body')):
            with self.subTest(definition=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
