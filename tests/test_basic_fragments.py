# SPDX-License-Identifier: Apache-2.0
"""Exercise Basic-only fragment checks without requests, keys or signatures."""
import base64
import io
import json
import unittest
from unittest.mock import patch
import urllib.error

from test_event_stream import HOST, ROUTES, intercept, signer, trader
import check_event_stream as events
import check_response_tokens as responses
import serve_contract_console as console


AUTH = ("reader", "fixture")
DENIED = "upstream response contained credential material and was suppressed"
PATH = "/v1/contracts/activity"


def fixtures():
    # All three pass whole-field scans, both raw and after one JSON decode.
    yield "quoted slash", AUTH, r"\\u0066ixture"
    yield "two cuts", ("reader", r"AB\uD83D\uDE0"), r"\\u0041\u0042\uD83D\uDE03"
    word = base64.b64encode(":".join(AUTH).encode()).decode()
    yield "header", AUTH, r"Basic \\u%04x%s" % (ord(word[0]), word[1:])


class BasicFragments(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch("urllib.request.urlopen", side_effect=AssertionError("live open")))
        self.enterContext(patch("urllib.request.OpenerDirector.open", side_effect=AssertionError("live open")))

    def reply(self, opener, status, body, mime):
        source = io.BytesIO(body.encode())
        source.status = status
        source.headers = {"Content-Type": mime}
        opener.open.return_value = source
        opener.open.side_effect = (urllib.error.HTTPError(HOST, status, "fixture", source.headers, source)
                                   if status == 401 else None)
        return source

    def proxy(self, auth):
        return console.proxy_torii_request(HOST, PATH, method="GET", payload=None, query=None,
                                           basic_auth=auth, timeout=1, canonical_signer=None)

    @patch("urllib.request.build_opener")
    def test_explicit_auth_without_signer_on_both_reply_paths(self, build):
        for name, auth, hidden in fixtures():
            tokens = console._response_credential_tokens(auth, None)
            self.assertFalse(any(t in hidden for t in tokens))
            decoded = console._decode_output_escapes(hidden.encode())
            self.assertFalse(any(t.encode() in decoded for t in tokens))
            for status in (200, 401):
                for field, body, mime in (
                    ("body", '{"note":"' + hidden + '"}', "application/json"),
                    ("mime", "public", 'text/plain; note="' + hidden + '"'),
                ):
                    with self.subTest(name=name, status=status, field=field):
                        source = self.reply(build.return_value, status, body, mime)
                        with self.assertRaises(OSError) as denied:
                            self.proxy(auth)
                        self.assertEqual(str(denied.exception), DENIED)
                        self.assertTrue(source.closed)
                        self.reply(build.return_value, status, body, mime)
                        self.assertEqual(self.proxy(None), (status, body, mime))

    @patch("urllib.request.build_opener")
    def test_escaped_password_in_a_serialized_json_string(self, build):
        hidden = r"\u0066\u0069xture"
        self.assertEqual(json.loads('"' + hidden + '"'), AUTH[1])
        for status in (200, 401):
            for value, blocked in ((hidden, True), (hidden[:-1] + "X", False)):
                with self.subTest(status=status, blocked=blocked):
                    body = json.dumps({"items": [{"note": value}]})
                    source = self.reply(build.return_value, status, body, "application/json")
                    if blocked:
                        with self.assertRaisesRegex(OSError, DENIED):
                            self.proxy(AUTH)
                    else:
                        self.assertEqual(self.proxy(AUTH), (status, body, "application/json"))
                    self.assertTrue(source.closed)

    @patch("urllib.request.build_opener")
    def test_console_and_trader_never_build_a_rejected_reply(self, build):
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            for status in (200, 401):
                with self.subTest(cls=cls.__name__, status=status), patch.object(
                    console, "build_proxy_result"
                ) as publish:
                    source = self.reply(build.return_value, status, r"\\u0066ixture", "text/plain")
                    with self.assertRaises(ConnectionError) as denied:
                        object.__new__(cls).execute_upstream_request(
                            environment="sandbox", signer=signer(auth=AUTH), torii_url=HOST,
                            mode="read", path=PATH)
                    self.assertEqual(str(denied.exception), "Torii request failed.")
                    publish.assert_not_called()
                    self.assertTrue(source.closed)

    @patch("urllib.request.build_opener")
    def test_fields_are_independent_and_public_near_matches_survive(self, build):
        for status in (200, 401):
            for body, mime in (("fix", "ture"), (r"\\u0066ixturX", "text/plain")):
                with self.subTest(status=status, body=body):
                    self.reply(build.return_value, status, body, mime)
                    self.assertEqual(self.proxy(AUTH), (status, body, mime))

    def test_sse_checks_each_line_before_write_including_eof(self):
        ready = b": connected\n"
        for route in ROUTES:
            for name, auth, hidden in fixtures():
                for ending in (b"", b"\r\ndata: after\n"):
                    with self.subTest(route=route, case=name, eof=not ending):
                        raw = ready + b"data: " + hidden.encode() + ending
                        for configured, expected in ((auth, ready), (None, raw)):
                            source = io.BytesIO(raw)
                            handler, _ = intercept(source, route, configured)
                            self.assertEqual(handler.wfile.getvalue(), expected)
                            self.assertTrue(source.closed)

    def test_sse_still_checks_decoded_history(self):
        for route in ROUTES:
            with self.subTest(route=route):
                first = br"data: fi\u0078" + b"\n"
                source = io.BytesIO(first + br"t\u0075re" + b"\n")
                handler, _ = intercept(source, route, ("reader", "fix\nture"))
                self.assertEqual(handler.wfile.getvalue(), first)
                self.assertTrue(source.closed)

    def test_scanner_errors_and_bounds_fail_closed(self):
        with patch.object(console, "MAX_UPSTREAM_RESPONSE_BYTES", 3):
            with self.assertRaisesRegex(OSError, "^upstream response could not be scanned$"):
                console.require_basic_free(AUTH, b"four")
        for failure in (console.ConfigError, ValueError):
            with patch.object(console, "assert_output_has_no_credentials", side_effect=failure("private")):
                with self.assertRaises(OSError) as denied:
                    console.require_basic_free(AUTH, b"ok")
                self.assertEqual(str(denied.exception), DENIED)
                self.assertTrue(denied.exception.__suppress_context__)

    def test_existing_token_checks_still_run_first(self):
        with patch.object(console, "require_basic_free") as fragments:
            for body in (AUTH[1], r'{"note":"fi\u0078ture"}', r"error: fi\u0078ture"):
                with self.assertRaisesRegex(OSError, DENIED):
                    console.reject_upstream_credential_echo(body, basic_auth=AUTH, request_payload=None)
            fragments.assert_not_called()

    def test_console_source_drift(self):
        source, model = responses.CONSOLE.read_text(), responses.MODEL.read_text()
        responses.check(source, model)
        start = source.index("def require_basic_free(")
        for old, new in (
            ("len(raw) > MAX_UPSTREAM_RESPONSE_BYTES", "False"),
            ('"web_login": login', '"web_login": ""'),
            ('"password": password', '"password": login'),
            ("protect_prefixes=True", "protect_prefixes=False"),
            ("except (ConfigError, ValueError):", "except ValueError:"),
            ('require_json_basic_free(login, response_text.encode("utf-8"))',
             'require_basic_free(login, response_text.encode("utf-8"))'),
            ('require_basic_free(login, (content_type or "").encode("utf-8"))', "pass"),
            ("for login in logins:", "for login in ():"),
            ("def reject_upstream_credential_echo(",
             "require_basic_free = None\ndef reject_upstream_credential_echo("),
        ):
            with self.subTest(expression=old):
                self.assertIn(old, source[start:])
                with self.assertRaises(ValueError):
                    responses.check(source[:start] + source[start:].replace(old, new, 1), model)

    def test_event_source_drift(self):
        source, upstream, model = (p.read_text() for p in (events.TRADER, events.CONSOLE, events.MODEL))
        events.check(source, upstream, model)
        for old, new in (
            ("contract_console.require_basic_free(login, line)", "pass"),
            ("require_basic_free(login, line)", "require_basic_free(login, tail)"),
            ("for login in logins:\n                    contract_console.require_basic_free",
             "if signer.private_key:\n                    contract_console.require_basic_free"),
            ("class TraderUiState:", "contract_console.require_basic_free = None\nclass TraderUiState:"),
            ('contract_console.require_basic_request_free(login, target, "text/event-stream")',
             "pass"),
            ("class TraderUiState:", "contract_console.require_basic_request_free = None\nclass TraderUiState:"),
        ):
            with self.subTest(expression=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    events.check(source.replace(old, new, 1), upstream, model)


if __name__ == "__main__":
    unittest.main()
