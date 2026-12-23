# SPDX-License-Identifier: Apache-2.0
"""Exercise the browser handlers with several synthetic signer profiles offline."""

import base64
import io
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch
import urllib.error
import urllib.parse

from test_access_signers import ACTIVE, AUTH, HANDLERS, IDLE, LITERAL, PUBLIC, binding, console, trader


URL = "https://example.invalid"
ACTIVITY = "/v1/contracts/activity"
VIEW = "/v1/contracts/view"
STREAMS = ("/api/events/sse", "/api/contracts/events/sse")
MULTILINE = ("fixture-user", "first segment\nnext segment")
MIXED = IDLE.hex()[:32].upper() + IDLE.hex()[32:]
ENCLOSED = base64.urlsafe_b64encode(b"x" + IDLE + b"tail").rstrip(b"=")


def basic(auth):
    return "Basic " + base64.b64encode(":".join(auth).encode()).decode()


def escaped(token):
    # JSON serialization adds a further layer of escaping to these backslashes.
    return "".join("\\u%04x" % ord(c) for c in token[:2]) + token[2:]


MARKERS = (("idle-key", MIXED), ("idle-password", AUTH[1]), ("idle-basic", basic(AUTH).removeprefix("Basic ")))


def handler(cls, state):
    profiles = {
        "active": binding("active", ACTIVE, LITERAL),
        "idle": binding("idle", IDLE),
        "reader": binding("reader", basic=AUTH),
        "multiline": binding("multiline", basic=MULTILINE),
    }
    h = object.__new__(cls)
    h.server = SimpleNamespace(state=state(Path("unused"), profiles))
    h.wfile = io.BytesIO()
    h.send_response, h.send_header, h.end_headers = Mock(), Mock(), Mock()
    return h


def proxy(h, env, *, path=ACTIVITY, payload=None, query=None):
    _, signer, url = h.resolve_proxy_environment(env)
    return h.execute_upstream_request(
        environment=env, signer=signer, torii_url=url, mode="view" if path == VIEW else "read",
        path=path, query=query, request_payload=payload, timeout=1,
    )


class ProfileCredentials(unittest.TestCase):
    def setUp(self):
        # Leave both environment resolvers intact and replace only deployment I/O.
        self.enterContext(patch.object(console.ContractConsoleState, "load_environment",
                                       lambda _, name: {"name": name, "torii_url": URL}))
        for method in ("urlopen", "OpenerDirector.open"):
            self.enterContext(patch("urllib.request." + method, side_effect=AssertionError("live open")))
        self.opener = self.enterContext(patch("urllib.request.build_opener")).return_value
        self.sign = self.enterContext(patch.object(console, "build_account_request_headers",
                                                    return_value={"X-Iroha-Signature": "synthetic"}))
        self.enterContext(patch.object(console, "sign_transaction_message_ed25519",
                                       side_effect=AssertionError("unexpected transaction signature")))

    def reply(self, body=b"{}", mime="application/json", error=False):
        self.opener.open.reset_mock()
        self.sign.reset_mock()
        stream = io.BytesIO(body)
        stream.status, stream.headers = 200, {"Content-Type": mime}
        self.opener.open.return_value = stream
        self.opener.open.side_effect = (
            urllib.error.HTTPError(URL, 403, "fixture", stream.headers, stream) if error else None
        )
        return stream

    def test_active_signed_request_and_unbound_public_read(self):
        payload = {"authority": "alice", "payload": {"note": "東京", "public": PUBLIC.hex()}}
        for cls, state, label in HANDLERS:
            with self.subTest(server=label):
                h = handler(cls, state)
                self.reply(b'{"result":42}')
                result = proxy(h, "active", path=VIEW, payload=payload)
                self.assertEqual(result["response_json"], {"result": 42})
                self.sign.assert_called_once()
                self.assertEqual(self.sign.call_args.kwargs["private_key"], "802620" + ACTIVE.hex())
                self.opener.open.assert_called_once()
                req = self.opener.open.call_args.args[0]
                self.assertEqual(req.get_header("Authorization"), basic(LITERAL))
                self.assertEqual(req.data, self.sign.call_args.kwargs["body"])
                self.assertEqual(json.loads(req.data), payload)
                self.reply()
                self.assertTrue(proxy(h, "unbound", query={"cursor": "public"})["ok"])
                self.sign.assert_not_called()
                self.opener.open.assert_called_once()
                read = self.opener.open.call_args.args[0]
                self.assertEqual(read.full_url, URL + ACTIVITY + "?cursor=public")
                self.assertIsNone(read.get_header("Authorization"))
                stream = self.reply(b'{"error":"access denied"}', error=True)
                rejected = proxy(h, "active")
                self.assertTrue(stream.closed)
                self.assertEqual(rejected["upstream_status"], 403)
                self.assertEqual(rejected["response_json"], {"error": "access denied"})

    def test_registry_is_for_scanning_only(self):
        for cls, state, label in HANDLERS:
            with self.subTest(server=label):
                h = handler(cls, state)
                registry = h.state.signers
                registry["alias"] = registry["active"]
                before = registry["active"]
                _, selected = h.state.resolve_environment("active")
                _, read = h.state.resolve_environment("unbound")
                self.assertIs(before, registry["active"])
                self.assertEqual(before, selected)
                self.assertEqual(console.signer_snapshot(before), console.signer_snapshot(selected))
                self.assertFalse(read.can_call)
                self.assertFalse(read.can_authenticate_requests)
                self.assertIsNone(read.basic_auth)
                for resolved in (selected, read):
                    self.assertCountEqual(console.protected_keys(resolved),
                                          ["802620" + ACTIVE.hex(), "802620" + IDLE.hex()])
                    self.assertCountEqual(console.protected_logins(resolved), [AUTH, LITERAL, MULTILINE])
                    visible = repr(resolved) + json.dumps(console.signer_snapshot(resolved))
                    for value in (*console.protected_keys(resolved), AUTH[1], LITERAL[1]):
                        self.assertNotIn(value, visible)
                self.assertEqual(console.protected_keys(before), (before.private_key,))

    def test_public_word_matching_a_short_password_is_still_blocked(self):
        for cls, state, label in HANDLERS:
            with self.subTest(server=label):
                h = handler(cls, state)
                h.state.signers["short"] = binding("short", basic=("demo", "pass"))
                console.json_response(h, 400, {"error": "passwords are private"})
                self.assertEqual(h.wfile.getvalue(), b"")
                h.send_response.assert_called_once_with(502)

    def test_request_rejected_before_signing_or_dispatch(self):
        for cls, state, label in HANDLERS:
            h = handler(cls, state)
            for kind, token in MARKERS:
                payload = {"authority": "alice", "payload": {"note": escaped(token)}}
                for env, path, body, query in (
                    ("active", VIEW, payload, None),
                    ("unbound", ACTIVITY, payload, None),
                    ("active", ACTIVITY, None, {"cursor": token}),
                    ("unbound", ACTIVITY, None, {"cursor": token}),
                ):
                    with self.subTest(server=label, kind=kind, env=env, path=path, post=bool(body)):
                        self.reply()
                        with self.assertRaisesRegex(ConnectionError, "^Torii request failed\\.$"):
                            proxy(h, env, path=path, payload=body, query=query)
                        self.sign.assert_not_called()
                        self.opener.open.assert_not_called()

    def test_detached_call_rejected_before_simulation_or_preparation(self):
        for cls, state, label in HANDLERS:
            _, signer, url = handler(cls, state).resolve_proxy_environment("active")
            for kind, token in MARKERS:
                with self.subTest(server=label, kind=kind):
                    dispatch = Mock(return_value={"ok": False})
                    result = console.execute_detached_contract_call(
                        dispatch, environment="active", signer=signer, torii_url=url,
                        request_payload={"authority": "alice", "entrypoint": "transfer",
                                         "payload": {"note": escaped(token)}},
                        estimate_gas=True, timeout=1,
                    )
                    dispatch.assert_not_called()
                    self.assertFalse(result["ok"])
                    self.assertNotIn(token, result["error"])

    def test_browser_query_echo_omitted_from_wire(self):
        for cls, state, label in HANDLERS:
            for env in ("active", "unbound"):
                for kind, token in MARKERS:
                    with self.subTest(server=label, env=env, kind=kind):
                        query = {token: ""}
                        self.assertEqual(console.encoded_query(query), "")
                        self.reply()
                        with self.assertRaisesRegex(ConnectionError, "^Torii request failed\\.$"):
                            proxy(handler(cls, state), env, query=query)

    def test_reply_fields_on_success_and_http_error(self):
        for cls, state, label in HANDLERS:
            h = handler(cls, state)
            for env in ("active", "unbound"):
                for kind, token in MARKERS:
                    for field, body, mime in (
                        ("json", json.dumps({"items": [{"note": escaped(token)}]}).encode(), "application/json"),
                        ("mime", b"{}", "application/json; note=" + token),
                    ):
                        for error in (False, True):
                            with self.subTest(server=label, env=env, kind=kind, field=field, error=error):
                                stream = self.reply(body, mime, error)
                                with self.assertRaisesRegex(ConnectionError, "^Torii request failed\\.$"):
                                    proxy(h, env)
                                self.assertTrue(stream.closed)

    def test_parser_errors_never_reflect_request_text(self):
        for cls, state, label in HANDLERS:
            for text in (MIXED, "fixture-secret"):
                for code, request in ((501, f"{text} / HTTP/1.1"), (400, f"GET / HTTP/{text}")):
                    with self.subTest(server=label, code=code):
                        h = object.__new__(cls)
                        h.server = handler(cls, state).server
                        h.connection = SimpleNamespace(getsockname=lambda: ("127.0.0.1", 4274))
                        h.rfile = io.BytesIO((request + "\r\nHost: 127.0.0.1:4274\r\n\r\n").encode())
                        h.wfile = io.BytesIO()
                        with patch.object(h, "log_message"):
                            h.handle_one_request()
                        headers, body = h.wfile.getvalue().split(b"\r\n\r\n")
                        self.assertIn(f" {code} ".encode(), headers)
                        self.assertNotIn(text.encode(), headers)
                        self.assertEqual(body, b"")
                        self.assertTrue(h.close_connection)

    def test_local_json_response_suppresses_whole_document(self):
        for cls, state, label in HANDLERS:
            with self.subTest(server=label, kind="public"):
                h = handler(cls, state)
                public = {"ok": True, "accounts": [PUBLIC.hex(), "東京"]}
                console.json_response(h, 200, public)
                h.send_response.assert_called_once_with(200)
                self.assertEqual(json.loads(h.wfile.getvalue()), public)
            for kind, token in MARKERS:
                with self.subTest(server=label, kind=kind):
                    h = handler(cls, state)
                    console.json_response(h, 404, {"ok": False, "error": escaped(token)})
                    h.send_response.assert_called_once_with(502)
                    h.send_header.assert_any_call("Content-Length", "0")
                    self.assertEqual(h.wfile.getvalue(), b"")

    def events(self, route, env, *, cursor="public", body=b""):
        h = handler(trader.TraderUiHandler, trader.TraderUiState)
        h.path = route + "?" + urllib.parse.urlencode({"environment": env, "cursor": cursor})
        stream = self.reply(body, "text/event-stream")
        h.do_GET()
        if self.opener.open.called:
            self.assertTrue(stream.closed)
        return h

    def test_stream_cursor_and_safe_basic_header(self):
        for route in STREAMS:
            with self.subTest(route=route, kind="public"):
                frames = b"data: public\n\n"
                h = self.events(route, "active", body=frames)
                self.assertEqual(h.wfile.getvalue(), frames)
                self.opener.open.assert_called_once()
                req = self.opener.open.call_args.args[0]
                self.assertEqual(req.get_header("Authorization"), basic(LITERAL))
            for env in ("active", "unbound"):
                for kind, token in MARKERS:
                    with self.subTest(route=route, env=env, kind=kind):
                        h = self.events(route, env, cursor=token)
                        self.opener.open.assert_not_called()
                        h.send_response.assert_called_once_with(502)

    def test_stream_stops_before_line_completing_idle_credential(self):
        prefix = b"data: " + ENCLOSED[:17] + b"\n" + b" " * 1024 + b"\n"
        left, right = MULTILINE[1].encode().split(b"\n")
        ready = b": connected\n"
        for route in STREAMS:
            for env in ("active", "unbound"):
                for kind, visible, blocked in (
                    ("idle-key", prefix, ENCLOSED[17:]),
                    ("idle-password", b"data: " + left + b"\n", right),
                    ("idle-basic", b"", b"data: " + escaped(basic(AUTH)).encode()),
                ):
                    with self.subTest(route=route, env=env, kind=kind):
                        body = ready + visible + blocked + b"\ndata: later\n"
                        h = self.events(route, env, body=body)
                        h.send_response.assert_called_once_with(200)
                        self.assertEqual(h.wfile.getvalue(), ready + visible)


if __name__ == "__main__":
    unittest.main()
