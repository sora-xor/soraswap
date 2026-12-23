# SPDX-License-Identifier: Apache-2.0
"""Offline Basic authentication checks on outgoing fields and request echoes."""
import base64
from dataclasses import replace
import io
import json
import unittest
from unittest.mock import Mock, patch
import urllib.parse

from test_event_stream import HOST, ROUTES, handler, signer, trader
from test_signer_wire import SIGNER
import serve_contract_console as console


AUTH = ("reader", "sample-only")
SPACED = ("reader", "plus + space")
HIDDEN = r"\u0073\u0061mple-only"
DENIED = "Basic credentials are not allowed in Torii request fields"
PATH = "/v1/contracts/activity"


class BasicRequests(unittest.TestCase):
    def setUp(self):
        self.build = self.enterContext(patch("urllib.request.build_opener"))
        self.headers = self.enterContext(patch.object(console, "canonical_account_request_headers"))
        self.sign = self.enterContext(patch.object(console, "sign_transaction_message_ed25519"))

    def proxy(self, *, path=PATH, query=None, payload=None, accept="application/json", auth=AUTH,
              canonical_signer=None):
        return console.proxy_torii_request(
            HOST, path, method="GET" if payload is None else "POST", payload=payload, query=query,
            accept=accept, timeout=1, basic_auth=auth, canonical_signer=canonical_signer,
            environment="fixture")

    def test_rejects_before_opening_or_signing(self):
        encoded = "".join(f"%{b:02x}" for b in AUTH[1].encode())
        basic = base64.b64encode(":".join(AUTH).encode()).decode()
        for name, fields in (
            ("path", {"path": "/v1/" + AUTH[1]}),
            ("literal percent", {"path": "/v1/word%2Fsample", "auth": ("reader", "word%2Fsample")}),
            ("percent path", {"path": "/v1/" + encoded}),
            ("query key", {"query": {AUTH[1]: "safe"}}),
            ("query list", {"query": {"cursor": ["safe", HIDDEN]}}),
            ("form", {"query": {"cursor": SPACED[1]}, "auth": SPACED}),
            ("accept", {"accept": "text/plain; marker=" + basic}),
            ("nested JSON", {"payload": {"a": [{"note": HIDDEN}]}}),
            ("field name", {"payload": {AUTH[1]: True}}),
            ("signed body", {"canonical_signer": replace(SIGNER, basic_auth=AUTH),
                             "path": "/v1/contracts/call",
                             "payload": {"authority": "alice", "note": HIDDEN}}),
        ):
            with self.subTest(name=name), self.assertRaises(ValueError) as denied:
                self.proxy(**fields)
            self.assertEqual(str(denied.exception), DENIED)
        self.build.assert_not_called()
        self.headers.assert_not_called()
        self.sign.assert_not_called()

    def test_sse_rejects_before_opening(self):
        for route in ROUTES:
            for auth, cursor in ((AUTH, HIDDEN), (SPACED, SPACED[1])):
                with self.subTest(route=route, form=auth == SPACED):
                    h = handler(route, signer(auth=auth), urllib.parse.urlencode({"cursor": cursor}))
                    h.do_GET()
                    h.send_response.assert_called_once_with(502)
                    self.assertEqual(json.loads(h.wfile.getvalue()),
                                     {"ok": False, "error": "SSE upstream unavailable"})
        self.build.assert_not_called()

    def test_detached_request_stops_before_simulation_and_preparation(self):
        upstream = Mock()
        for estimate in (False, True):
            result = console.execute_detached_contract_call(
                upstream, environment="fixture", signer=replace(SIGNER, basic_auth=AUTH), torii_url=HOST,
                request_payload={"authority": "alice", "payload": {"note": HIDDEN}},
                estimate_gas=estimate, timeout=1)
            self.assertFalse(result["ok"])
            self.assertEqual(result["error"], DENIED)
        upstream.assert_not_called()
        self.sign.assert_not_called()

    def test_detached_mutation_before_signature_is_rejected(self):
        def changed(repo, environment, binding, request, prepared, artifact):
            request["payload"]["note"] = HIDDEN
            return "0" * 64

        upstream = Mock(return_value={"ok": True, "response_json": {}})
        with (patch.object(console, "verify_local_call_intent", side_effect=changed),
              patch.object(console, "validate_contract_call_response", return_value={"signing_message": bytes(32)})):
            result = console.execute_detached_contract_call(
                upstream, environment="fixture", signer=replace(SIGNER, basic_auth=AUTH), torii_url=HOST,
                request_payload={"authority": "alice", "payload": {"note": "public"}}, timeout=1)
        self.assertFalse(result["ok"])
        self.assertEqual(result["error"], DENIED)
        upstream.assert_called_once()
        self.assertEqual(upstream.call_args.kwargs["mode"], "call-prepare")
        self.sign.assert_not_called()

    def test_public_request_preserves_bytes_and_intended_authorization(self):
        payload = {"note": r"\u0073\u0061mple-X", "text": "東京"}
        source = io.BytesIO(b"{}")
        source.status, source.headers = 200, {}
        self.build.return_value.open.return_value = source
        self.assertEqual(self.proxy(query={"cursor": "x + y"}, payload=payload), (200, "{}", None))
        request, = self.build.return_value.open.call_args.args
        self.assertEqual(request.full_url, HOST + PATH + "?cursor=x+%2B+y")
        encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(request.data, encoded)
        expected = base64.b64encode(":".join(AUTH).encode()).decode()
        self.assertEqual(request.get_header("Authorization"), "Basic " + expected)
        self.assertTrue(source.closed)

    def test_result_checks_the_visible_echo_including_skipped_query_fields(self):
        params = dict(environment="sandbox", signer=signer(auth=AUTH), torii_url=HOST,
                      mode="read", path=PATH, query=None, request_payload=None,
                      upstream_status=200, upstream_content_type="application/json", response_text="{}")
        skipped = {AUTH[1]: ""}
        self.assertEqual(console.encoded_query(skipped), "")
        for field, value in (
            ("query", skipped), ("query", {"cursor": HIDDEN}),
            ("request_payload", {"visible": [HIDDEN]}), ("path", "/v1/" + AUTH[1]),
            ("torii_url", "https://sample-only.invalid"), ("environment", AUTH[1]),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(ConnectionError, "^Torii request failed"):
                console.build_proxy_result(**{**params, field: value})
        public = console.build_proxy_result(**{**params, "request_payload": {"token": AUTH[1], "public": 3}})
        self.assertEqual(public["request"], {"token": "[redacted]", "public": 3})
        # This literal password appears only when the browser emits ASCII JSON.
        params.update(signer=signer(auth=("reader", r"\u96ea")), query={"visible": "雪"})
        with self.assertRaisesRegex(ConnectionError, "^Torii request failed"):
            console.build_proxy_result(**params)


if __name__ == "__main__":
    unittest.main()
