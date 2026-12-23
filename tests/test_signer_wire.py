# SPDX-License-Identifier: Apache-2.0
"""Exercise both browser proxies with synthetic bytes and no signing or network I/O."""

import base64
from dataclasses import replace
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock
import urllib.error

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import serve_contract_console as console
import serve_trader_ui as trader


URL = "https://fixture.invalid"
DENIED = "signing key material is not allowed on the Torii wire"
SEED = bytes(range(192, 224))
PUBLIC = bytes(range(32))
HIDDEN_SEED = r"\u0063\u0030" + SEED.hex()[2:]
SIGNER = console.SignerBinding(
    environment="fixture", config_path=Path("unused"), authority="alice",
    torii_url=URL, network_id="fixture", private_key="802620" + SEED.hex(),
    public_key="ed0120" + PUBLIC.hex(), basic_auth=None, warnings=[],
)


class SignerWireTests(unittest.TestCase):
    def setUp(self):
        self.headers = self.enterContext(mock.patch.object(console, "build_account_request_headers",
                                                           return_value={}))
        self.sign = self.enterContext(mock.patch.object(console, "sign_transaction_message_ed25519",
                                                        side_effect=AssertionError("unexpected signature")))
        self.opener = self.enterContext(mock.patch.object(console.urllib.request, "build_opener")).return_value
        self.reply(b"{}")

    def reply(self, body, mime="application/json", *, error=False):
        headers = {"Content-Type": mime}
        if error:
            stream = io.BytesIO(body)
            self.opener.open.side_effect = urllib.error.HTTPError(URL, 400, "error", headers, stream)
            return stream
        self.opener.open.side_effect = None
        response = self.opener.open.return_value.__enter__.return_value
        response.status, response.headers = 200, headers
        response.read.return_value = body

    def proxy(self, path, *, payload=None, query=None):
        return console.proxy_torii_request(
            URL, path, method="GET" if payload is None else "POST", payload=payload, query=query,
            basic_auth=None, timeout=1, canonical_signer=SIGNER, environment="fixture",
        )

    def test_binary_hex_and_embedded_base64(self):
        mixed = SEED.hex()[:32].upper() + SEED.hex()[32:]
        forms = [SEED, mixed.encode(), base64.b64encode(SEED).rstrip(b"=")]
        for offset in range(3):
            encoded = base64.urlsafe_b64encode(b"x" * offset + SEED + b"tail")
            forms.append(encoded[:15] + b"\t\n" + encoded[15:])
        for index, form in enumerate(forms):
            with self.subTest(index=index):
                with self.assertRaises(ValueError) as failed:
                    console.require_seed_free(SIGNER, b"prefix:" + form + b":suffix")
                self.assertEqual(str(failed.exception), DENIED)
        console.require_seed_free(SIGNER, PUBLIC)

    def test_canonical_signer_checks_actual_body(self):
        for marker in (SEED.hex(), HIDDEN_SEED):
            body = json.dumps({"note": marker}).encode()
            with self.assertRaises(ValueError) as failed:
                console.canonical_account_request_headers(
                    SIGNER, method="POST", request_url=URL + "/v1/contracts/view", body=body)
            self.assertEqual(str(failed.exception), DENIED)
        self.headers.assert_not_called()

    def test_two_escaped_digits_in_nested_request_and_reply_strings(self):
        self.assertEqual(json.loads('"' + HIDDEN_SEED + '"'), SEED.hex())
        payload = {"authority": "alice", "items": [{"note": HIDDEN_SEED}]}
        for auth in (None, ("reader", "sample-only")):
            selected = replace(SIGNER, basic_auth=auth)
            for path in ("/v1/contracts/view", "/v1/contracts/activity"):
                with self.subTest(basic=bool(auth), path=path), self.assertRaisesRegex(ValueError, DENIED):
                    console.proxy_torii_request(
                        URL, path, method="POST", payload=payload, query=None, basic_auth=auth,
                        canonical_signer=selected, timeout=1, environment="fixture")
        self.opener.open.assert_not_called()
        self.headers.assert_not_called()
        for error in (False, True):
            self.reply(json.dumps(payload).encode(), error=error)
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, DENIED):
                self.proxy("/v1/contracts/activity")
        public = json.dumps({"visible": HIDDEN_SEED[:-1] + "!"}).encode()
        self.reply(public)
        self.assertEqual(self.proxy("/v1/contracts/activity")[1], public.decode())

    def test_visible_echo_including_query_keys_omitted_on_the_wire(self):
        skipped = {SEED.hex(): ""}
        self.assertEqual(console.encoded_query(skipped), "")
        for auth in (None, ("reader", "sample-only")):
            fields = dict(environment="fixture", signer=replace(SIGNER, basic_auth=auth), torii_url=URL,
                          path="/v1/contracts/activity", mode="read", upstream_status=200,
                          upstream_content_type="application/json", response_text="{}")
            for query, request in ((skipped, None), ({"cursor": HIDDEN_SEED}, None),
                                   (None, {"items": [{"note": HIDDEN_SEED}]})):
                with self.subTest(basic=bool(auth), query=bool(query)), self.assertRaises(ConnectionError) as failed:
                    console.build_proxy_result(**fields, query=query, request_payload=request)
                self.assertEqual(str(failed.exception), "Torii request failed.")
            visible = console.build_proxy_result(
                **fields, query={"cursor": "ok"}, request_payload={"private_key": SEED.hex(), "note": PUBLIC.hex()})
            self.assertEqual(visible["request"], {"private_key": "[redacted]", "note": PUBLIC.hex()})

    def test_oversized_scan_fails_closed_with_the_same_error(self):
        with mock.patch.object(console, "MAX_UPSTREAM_RESPONSE_BYTES", 8):
            console.require_seed_free(SIGNER, b"x" * 8)
            with self.assertRaises(ValueError) as failed:
                console.require_seed_free(SIGNER, b"x" * 9)
        self.assertEqual(str(failed.exception), DENIED)
        self.assertTrue(failed.exception.__suppress_context__)

    def test_form_query_preserves_whitespace_in_embedded_seed(self):
        word = base64.urlsafe_b64encode(b"x" + SEED + b"y").decode()
        with self.assertRaisesRegex(ValueError, DENIED):
            self.proxy("/v1/contracts/activity", query={"cursor": word[:13] + " " + word[13:]})
        self.opener.open.assert_not_called()

    def test_percent_decoded_path_and_request_headers(self):
        encoded = "".join(f"%{byte:02x}" for byte in SEED.hex().encode())
        for where in ("path", "accept", "basic"):
            with self.subTest(where=where):
                path = "/v1/contracts/" + (encoded if where == "path" else "activity")
                accept = "text/plain; note=" + SEED.hex() if where == "accept" else "application/json"
                auth = ("alice", SEED.hex()) if where == "basic" else None
                with self.assertRaises(ValueError) as failed:
                    console.proxy_torii_request(
                        URL, path, method="GET", payload=None, query=None, basic_auth=auth,
                        accept=accept, timeout=1, canonical_signer=SIGNER, environment="fixture")
                self.assertEqual(str(failed.exception), DENIED)
        self.opener.open.assert_not_called()

    def test_signed_and_unsigned_payloads_and_request_url_stop_before_dispatch(self):
        payload = {"authority": "alice", "payload": [{"note": base64.b64encode(SEED).decode()}]}
        for path in sorted(console.CANONICAL_ACCOUNT_AUTH_PATHS | {"/v1/contracts/activity"}):
            with self.subTest(path=path):
                with self.assertRaises(ValueError) as failed:
                    self.proxy(path, payload=payload)
                self.assertEqual(str(failed.exception), DENIED)
        with self.assertRaises(ValueError) as failed:
            self.proxy("/v1/contracts/activity", query={"cursor": SEED.hex().upper()})
        self.assertEqual(str(failed.exception), DENIED)
        self.headers.assert_not_called()
        self.opener.open.assert_not_called()

    def test_both_proxies_allow_the_public_key_and_preserve_signed_bytes(self):
        payload = {"authority": "alice", "payload": {"note": "東京", "public_key_hex": PUBLIC.hex()}}
        expected = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
        self.reply(json.dumps({"id": PUBLIC.hex()}).encode())
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            with self.subTest(handler=cls.__name__):
                result = object.__new__(cls).execute_upstream_request(
                    environment="fixture", signer=SIGNER, torii_url=URL, mode="view",
                    path="/v1/contracts/view", request_payload=payload)
                self.assertTrue(result["ok"])
                self.assertEqual(result["response_json"], {"id": PUBLIC.hex()})
                self.assertEqual(self.headers.call_args.kwargs["body"], expected)
                self.assertEqual(self.opener.open.call_args.args[0].data, expected)
        self.assertEqual(self.headers.call_count, 2)
        self.assertEqual(self.opener.open.call_count, 2)

    def test_reply_body_and_mime_on_success_and_http_error(self):
        # Escape the first hex digit, so an exact raw-text search misses the seed.
        digits = SEED.hex()
        escaped = "\\u%04x" % ord(digits[0]) + digits[1:]
        for error in (False, True):
            for where in ("body", "mime"):
                with self.subTest(error=error, where=where):
                    body = ('{"note":"' + escaped + '"}').encode() if where == "body" else b"{}"
                    mime = "application/json" if where == "body" else "text/plain; note=" + escaped
                    stream = self.reply(body, mime, error=error)
                    with self.assertRaises(ValueError) as failed:
                        self.proxy("/v1/contracts/activity")
                    self.assertEqual(str(failed.exception), DENIED)
                    if error:
                        self.assertTrue(stream.closed)

    def test_neither_browser_proxy_returns_a_rejected_reply(self):
        self.reply(json.dumps({"message": SEED.hex()}).encode())
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            with self.subTest(handler=cls.__name__), mock.patch.object(console, "build_proxy_result") as build:
                with self.assertRaises(ConnectionError) as failed:
                    object.__new__(cls).execute_upstream_request(
                        environment="fixture", signer=SIGNER, torii_url=URL, mode="read",
                        path="/v1/contracts/activity")
                self.assertEqual(str(failed.exception), "Torii request failed.")
                self.assertTrue(failed.exception.__suppress_context__)
                build.assert_not_called()

    def test_detached_stops_before_simulation_or_preparation(self):
        upstream = mock.Mock(side_effect=AssertionError("unexpected dispatch"))
        for estimate in (False, True):
            with self.subTest(estimate=estimate):
                result = console.execute_detached_contract_call(
                    upstream, environment="fixture", signer=SIGNER, torii_url=URL,
                    request_payload={"authority": "alice", "payload": {"note": SEED.hex()}},
                    timeout=1, estimate_gas=estimate)
                self.assertFalse(result["ok"])
                self.assertEqual(result["error"], DENIED)
        upstream.assert_not_called()
        self.sign.assert_not_called()

    def test_detached_rechecks_after_local_intent_verification(self):
        def changed(repo, environment, signer, request, prepared, artifact):
            request["payload"]["note"] = SEED.hex()
            return "0" * 64

        upstream = mock.Mock(return_value={"ok": True, "response_json": {}})
        with mock.patch.object(console, "verify_local_call_intent", side_effect=changed) as verify, \
                mock.patch.object(console, "validate_contract_call_response",
                                  return_value={"signing_message": b"x" * 32}):
            result = console.execute_detached_contract_call(
                upstream, environment="fixture", signer=SIGNER, torii_url=URL,
                request_payload={"authority": "alice", "payload": {"note": "public"}}, timeout=1)
        self.assertFalse(result["ok"])
        self.assertEqual(result["error"], DENIED)
        verify.assert_called_once()
        upstream.assert_called_once()
        self.assertEqual(upstream.call_args.kwargs["mode"], "call-prepare")
        self.sign.assert_not_called()


if __name__ == "__main__":
    unittest.main()
