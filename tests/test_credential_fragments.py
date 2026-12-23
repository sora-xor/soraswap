# SPDX-License-Identifier: Apache-2.0
"""Check the credential guard against fresh whole-value scans of every slice."""
import base64
from dataclasses import replace
import io
from itertools import product
import json
from types import SimpleNamespace
import unittest
from unittest.mock import call, patch

from test_access_signers import ACTIVE, AUTH, HANDLERS, binding, emit
from test_event_stream import HOST, ROUTES, intercept
import secure_client_config as client
import serve_contract_console as console


def basic(password):
    return {"account": {}, "basic_auth": {"web_login": "example", "password": password}}


def private(seed):
    return {"account": {"private_key": "802620" + seed.hex()}}


def refused(data, raw, protected):
    try:
        client.assert_output_has_no_credentials(raw, data, secret_files=[], protect_prefixes=protected)
    except client.ConfigError as exc:
        if "credential material" not in str(exc):
            raise
        return True
    return False


def escaped(byte):
    return br"\u%04x" % byte


def hidden_hex(seed):
    mixed = seed.hex()[:32].upper().encode() + seed.hex()[32:].encode()
    # Only a decoder starting at the last digit of the first escape sees the
    # leading hex digit followed by the decoded second digit.
    return br"\u006" + mixed[:1] + escaped(mixed[1]) + mixed[2:]


class FragmentOracle(unittest.TestCase):
    def compare(self, data, fragments):
        # Increasing length makes this exhaustive in quadratic time. Each
        # proper slice is contained in one of the two shorter neighbors.
        expected = {}
        for part in fragments:
            if part in expected:
                continue
            blocked = refused(data, part, False)
            if part:
                blocked = blocked or expected[part[1:]] or expected[part[:-1]]
            self.assertEqual(refused(data, part, True), blocked,
                             f"fragment index {len(expected)}, length {len(part)}")
            expected[part] = blocked
        return expected

    def check_intervals(self, data, raw):
        intervals = (raw[i:i+n] for n in range(len(raw) + 1) for i in range(len(raw) + 1 - n))
        self.assertFalse(refused(data, raw, False))
        self.assertTrue(self.compare(data, intervals)[raw])

    def test_restart_tails_match_independent_suffix_reads(self):
        table = bytes.maketrans(b"-_", b"+/")
        for pieces in product((b" ", b"_", b"\\", br"\\", br"\t", br"\uDC03",
                               br"\uD83D", br"\u0041", b"Q" * 50), repeat=3):
            raw = b"".join(pieces) + b"\n"
            tails = {client._decode_output_escapes(raw[i+1:]).translate(
                table, b" \t\n\v\f\r")[-44:] for i, b in enumerate(raw) if b == 92}
            self.assertEqual(client.event_restart_tails(raw), tails - {b""})

    def test_all_short_strings(self):
        for password in ("n/", "n/\\"):
            with self.subTest(length=len(password)):
                strings = (bytes(word) for n in range(7) for word in product(b"\\n/A", repeat=n))
                expected = self.compare(basic(password), strings)
                self.assertTrue(expected[br"\n\/\n"])
                self.assertFalse(expected[br"\n\A\n"])

    def test_restarts_and_stops_inside_json_escapes(self):
        # The only failing whole-value interval in this record cuts both
        # escapes. A scan restricted to initial or terminal slices misses it.
        data = basic(r"AB\uD83D\uDE0")
        raw = br"\\u0041\u0042\uD83D\uDE03"
        hits = [(i, j) for i in range(len(raw)) for j in range(i+1, len(raw)+1)
                if refused(data, raw[i:j], False)]
        self.assertEqual(hits, [(1, len(raw)-1)])
        self.check_intervals(data, raw)
        for name, password, text in (
            ("paired", "😃Q", br"\\uD83D\uDE03\u0051"),
            ("unpaired", r"\uDE03Q", br"\uD83D\uDE03\u0051"),
            ("trailing low", r"\uDE03\uDE0FQ", br"\uD83D\uDE03\uDE0F\u0051"),
            ("decoded slash", r"\uDE03\uDC12Q", br"\uD83D\uDE03\u005cuDC12\u0051"),
            ("slashes", "A!", b"\\" * 24 + br"u0041\u0021"),
            ("malformed", "n/", br"\u00z\n\/\u123"),
            ("JSON string", "A!", json.dumps({"note": r"\u0041!"}).encode()),
            ("quoted", 'A"', br'\\u0041\"'),
        ):
            with self.subTest(case=name):
                self.check_intervals(basic(password), text)

    def test_long_backslash_run(self):
        data = basic("A!")
        slashes = b"\\" * 4096
        hidden = slashes + br"u0041\u0021"
        self.assertFalse(refused(data, hidden, False))
        self.assertTrue(refused(data, hidden[1:], False))
        self.assertTrue(refused(data, hidden, True))
        self.assertFalse(refused(data, slashes + br"u0041\u0022", True))

    def test_basic_authorization_token(self):
        password = "fixture-only"
        encoded = base64.b64encode(f"example:{password}".encode())
        self.check_intervals(basic(password), b"Basic \\" + escaped(encoded[0]) + encoded[1:])

    def test_binary_and_mixed_case_hex(self):
        seed = b"A" + bytes(range(176, 205)) + br"\u"
        self.assertEqual(len(seed), 32)
        self.check_intervals(private(seed), br"\\u0041" + seed[1:-2] + br"\u0042")
        self.check_intervals(private(seed), hidden_hex(seed))

    def test_enclosing_base64_with_json_and_whitespace(self):
        seed = b"\xf8" + bytes(range(223, 254))
        for offset in range(3):
            for encoder in (base64.b64encode, base64.urlsafe_b64encode):
                word = encoder(b"x" * offset + seed + b"tail")
                # Restart before the first significant Base64 character. The
                # seed also spans both literal and JSON-escaped whitespace.
                raw = (word[:offset] + b"\\" + escaped(word[offset]) +
                       word[offset+1:16] + b" \t" + br"\r\n" + word[16:])
                with self.subTest(offset=offset, alphabet=encoder.__name__):
                    self.check_intervals(private(seed), raw)


class FragmentReleases(unittest.TestCase):
    def test_console_response_and_mime(self):
        signer = binding("active", ACTIVE)
        word = hidden_hex(ACTIVE).decode()
        for text, mime in ((word, "text/plain"), ("ok", "text/plain; note=" + word)):
            with self.subTest(mime=len(mime)), self.assertRaisesRegex(ValueError, "signing key material"):
                console.reject_upstream_credential_echo(
                    text, content_type=mime, signer=signer, basic_auth=None, request_payload=None)

    def test_event_handlers_stop_before_releasing_the_line(self):
        signer = binding("active", ACTIVE)
        word = hidden_hex(ACTIVE)
        for route in ROUTES:
            for blocked, payload in ((True, word), (False, word[:-1] + b"!")):
                with self.subTest(route=route, blocked=blocked):
                    raw = b": ready\ndata: " + payload + b"\ndata: after\n"
                    source = io.BytesIO(raw)
                    handler, _ = intercept(source, route, binding=signer)
                    self.assertTrue(source.closed)
                    self.assertEqual(handler.wfile.getvalue(), b": ready\n" if blocked else raw)

    def test_sse_restart_across_escaped_whitespace_longer_than_history(self):
        seed = bytes([0]) + bytes(range(223, 254))
        signer = replace(binding("sandbox", seed, AUTH), torii_url=HOST)
        word = base64.urlsafe_b64encode(seed)
        hidden = br"\u006" + word[:1] + escaped(word[1]) + word[2:]
        self.assertFalse(refused(private(seed), hidden, False))
        self.assertTrue(refused(private(seed), hidden, True))
        visible = b"data: " + hidden[:28] + b"\n" + br"\t" * 300 + b"\n"
        for route in ROUTES:
            for blocked, separator in ((True, b""), (False, b"!")):
                with self.subTest(route=route, blocked=blocked):
                    raw = visible + separator + hidden[28:] + b"\n"
                    self.assertEqual(refused(private(seed), raw, True), blocked)
                    source = io.BytesIO(raw)
                    handler, _ = intercept(source, route, binding=signer)
                    self.assertTrue(source.closed)
                    self.assertEqual(handler.wfile.getvalue(), visible if blocked else raw)

    def test_access_log_checks_each_kind_of_credential(self):
        password = AUTH[1].encode()
        hidden = b"\\" + escaped(password[0]) + password[1:]
        for cls, state, name in HANDLERS:
            for kind, raw in (("key", hidden_hex(ACTIVE)), ("password", hidden)):
                with self.subTest(handler=name, kind=kind):
                    self.assertEqual(emit(cls, state, "/api/" + raw.decode(), True), "")

    def test_curl_repeated_target_checks_nonadjacent_outputs_before_writing(self):
        args = SimpleNamespace(targets=["one", "two", "one"], staged=range(6), status=0)
        word = hidden_hex(ACTIVE)
        for blocked, payload in ((True, word), (False, word[:-1] + b"!")):
            outputs = [payload[:13], b"!", payload[13:]]
            files = [b"out", b"err", b"HTTP/1.1 200 OK\r\n\r\n", *outputs]
            config = object()
            with (self.subTest(blocked=blocked), patch.object(client, "check_sent_auth"),
                  patch.object(client, "read_curl_file", side_effect=files),
                  patch.object(client, "write_curl_body") as body,
                  patch.object(client, "write_curl_bytes") as stream):
                result = client.release_curl_output(args, private(ACTIVE), config)
                if blocked:
                    self.assertEqual(result, 1)
                    body.assert_not_called()
                    stream.assert_not_called()
                else:
                    self.assertEqual(result, 0)
                    self.assertEqual(body.call_args_list, [call(t, b, config)
                                     for t, b in zip(args.targets, outputs, strict=True)])
                    self.assertEqual(stream.call_args_list, [call(1, b"out"), call(2, b"err")])


if __name__ == "__main__":
    unittest.main()
