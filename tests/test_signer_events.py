# SPDX-License-Identifier: Apache-2.0
"""Offline signer and Basic-auth checks on both trader event routes."""

import base64
from dataclasses import replace
import io
import json
from pathlib import Path
import unittest
from unittest.mock import Mock, patch
import urllib.parse

from test_event_stream import AUTH, ROUTES, handler, intercept, signer, trader


# Synthetic seed bytes exercise the line boundary and both Base64 alphabets.
SEED = bytes(range(240, 254)) + b"A\n" + bytes(range(192, 208))
PUBLIC = bytes(range(32))
BINDING = replace(signer(auth=None), config_path=Path("unused"), authority="alice",
                  network_id="fixture", private_key="802620" + SEED.hex(),
                  public_key="ed0120" + PUBLIC.hex())
READY = b": connected\n"
AFTER = b"data: later\n"


class SignerEvents(unittest.TestCase):
    def setUp(self):
        for name in ("urlopen", "OpenerDirector.open"):
            self.enterContext(patch("urllib.request." + name, side_effect=AssertionError("live open")))

    def relay(self, frames, expected, *, binding=BINDING):
        for route in ROUTES:
            with self.subTest(route=route):
                source = io.BytesIO(READY + frames + AFTER)
                h, _ = intercept(source, route, binding=binding)
                h.send_response.assert_called_once_with(200)
                self.assertTrue(source.closed)
                self.assertEqual(h.wfile.getvalue(), READY + expected)

    def test_signer_and_basic_both_apply(self):
        mixed = SEED.hex()[:32].upper() + SEED.hex()[32:]
        escaped = mixed[:8] + "\\u%04x" % ord(mixed[8]) + mixed[9:]
        for word in (mixed, escaped):
            for auth in (None, AUTH):
                with self.subTest(escaped=word == escaped, basic=bool(auth)):
                    self.relay(b'data: {"note":"' + word.encode() + b'"}\n', b"",
                               binding=replace(BINDING, basic_auth=auth))
        self.relay(b"data: " + AUTH[1].encode() + b"\n", b"", binding=replace(BINDING, basic_auth=AUTH))
        public = b"data: " + PUBLIC.hex().encode() + b"\n"
        self.relay(public, public + AFTER, binding=replace(BINDING, basic_auth=AUTH))

    def test_raw_and_decoded_binary_match_across_lines(self):
        # The LF is a byte of the selected seed. The first line was already
        # delivered when the next line completed the match.
        for raw in (SEED, SEED.replace(b"A", br"\u0041")):
            left, right = raw.split(b"\n")
            prefix = b"data: " + left + b"\n"
            with self.subTest(escaped=raw != SEED):
                self.relay(prefix + right + b"\n", prefix)
                near = prefix + right[:-1] + b"!\n"
                self.relay(near, near + AFTER)

    def test_enclosing_base64_with_whitespace_longer_than_history(self):
        for offset in range(3):
            text = base64.urlsafe_b64encode(b"x" * offset + SEED + b"tail").rstrip(b"=")
            self.assertTrue(b"_" in text or b"-" in text)
            for gap in (b" " * 4096, br"\t" * 512):
                visible = b"data: " + text[:17] + b"\n" + (gap + b"\n") * 3
                with self.subTest(offset=offset, escaped=gap.startswith(b"\\")):
                    self.relay(visible + text[17:] + b"\n", visible)
                    near = visible + b"!" + text[17:] + b"\n"
                    self.relay(near, near + AFTER)

    def test_each_channel_keeps_its_own_suffix(self):
        tails = (b"",) * 4
        raw = decoded = compact = plain = b""
        for _ in range(4):
            line = br"\u0041-_ " * 32 + b"\n"
            tails = trader.checked_event_seeds(BINDING, tails, line)
            raw += line
            decoded += b"A-_ " * 32 + b"\n"
            compact += br"\u0041+/" * 32
            plain += b"A+/" * 32
            self.assertEqual(tails[:4], tuple(v[-256:] for v in (raw, decoded, compact, plain)))
            # After any slash the first code unit becomes literal. Future
            # escapes decode normally up to the next physical LF.
            expected = {(b"u0041+/" + b"A+/" * i)[-44:] for i in range(32)}
            self.assertEqual(set(tails[4:]), {x for x in expected if not plain.endswith(x)})

    def test_rejected_destination_and_basic_never_open(self):
        encoded = base64.b64encode(SEED).decode()
        split = encoded[:20] + " " + encoded[20:]
        for route in ROUTES:
            for field, cursor, auth in (
                ("raw", SEED.hex().upper(), None),
                ("percent", encoded, None),
                ("form", split, None),
                ("basic", "public", ("fixture", SEED.hex())),
            ):
                with self.subTest(route=route, field=field), patch.object(
                    trader.urllib.request, "build_opener"
                ) as build:
                    h = handler(route, replace(BINDING, basic_auth=auth),
                                urllib.parse.urlencode({"cursor": cursor}))
                    h.do_GET()
                    build.assert_not_called()
                    h.send_response.assert_called_once_with(502)
                    self.assertEqual(json.loads(h.wfile.getvalue()),
                                     {"ok": False, "error": "SSE upstream unavailable"})

    def test_short_write_ends_the_stream(self):
        for route in ROUTES:
            for count in (0, len(READY) - 1, None):
                with self.subTest(route=route, count=count):
                    source, sink = Mock(), Mock()
                    source.readline.side_effect = [READY, AFTER, b""]
                    sink.write.return_value = count
                    intercept(source, route, binding=BINDING, writer=sink)
                    source.readline.assert_called_once_with(trader.MAX_SSE_LINE_BYTES + 1)
                    sink.write.assert_called_once_with(READY)
                    sink.flush.assert_not_called()
                    source.close.assert_called_once()


if __name__ == "__main__":
    unittest.main()
