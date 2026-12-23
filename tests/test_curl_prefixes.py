# SPDX-License-Identifier: Apache-2.0
"""Decoding a partially delivered diagnostic, using only synthetic input."""
import argparse
import base64
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_client_echo import evaluate, lean_codec

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import secure_client_config as client


def allows(token, raw, *, cuts):
    try:
        client.assert_output_has_no_credentials(
            raw, {"account": {"private_key": token}}, secret_files=[], protect_prefixes=cuts,
        )
    except client.ConfigError:
        return False
    return True


class CurlPrefixes(unittest.TestCase):
    def test_scan_equivalence(self):
        build_lean_modules("SoraSwap.SeedApproval")
        pair = br"\uD83D\uDe00"
        # Include a raw binary seed whose last byte is an escape introducer.
        seed = "802620" + (b"A" * 31 + b"\\").hex()
        # The final 11 bytes of this binary seed can appear only if a
        # reader stops one byte before completing the surrogate pair.
        wide = (b"\xff" + b"W" * 19 + b"A" + pair[:11]).hex()
        inline = "ed25519:802640" + wide + "bb" * 32
        mixed = b"\xff" + b"W" * 19 + br"\u0041" + pair
        block = base64.urlsafe_b64encode(b"xy" + bytes.fromhex(seed[6:]) + b"z")
        cases = [
            (seed, block[:15] + br"\n" + block[15:], False),
            (seed, block[:15] + br"\n!" + block[15:], True),
            ("802620" + wide, mixed, False),
            (inline, mixed, False),
            (inline, mixed[1:], True),
            (seed, b"A" * 30 + br"\u0041\t", False),
            (seed, b"A" * 29 + br"\u0041\t", True),
            ("a\\", br"\u0061\n", False),
            ("a\\", br"x\u0061X\n", True),
            ("a\\u", br"\u0061\u1234", False),
            ("a\\u12", br"\u0061\u12xz", False),
            ("a\\u12", br"\u0061\u13xz", True),
            ("a\\uD83D", br"\u0061\uD83D", False),
            ("a\\uD83D", br"\u0061\uD83D\u0000", False),
            ("a\\uD83D\\uDe00", br"\u0061" + pair, True),
            ("a\\uD83D\\uDe00", b"a" + pair, False),
            ("a\\", b"", True),
            ("\\", b"X", True),
            ("\\", b"\\", False),
            ("\n", b"\\n", False),
        ]
        for length in range(1, 12):
            token = "a" + pair[:length].decode()
            cases.append((token, b"\xff" + br"\u0061" + pair + b"\0", False))
            cases.append((token, br"\u0062" + pair, True))
        commands, expected = [], []
        tokens = list(dict.fromkeys(t for t, _, _ in cases))
        for token, raw, ok in cases:
            with self.subTest(size=len(raw), expected=ok):
                reference = all(allows(token, raw[:n], cuts=False) for n in range(len(raw)+1))
                self.assertEqual(reference, ok)
                self.assertEqual(allows(token, raw, cuts=True), reference)
                commands.append(f"trial {json.dumps(token)} {list(raw)}")
                expected.append(reference)
        actual = evaluate("""import SoraSwap.SeedApproval
open SoraSwap
def codecs : ResponseTokens.Codecs := """ + lean_codec(tokens) + """
def trial (token : String) (bs : Privacy.Bytes) :=
  SeedApproval.guard codecs ⟨some token,none,[]⟩ bs
#eval [""" + ",\n".join(commands) + "]\n")
        self.assertEqual(actual, expected)

    def test_dispatch_before_open(self):
        build_lean_modules("SoraSwap.SeedDispatch")
        token = "a\\"
        first, second = br"\u0061", br"\n"
        bad_headers = b"HTTP/2 200\r\nx-iroha-fanout-routes-failed: 1\r\n"
        cases = [
            (first + second, b"", [], b"", 0, 1),
            (first, second, [], b"", 7, 1),
            (b"", b"", [("A", first), ("B", b"-"), ("A", second)], b"", 0, 1),
            (second, b"", [("A", first)], b"", 0, 1),
            (first, second, [("A", b"\\")], b"", 0, 1),
            (b"", b"", [("A", b"\\"), ("B", first + second)], b"", 0, 1),
            (first, second, [], bad_headers, 0, 3),
            (first, second, [], bad_headers, 7, 1),
            (b"tail", second, [("A", first), ("B", b"-"), ("A", b"x")], b"", 0, 0),
        ]
        commands, expected = [], []
        for stdout, stderr, bodies, headers, status, result in cases:
            files = [stdout, stderr, headers] + [b for _, b in bodies]
            paths = [p for p, _ in bodies]
            args = argparse.Namespace(staged=range(len(files)), targets=paths, status=status)
            with (self.subTest(paths=paths, result=result),
                  patch.object(client.os, "fdopen", return_value=io.BytesIO(b"\n")),
                  patch.object(client, "read_curl_file", side_effect=files),
                  patch.object(client, "write_curl_body") as body,
                  patch.object(client, "write_curl_bytes") as stream):
                code = client.release_curl_output(args, {"account": {"private_key": token}}, None)
                self.assertEqual(code, result)
                if code:
                    body.assert_not_called()
                    stream.assert_not_called()
                else:
                    self.assertEqual([call.args[:2] for call in body.call_args_list], bodies)
                    self.assertEqual([call.args for call in stream.call_args_list], [(1, stdout), (2, stderr)])
            chunks = [f"(true,{list(b)})" for b in files]
            capture = "⟨" + ",".join(chunks[:3]) + ",[" + ",".join(chunks[3:]) + "]⟩"
            commands.append(f"(SeedDispatch.dispatch {json.dumps(paths)} c k (some [10]) {capture} "
                            f"{str(status == 0).lower()} {str(client.complete_fanout(headers)).lower()}).isSome")
            expected.append(result == 0)
        actual = evaluate("""import SoraSwap.SeedDispatch
open SoraSwap
def c : ResponseTokens.Codecs := """ + lean_codec([token]) + """
def k : ClientEcho.Credentials := ⟨some """ + json.dumps(token) + """,none,[]⟩
#eval [""" + ",\n".join(commands) + "]\n")
        self.assertEqual(actual, expected)
