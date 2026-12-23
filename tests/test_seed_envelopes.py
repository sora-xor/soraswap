# SPDX-License-Identifier: Apache-2.0
"""Synthetic signing seeds surrounded by other bytes in encoded output."""
import argparse
import base64
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from test_client_echo import evaluate, scan_cli

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_client_echo as proof
import secure_client_config as client


SEED = bytes((249 + 67 * i) % 256 for i in range(32))
TOKEN = "802620" + SEED.hex()
PAIR = "ed25519:802640" + SEED.hex().upper() + bytes(range(32)).hex()
SUPPRESSED = "^command output contained credential material and was suppressed$"


def significant(before, seed, after):
    """Retain the six-bit groups sharing at least one bit with the seed."""
    message = base64.b64encode(before + seed + after)
    start = len(before) * 8 // 6
    end = ((len(before) + len(seed)) * 8 + 5) // 6
    return message[start:end]


def found(raw):
    return client._contains_signing_seed(TOKEN, raw, client._decode_output_escapes(raw))


def escaped(word):
    # A single decode restores URL-safe data with wrapping whitespace.
    return br"\r\n".join(fr"\u{c:04x}".encode("ascii") for c in word)


class SeedEnvelopes(unittest.TestCase):
    def test_lean_boundary_patterns(self):
        expected = {significant(bytes([left]) * n, SEED, bytes([right]))
                    for n in range(3) for left in range(16) for right in range(0, 256, 16)}
        actual = evaluate("""
import SoraSwap.SeedScreen
open SoraSwap
def key : SigningBoundary.Seed := ⟨""" + str(list(SEED)) + """, by decide⟩
#eval (SeedFraming.patterns key).map (List.map UInt8.toNat)
""")
        self.assertEqual(len(actual), 264)
        self.assertEqual({bytes(row) for row in actual}, expected)

    def test_lean_fresh_decode(self):
        probes = []
        for n in range(3):
            container = bytes(range(n)) + SEED + b"trailer"
            for encode in (base64.b64encode, base64.urlsafe_b64encode):
                word = encode(container).rstrip(b"=")
                wrapped = word[:17] + b" \t\r\n\f\v" + word[17:]
                exact = significant(bytes(range(n)), SEED, b"trailer")
                probes.extend((wrapped, escaped(word), b"\x80" + word, exact[:-1], exact[1:]))
        expected = [not found(raw) for raw in probes]
        self.assertEqual(expected.count(True), 12)
        actual = evaluate(f"""
import SoraSwap.SeedScreen
open SoraSwap
def probes : List (List UInt8) := {list(map(list, probes))}
#eval probes.map (SeedScreen.clean ["{TOKEN}"])
""")
        self.assertEqual(actual, expected)

    def test_all_neighbour_bits(self):
        # Independently vary the bits shared with the leading and trailing
        # symbols. Include unrelated nonzero bytes outside those symbols.
        for offset in range(3):
            words = set()
            for left in range(16):
                before = b"abc" + bytes([0xac, 0xd0 | left])[2-offset:]
                for right in range(16):
                    after = bytes([(right << 4) | 5]) + b"trailing"
                    words.add(significant(before, SEED, after))
            self.assertEqual(len(words), (4, 4, 256)[offset])
            for word in sorted(words):
                self.assertTrue(found(word))
                url = word.translate(bytes.maketrans(b"+/", b"-_"))
                self.assertTrue(found(b"%" + url + b"%"))
                self.assertFalse(client.public_key_role_ok(url.decode("ascii"), PAIR))

    def test_wrapping_and_one_decode(self):
        for before in (b"", b"x", b"ab"):
            for after in (b"", b"y", b"yz"):
                binary = before + SEED + after
                for encode in (base64.b64encode, base64.urlsafe_b64encode):
                    word = encode(binary)
                    bare = word.rstrip(b"=")
                    for raw in (word, bare, b" \t\n\v\f\r".join(bytes([c]) for c in bare), escaped(bare)):
                        with self.subTest(prefix=len(before), suffix=len(after), encoder=encode.__name__):
                            self.assertTrue(found(raw))
                            with self.assertRaisesRegex(client.ConfigError, SUPPRESSED):
                                client.assert_output_has_no_credentials(
                                    raw, {"account": {"private_key": " " + PAIR + " "}},
                                    secret_files=[], protect_prefixes=True)
                    self.assertFalse(client.public_key_role_ok(escaped(bare).decode("ascii"), TOKEN))

    def test_boundaries_require_the_complete_seed(self):
        # The 30-byte prefilter can still match after one significant
        # bit in the first or last character has changed.
        for offset in range(3):
            before, after = b"ab"[:offset], b"\xf9"
            word = significant(before, SEED, after)
            first = bytes([SEED[0] ^ 128]) + SEED[1:]
            last = SEED[:-1] + bytes([SEED[-1] ^ 1])
            for short in (word[1:], word[:-1], word[:21] + b"!" + word[21:],
                          significant(before, first, after), significant(before, last, after),
                          base64.b64encode(SEED[offset:offset + 30])):
                self.assertFalse(found(short))
                self.assertTrue(client.public_key_role_ok(short.decode("ascii"), PAIR))
                client.assert_output_has_no_credentials(short, {"account": {"private_key": TOKEN}},
                                                        secret_files=[])
        public = base64.urlsafe_b64encode(bytes(range(32))).decode("ascii")
        self.assertTrue(client.public_key_role_ok(public, PAIR))

    def test_cli_account_and_enrolled_file(self):
        raw = escaped(base64.urlsafe_b64encode(b"ab" + SEED + b"suffix").rstrip(b"="))
        with tempfile.TemporaryDirectory() as directory:
            file = client.create_owned_file((PAIR + "\n").encode("ascii"),
                                            family="fixture", directory=directory)
            self.assertEqual(scan_cli(directory, [raw]), 0)
            self.assertEqual(scan_cli(directory, [raw[:100]], file), 0)
            with self.assertRaisesRegex(client.ConfigError, SUPPRESSED):
                scan_cli(directory, [raw], file)
            with self.assertRaisesRegex(client.ConfigError, SUPPRESSED):
                scan_cli(directory, [raw], account={"private_key": " " + TOKEN + " "})

    def test_curl_refuses_before_writing(self):
        # Each fragment is safe on its own. The first case completes the
        # seed only in delivery order. The second requires grouping writes
        # to a repeated target, skipping the unrelated middle response.
        word = escaped(base64.urlsafe_b64encode(b"ab" + SEED + b"tail"))
        left, right = word[:123], word[123:]
        headers = b"HTTP/1.1 200 OK\r\n\r\n"
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            dest, other = str(root / "dest"), str(root / "other")
            cfg = root / "config"
            cfg.write_bytes(b"fixture")
            for targets, bodies, stdout in (([dest], [left], right),
                                            ([dest, other, dest], [left, b"!", right], b"")):
                files = [stdout, b"", headers, *bodies]
                self.assertFalse(found(b"".join(files)))
                self.assertFalse(any(map(found, files)))
                families = ["stdout", "stderr", "headers"] + ["response"] * len(targets)
                staged = [client.create_owned_file(data, family="curl-" + name, directory=directory)
                          for data, name in zip(files, families, strict=True)]
                for status in (0, 7):
                    args = argparse.Namespace(staged=staged, targets=targets, status=status)
                    # Check the same stages, fanout and authentication with
                    # no enrolled key to rule out an unrelated refusal.
                    with (patch.object(client.os, "fdopen", return_value=io.BytesIO(b"\n")),
                          patch.object(client, "write_curl_body") as body,
                          patch.object(client, "write_curl_bytes") as streams):
                        clean = client.release_curl_output(args, {"account": {}}, cfg.stat())
                    self.assertEqual(clean, 0)
                    self.assertEqual(body.call_count, len(targets))
                    self.assertEqual(streams.call_count, 2)
                    with (patch.object(client.os, "fdopen", return_value=io.BytesIO(b"\n")),
                          patch.object(client, "write_curl_bytes") as writer):
                        result = client.release_curl_output(args, {"account": {"private_key": PAIR}}, cfg.stat())
                    self.assertEqual(result, 1)
                    writer.assert_not_called()
                    self.assertFalse(any(Path(p).exists() for p in targets))

    def test_source_mutations(self):
        source = proof.CLIENT.read_text()
        proof.check_seed_source(source)
        for before, after in (
            ("seed[i:i + 30]", "seed[i:i + 29]"),
            ('bytes.maketrans(b"-_", b"+/")', 'bytes.maketrans(b"-_", b"/+")'),
            (r'stream.translate(table, b" \t\n\v\f\r")', "stream.translate(table)"),
            ("not any(block in compact", "not all(block in compact"),
            ("(0, 1, 4, 64, 43)", "(0, 1, 4, 64, 42)"),
            ("(1, 4, 1, 16, 43)", "(1, 3, 1, 16, 43)"),
            ("(2, 16, 16, 16, 44)", "(2, 16, 15, 16, 44)"),
            ("bytes([head]) * offset", "bytes([head])"),
            ("bytes([step * tail])", "bytes([tail])"),
            ("encoded[offset:offset + width] in compact", "encoded[offset:offset + width] in stream"),
        ):
            with self.subTest(before=before):
                self.assertIn(before, source)
                with self.assertRaises(ValueError):
                    proof.check_seed_source(source.replace(before, after, 1))
