# SPDX-License-Identifier: Apache-2.0
"""Compare selected restarts with all start and stop offsets, using synthetic bytes."""
import base64
import json
import random
import unittest

from lean_test_support import build_lean_modules
from test_client_echo import evaluate, lean_codec
from test_curl_prefixes import allows


class EscapeRestarts(unittest.TestCase):
    def test_every_interval(self):
        build_lean_modules("SoraSwap.FragmentGuard")
        # A reader skips a backslash and later decodes one escape. Neither
        # the literal bytes nor a decoder starting at zero yields the seed.
        seed = b"u0041" + b"A" * 27
        token = "802620" + seed.hex()
        raw = br"\u0041\u0041" + b"A" * 26
        self.assertTrue(all(allows(token, raw[:n], cuts=False) for n in range(len(raw) + 1)))
        self.assertFalse(allows(token, raw, cuts=True))
        self.assertFalse(allows(token, raw[1:], cuts=True))

        rows = [
            (token, raw), (token, raw[:-1]), (token, seed),
            ("u0041A", br"\u0041\u0041"), ("u0041A", br"\u0041\u0042"),
            ("A\\", br"\\u0041\n"), ("D83D", br"\uD83D\uDE00"),
            (r"AB\uD83D\uDE0", br"\\u0041\u0042\uD83D\uDE03"),
            ("😃Q", br"\\uD83D\uDE03\u0051"),
            (r"\uDE03Q", br"\uD83D\uDE03\u0051"),
            ("A!", b"\\" * 24 + br"u0041\u0021"),
            ("A", b""), ("A", b"no slashes"),
        ]
        binary = b"\xf8" + bytes(range(223, 254))
        for offset in range(3):
            word = base64.urlsafe_b64encode(b"x" * offset + binary + b"tail")
            payload = (word[:offset] + br"\\u%04x" % word[offset] +
                       word[offset+1:16] + b" \t" + br"\r\n" + word[16:])
            rows.extend([("802620" + binary.hex(), payload),
                         ("802620" + binary.hex(), payload[:33] + b"!" + payload[33:])])
        rng = random.Random(92347)
        alphabet = [b"", b"A", b"x", b"u", br"\u0041", br"\u0042",
                    br"\n", b"\\", b"\\\\", br"\uD800", br"\uDC00", b"\x00"]
        for _ in range(55):
            rows.append((rng.choice(["A", "B", "AB", "u0041B", "A\\", "xA"]),
                         b"".join(rng.choices(alphabet, k=4))))

        commands, expected = [], []
        for secret, data in rows:
            with self.subTest(case=len(commands)):
                starts = [0] + [i + 1 for i, b in enumerate(data) if b == 92]
                reduced = all(allows(secret, data[i:j], cuts=False)
                              for i in starts for j in range(i, len(data) + 1))
                full = all(allows(secret, data[i:j], cuts=False)
                           for i in range(len(data) + 1) for j in range(i, len(data) + 1))
                self.assertEqual(reduced, full)
                self.assertEqual(allows(secret, data, cuts=True), full)
            commands.append(f"trial {json.dumps(secret, ensure_ascii=False)} {list(data)}")
            expected.append(full)

        observed = evaluate("""import SoraSwap.FragmentGuard
open SoraSwap
def codecs : ResponseTokens.Codecs := """ + lean_codec([s for s, _ in rows]) + """
def trial (s : String) (raw : Privacy.Bytes) :=
  let k := SignerWire.credentials s
  [EscapeRestarts.allStarts (SeedApproval.guard codecs k) raw, FragmentGuard.check codecs k raw]
#eval [""" + ",\n".join(commands) + "]\n")
        self.assertEqual(observed, [[ok, ok] for ok in expected])
