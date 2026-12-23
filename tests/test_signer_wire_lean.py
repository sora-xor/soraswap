# SPDX-License-Identifier: Apache-2.0
"""Compare the proxy and the Lean field decisions using synthetic bytes."""
import base64
from dataclasses import replace
import io
import json
import unittest

from lean_test_support import build_lean_modules
from test_client_echo import evaluate, lean_codec
from test_event_stream import evaluate_bytes, intercept
from test_signer_events import BINDING, SEED as EVENT_SEED
from test_signer_wire import DENIED, PUBLIC, SEED, SIGNER, console


class SignerWireLean(unittest.TestCase):
    def test_fields(self):
        build_lean_modules("SoraSwap.SignerWire")
        token = SIGNER.private_key
        inline = "ed25519:802640" + SEED.hex() + PUBLIC.hex()
        padded = "  " + inline + " "
        # A cut between the backslash and 'n' exposes the seed after decoding.
        cut = b"A" * 31 + b"\\"
        partial = "802620" + cut.hex()
        cases = [
            (None, SEED, True),
            ("", SEED, True),
            (token, b'{"amount":"500","memo":"test"}', True),
            (token, b'{"id":"' + PUBLIC.hex().encode() + b'"}', True),
            (token, b'{"value":"' + SEED.hex().upper().encode() + b'"}', False),
            (token, SEED, False),
            (token, b"".join(b"\\u00" + ("%02x" % b).encode()
                             for b in SEED.hex().encode()), False),
            (padded, base64.b64encode(inline.encode()), False),
            (padded, SEED.hex().upper().encode(), False),
            (padded, PUBLIC.hex().encode(), True),
            (partial, b"A" * 30 + br"\u0041\n", False),
            (partial, b"A" * 30 + br"\u0042\n", True),
        ]
        for offset in range(3):
            body = base64.urlsafe_b64encode(b"P" * offset + SEED + b"x").rstrip(b"=")
            cases.extend([
                (token, body[:16] + br"\t" + body[16:], False),
                (token, body[:16] + b"!" + body[16:], True),
            ])
        expected, commands = [], []
        for secret, raw, ok in cases:
            signer = replace(SIGNER, private_key=secret) if secret is not None else None
            with self.subTest(case=len(commands)):
                if ok:
                    console.require_seed_free(signer, raw)
                else:
                    with self.assertRaises(ValueError) as raised:
                        console.require_seed_free(signer, raw)
                    self.assertEqual(str(raised.exception), DENIED)
            k = "none" if secret is None else "(some " + json.dumps(secret) + ")"
            commands.append(f"SignerWire.check codecs {k} {list(raw)}")
            expected.append(ok)
        observed = evaluate("""import SoraSwap.SignerWire
open SoraSwap
def codecs : ResponseTokens.Codecs := """ + lean_codec([token, inline, padded, partial]) +
                            "\n#eval [" + ",\n".join(commands) + "]\n")
        self.assertEqual(observed, expected)


    def test_stream_delivery(self):
        build_lean_modules("SoraSwap.SignerEvents")

        class Limited(io.BytesIO):
            def __init__(self, counts):
                super().__init__()
                self.counts = iter(counts)

            def write(self, data):
                return super().write(data[:next(self.counts)])

        first, last = b": open\n", b"data: done\n"
        cases = [
            ([first, last], [len(first), len(last)], first + last),
            ([first, last], [3, len(last)], first[:3]),
            ([first, last], [0, len(last)], b""),
            ([first, last, b"EOF"], [len(first), 2, 3], first + last[:2]),
        ]

        def withheld(earlier, line):
            chunks = [first, *earlier, line, last]
            cases.append((chunks, list(map(len, chunks)), first + b"".join(earlier)))

        left, right = EVENT_SEED.split(b"\n")
        withheld([left + b"\n"], right + b"\n")
        withheld([left[:-1] + br"\u0041" + b"\n"], right + b"\n")
        withheld([], EVENT_SEED.hex().upper().encode() + b"\n")
        for i in range(3):
            word = base64.urlsafe_b64encode(b"A" * i + EVENT_SEED + b"tail")
            withheld([word[:13] + b"\n", b" " * 280 + b"\n"], word[13:] + b"\n")
            withheld([word[:15] + b"\n", br"\t" * 5 + b"\n"], word[15:] + b"\n")

        expected, programs = [], []
        for chunks, counts, sent in cases:
            with self.subTest(case=len(expected)):
                sink = Limited(counts)
                intercept(io.BytesIO(b"".join(chunks)), binding=BINDING, writer=sink)
                self.assertEqual(sink.getvalue(), sent)
            expected.append(sent)
            reads = [f"⟨{list(line)},true,{count}⟩" for line, count in zip(chunks, counts, strict=True)]
            programs.append("trial [" + ", ".join(reads) + "]")
        token = BINDING.private_key
        observed = evaluate_bytes("""import Lean
import SoraSwap.SignerEvents
open SoraSwap SoraSwap.SignerEvents
def codecs : ResponseTokens.Codecs := """ + lean_codec([token]) + """
def trial (rows : List SignerEvents.Read) :=
  (relay codecs """ + json.dumps(token) + """ start rows).sent.map UInt8.toNat
#eval IO.println (Lean.toJson [""" + ",\n".join(programs) + "]).compress\n")
        self.assertEqual(observed, expected)
