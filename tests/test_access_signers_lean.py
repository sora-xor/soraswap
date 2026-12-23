# SPDX-License-Identifier: Apache-2.0
"""Compare access decisions with Lean after the name-based redaction pass."""
import base64
from contextlib import redirect_stderr
from io import StringIO
import json
import unittest
from urllib.parse import quote_plus

from lean_test_support import build_lean_modules
from test_access_signers import ACTIVE, AUTH, IDLE, PUBLIC, binding, console, percent
from test_client_echo import evaluate, lean_codec


class AccessSignersLean(unittest.TestCase):
    def test_log_decisions(self):
        build_lean_modules("SoraSwap.SignerAccess")
        signers = {
            "primary": binding("primary", ACTIVE),
            "offline": binding("offline", IDLE),
            "reader": binding("reader", basic=AUTH),
        }
        a, b = signers["primary"].private_key, signers["offline"].private_key
        joined = ":".join(AUTH)
        encoded = base64.b64encode(joined.encode()).decode()
        tokens = [a, b, AUTH[1], joined, encoded, "Basic " + encoded]
        cases = [
            ("price=1.20", True), (PUBLIC.hex(), True),
            ("A%f%4%ZZ%" + percent(IDLE) + "%QQ", False),
            ("%" + percent(IDLE[:-1]) + "%00", True),
            (IDLE.hex().upper(), False),
            (percent(ACTIVE.hex().encode()), False),
            (a[:8] + r"\u00" + f"{ord(a[8]):02x}" + a[9:], False),
            (quote_plus(AUTH[1]), False), (quote_plus(encoded), False),
            ("public+%3A%2F%2f", True),
        ]
        for offset in range(3):
            wrapped = base64.urlsafe_b64encode(b"x" * offset + IDLE + b"tail").decode()
            cases.append((wrapped[:20] + "+" + wrapped[20:], False))
        lines, results = [], []
        for field, allowed in cases:
            line = f"[trader-ui] 192.0.2.1 - GET /read?note={field} HTTP/1.1\n"
            with self.subTest(index=len(lines)), redirect_stderr(StringIO()) as stream:
                console.emit_access_log(signers, line)
                self.assertEqual(stream.getvalue(), line if allowed else "")
            lines.append("keep " + json.dumps(line))
            results.append(allowed)

        program = """import SoraSwap.SignerAccess
open SoraSwap
def codecs : ResponseTokens.Codecs := """ + lean_codec(tokens) + """
def profiles : List SignerAccess.Binding :=
  [⟨some """ + json.dumps(a) + """,none⟩,⟨some """ + json.dumps(b) + """,none⟩,
   ⟨none,some (""" + ", ".join(map(json.dumps, AUTH)) + """)⟩]
def keep (line : String) := (SignerAccess.write codecs profiles line).isSome
#eval [""" + ",\n".join(lines) + "]\n"
        self.assertEqual(evaluate(program), results)
