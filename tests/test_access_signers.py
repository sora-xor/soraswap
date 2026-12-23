# SPDX-License-Identifier: Apache-2.0
"""Offline access log checks for every signer in both UI servers."""
import base64
from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from urllib.parse import quote_plus

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import serve_contract_console as console
import serve_trader_ui as trader


HANDLERS = (
    (console.ContractConsoleHandler, console.ContractConsoleState, "contract-console"),
    (trader.TraderUiHandler, trader.TraderUiState, "trader-ui"),
)
ADDRESS = "192.0.2.17"
ACTIVE = bytes(range(128, 160))
IDLE = bytes(range(222, 254))
PUBLIC = bytes(range(32))
AUTH = ("example-user", "synthetic+pass word")
LITERAL = ("sample-user", "example%2Fpass")


def binding(name, seed=None, basic=None):
    return console.SignerBinding(
        environment=name, config_path=Path("unused"), authority="alice",
        torii_url="https://example.invalid", network_id="fixture",
        private_key="802620" + seed.hex() if seed else None,
        public_key="ed0120" + PUBLIC.hex() if seed else None, basic_auth=basic, warnings=[],
    )


def emit(cls, state, target, request):
    signers = {"active": binding("active", ACTIVE, LITERAL), "idle": binding("idle", IDLE),
               "read-only": binding("read-only", basic=AUTH)}
    handler = object.__new__(cls)
    handler.server = SimpleNamespace(state=state(Path("unused"), signers))
    handler.client_address = (ADDRESS, 12345)
    stream = StringIO()
    with redirect_stderr(stream):
        if request:
            handler.requestline = f"GET {target} HTTP/1.1"
            handler.log_request(200, 45)
        else:
            # Check the formatted diagnostic even when its arguments split a match.
            mid = len(target) // 2
            handler.log_message("notice %s%s", target[:mid], target[mid:])
    return stream.getvalue()


def percent(raw):
    return "".join(f"%{b:02x}" for b in raw)


class AccessSigners(unittest.TestCase):
    def check_log(self, target, expected=""):
        for cls, state, label in HANDLERS:
            for request in (False, True):
                with self.subTest(handler=label, request=request):
                    line = ""
                    if expected:
                        msg = f'"GET {expected} HTTP/1.1" 200 45' if request else f"notice {expected}"
                        line = f"[{label}] {ADDRESS} - {msg}\n"
                    self.assertEqual(emit(cls, state, target, request), line)

    def test_active_and_idle_keys_in_public_fields_and_paths(self):
        for name, seed in (("active", ACTIVE), ("idle", IDLE)):
            mixed = seed.hex()[:32].upper() + seed.hex()[32:]
            with self.subTest(environment=name):
                self.check_log(f"/api/view?environment=active&cursor={mixed}")
                self.check_log(f"/api/view?environment=active&{mixed}=ok")
                self.check_log(f"/api/{mixed}/view?environment=active")
                self.check_log("/api/" + percent(mixed.encode()) + "/view")
                # Malformed escapes around the match must not disable byte scanning.
                self.check_log("/api/view?public=%zz%ff" + percent(seed) + "%0")

    def test_base64_enclosing_idle_seed_and_form_spaces(self):
        for offset in range(3):
            raw = b"x" * offset + IDLE + b"tail"
            standard = base64.b64encode(raw).decode()
            urlsafe = base64.urlsafe_b64encode(raw).decode().rstrip("=")
            with self.subTest(offset=offset):
                self.check_log("/api/view?cursor=" + standard)
                self.check_log("/api/" + urlsafe + "/status")
                spaced = quote_plus(urlsafe[:17] + " " + urlsafe[17:])
                self.check_log("/api/view?environment=active&cursor=" + spaced)

    def test_basic_tokens_from_idle_binding_without_private_key(self):
        encoded = base64.b64encode(":".join(AUTH).encode()).decode()
        for index, token in enumerate((encoded, percent(encoded.encode()), quote_plus(AUTH[1]))):
            with self.subTest(index=index):
                self.check_log("/api/view?environment=active&note=" + token)
        self.check_log("/api/" + percent(AUTH[1].encode()) + "/view")

    def test_literal_password_before_percent_decoding(self):
        # Both decoders change the literal %2F in this password.
        self.check_log("/api/view?cursor=" + LITERAL[1])

    def test_unscannable_lines_are_suppressed(self):
        self.check_log("/api/\ud800")
        with patch.object(console, "MAX_UPSTREAM_RESPONSE_BYTES", 64):
            self.check_log("/api/" + "x" * 64)

    def test_public_fields_and_current_redaction_survive(self):
        prefix = "/api/view?environment=active&public=" + PUBLIC.hex() + "&note=ok%zz%ff%"
        self.check_log(prefix, prefix)
        self.check_log(prefix + "&private_key=sample&extra=" + "x" * 257,
                       prefix + "&private_key=[redacted]&extra=[truncated:257]")
        self.check_log("https://sample:user@example.invalid/api/view?visible=yes",
                       "https://[redacted]@example.invalid/api/view?visible=yes")


if __name__ == "__main__":
    unittest.main()
