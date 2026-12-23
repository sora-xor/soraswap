# SPDX-License-Identifier: Apache-2.0
"""Exercise both UI startup paths without opening a socket or reading a signer file."""
import base64
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from io import StringIO
import unittest
from unittest.mock import patch
from urllib.parse import quote_plus

from test_access_signers import ACTIVE, AUTH, IDLE, LITERAL, PUBLIC, binding, console, percent, trader


APPS = (
    (console, "ThreadingHTTPServer", console.ContractConsoleHandler, "contract console", "1 contract(s)"),
    (trader, "FastThreadingHTTPServer", trader.TraderUiHandler, "trader cockpit", "router=yes"),
)
HOST = "127.0.0.1"
URL = "https://example.invalid"
NOTICE = "public account " + PUBLIC.hex()
MARKERS = (
    ("active-key", ACTIVE.hex()),
    ("idle-key", IDLE.hex()[:32].upper() + IDLE.hex()[32:]),
    ("embedded-key", base64.urlsafe_b64encode(b"x" + IDLE + b"tail").decode().rstrip("=")),
    ("percent-key", percent(IDLE)),
    ("escaped-key", r"\u0064\u0065" + IDLE.hex()[2:]),
    ("active-password", LITERAL[1]),
    ("idle-password", AUTH[1]),
    ("idle-basic", base64.b64encode(":".join(AUTH).encode()).decode()),
    ("form-password", quote_plus(AUTH[1])),
)


class ProfileStartup(unittest.TestCase):
    def launch(self, app, *, host=HOST, url=URL, warnings=(), issues=()):
        module, server_name, handler, _, _ = app
        signers = {"active": binding("active", ACTIVE, LITERAL), "idle": binding("idle", IDLE),
                   "reader": binding("reader", basic=AUTH)}
        record = {
            "name": "active", "torii_url": url,
            "contracts": [{"contract_key": trader.DEFAULT_ROUTER_CONTRACT_KEY}],
            "signer": {"configured": True, "source": "explicit", "call_enabled": True,
                       "warnings": list(warnings)},
        }
        out, err = StringIO(), StringIO()
        with ExitStack() as stack:
            stack.enter_context(redirect_stdout(out))
            stack.enter_context(redirect_stderr(err))
            stack.enter_context(patch("socket.socket", side_effect=AssertionError("live socket")))
            stack.enter_context(patch.object(console, "build_signer_bindings", return_value=signers))
            stack.enter_context(patch.object(console, "mutation_enabled_public_deployment_evidence_issues",
                                             return_value=issues))
            state = console.ContractConsoleState
            stack.enter_context(patch.object(state, "list_environments", return_value=["active"]))
            load = stack.enter_context(patch.object(state, "load_environment", return_value=record))
            server = stack.enter_context(patch.object(module, server_name))
            code = module.main(["--host", host, "--port", "8081", "--no-auto-signers"])
        if issues:
            self.assertEqual(code, 1)
            server.assert_not_called()
            load.assert_not_called()
        else:
            self.assertEqual(code, 0)
            server.assert_called_once_with((host, 8081), handler)
            server.return_value.serve_forever.assert_called_once_with()
            load.assert_called_once_with("active")
        return out.getvalue(), err.getvalue()

    def test_public_details_preserved(self):
        for app in APPS:
            label, summary = app[3:]
            with self.subTest(app=label):
                out, err = self.launch(app, warnings=[NOTICE])
                self.assertEqual(err, "")
                self.assertEqual(out, (
                    f"SoraSwap {label} listening on http://{HOST}:8081\n"
                    f"  - active: {summary}, torii={URL}, signer=yes (explicit), call-enabled=yes\n"
                    f"      warning: {NOTICE}\n"
                ))

    def test_host_url_and_warning_are_screened_individually(self):
        for app in APPS:
            header = f"SoraSwap {app[3]} listening on http://{HOST}:8081\n"
            summary = f"  - active: {app[4]}, torii={URL}, signer=yes (explicit), call-enabled=yes\n"
            for kind, marker in MARKERS:
                for field, value, expected in (
                    ("host", "host-" + marker, summary),
                    ("url", URL + "/" + marker, header),
                    ("warnings", ["detail " + marker, NOTICE], header + summary + f"      warning: {NOTICE}\n"),
                ):
                    with self.subTest(app=app[3], kind=kind, field=field):
                        out, err = self.launch(app, **{field: value})
                        self.assertEqual(err, "")
                        self.assertEqual(out, expected)

    def test_refusal_keeps_public_issues_and_never_starts_server(self):
        for app in APPS:
            with self.subTest(app=app[3]):
                issues = ["missing evidence", *("issue " + marker for _, marker in MARKERS), NOTICE]
                out, err = self.launch(app, issues=issues)
                self.assertEqual(out, "")
                self.assertEqual(err, (
                    f"refusing to start mutation-enabled public {app[3]} with stale deployment evidence:\n"
                    f"  - missing evidence\n  - {NOTICE}\n"
                    "Unset the public mutation consent flag for read-only use, or refresh the public evidence.\n"
                ))


if __name__ == "__main__":
    unittest.main()
