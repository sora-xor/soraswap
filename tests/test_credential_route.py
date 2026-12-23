# SPDX-License-Identifier: Apache-2.0
"""Exercise the real catalog and proxy with synthetic credentials and a recording opener."""
import ast
import base64
from http.client import BadStatusLine, HTTPException, IncompleteRead
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from urllib.error import HTTPError

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_credential_route as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

HOST = "https://torii.example.org"
SAME = "https://TORII.EXAMPLE.ORG:443"
AUTH = ("synthetic", "test-雪")
HEADER = "Basic " + base64.b64encode(":".join(AUTH).encode()).decode()
# Parsed origins A and B distinguish scheme, host or nondefault port.
# The last flag models the remaining request checks, including the root path.
CASES = (
    (None, None, ".missing", True),
    (SAME, None, '.valid ⟨"dep", "A"⟩', True),
    (None, HOST, ".missing", True),
    (SAME, HOST, '.valid ⟨"dep", "A"⟩', True),
    ("https://other.example.org", HOST, '.valid ⟨"dep", "B"⟩', True),
    ("https://torii.example.org:8443", HOST, '.valid ⟨"dep", "B"⟩', True),
    ("http://torii.example.org", HOST, '.valid ⟨"dep", "B"⟩', True),
    ("malformed", HOST, ".invalid", True),
    (HOST + "/not-root", HOST, '.valid ⟨"dep", "A"⟩', False),
)


def expected():
    build_lean_modules("SoraSwap.CredentialRoute")
    program = """import SoraSwap.CredentialRoute
open SoraSwap.CredentialRoute SoraSwap.CredentialRoute.Projection
open SoraSwap.MutationConsent
def row (d : Deployment) (s : Option Endpoint) (ok : Bool) : List Bool :=
  let auth := some ("user", "pass")
  let r : Request := ⟨d, s, "https", "https", "A", ok⟩
  [ (catalog d s none).isSome, (catalog d s auth).isSome,
    (outgoing ⟨id, id, id⟩ r auth).isSome ]
"""
    rows = []
    for _, cfg, dep, ok in CASES:
        signer = 'some ⟨"cfg", "A"⟩' if cfg else "none"
        rows.append(f"row ({dep}) ({signer}) {str(ok).lower()}")
    program += "#eval [" + ",\n".join(rows) + "]\n"
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=program, text=True, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


class RouteTests(unittest.TestCase):
    def test_discarded_endpoint_cannot_delegate_credentials(self):
        # The loader accepts a well-formed HTTPS URL before the public
        # placeholder policy removes it. The credentials are still present.
        config = {
            "account": {"public_key": "fixture-public", "private_key": "fixture-private"},
            "torii_url": "https://example.invalid/",
            "basic_auth": {"web_login": AUTH[0], "password": AUTH[1]},
        }
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(console, "read_signer_config_secure", return_value=config), \
                patch.object(console, "resolve_network_id", return_value="fixture"), \
                patch.object(console, "derive_authority_from_public_key", return_value=("fixture", None)):
            root = Path(tmp)
            signer = console.load_signer_binding("testnet", str(root / "fixture.toml"), None,
                                                source="fixture", repo_root=root)
            self.assertIsNone(signer.torii_url)
            self.assertEqual(signer.basic_auth, AUTH)
            env = root / "deployments" / "testnet"
            env.mkdir(parents=True)
            (env / "chain.latest.json").write_text(json.dumps({"torii_url": HOST}))
            record = console.ContractConsoleState(root, {"testnet": signer}).load_environment("testnet")
            self.assertFalse(record["torii_binding_valid"])
            self.assertIsNone(record["torii_url"])
            self.assertNotIn(AUTH[1], str(record))

    def test_catalog_and_request(self):
        for (dep, cfg, _, _), (plain, bound, sent) in zip(CASES, expected(), strict=True):
            for state, handler in ((console.ContractConsoleState, console.ContractConsoleHandler),
                                   (trader.TraderUiState, trader.TraderUiHandler)):
                for auth in (None, AUTH):
                    with self.subTest(dep=dep, cfg=cfg, handler=handler, auth=bool(auth)), \
                            tempfile.TemporaryDirectory() as tmp, \
                            patch.object(console.urllib.request, "build_opener") as opener:
                        root = Path(tmp)
                        env = root / "deployments" / "testnet"
                        env.mkdir(parents=True)
                        if dep:
                            (env / "chain.latest.json").write_text(json.dumps({"torii_url": dep}))
                        signer = console.SignerBinding("testnet", None, None, cfg, None, None, None, auth, [])
                        h = object.__new__(handler)
                        h.server = SimpleNamespace(state=state(root, {"testnet": signer}))
                        record = h.state.load_environment("testnet")
                        self.assertEqual(bool(record["torii_url"]), bound if auth else plain)
                        if auth and not cfg:
                            self.assertFalse(record["torii_binding_valid"])
                            self.assertNotIn(auth[1], str(record))
                        if not (bound if auth else plain):
                            with self.assertRaises(ValueError):
                                h.resolve_proxy_environment("testnet")
                            opener.assert_not_called()
                            continue
                        if not auth:
                            continue
                        _, current, url = h.resolve_proxy_environment("testnet")
                        opener.return_value.open.side_effect = OSError("fixture stopped before transport")
                        with self.assertRaises(ConnectionError):
                            h.execute_upstream_request(environment="testnet", signer=current, torii_url=url,
                                mode="read", path="/v1/status", query={"p": ["a:b"]})
                        self.assertEqual(opener.called, sent)
                        if sent:
                            self.assertIsInstance(opener.call_args.args[0], console.NoRedirectHandler)
                            opener.return_value.open.assert_called_once()
                            req = opener.return_value.open.call_args.args[0]
                            self.assertEqual(req.get_header("Authorization"), HEADER)
                            self.assertEqual(req.full_url, (dep or cfg) + "/v1/status?p=a%3Ab")

    def test_protocol_failures_hide_upstream_details(self):
        detail = "synthetic upstream detail " + HEADER
        signer = console.SignerBinding("testnet", None, None, SAME, None, None, None, AUTH, [])

        class Response(io.BytesIO):
            status = 200
            headers = {"Content-Type": "text/plain"}

            def __init__(self, fault):
                super().__init__(b"public")
                self.fault = fault

            def read(self, size=-1):
                if isinstance(self.fault, IncompleteRead):
                    raise self.fault
                return super().read(size)

            def close(self):
                if not self.closed:
                    super().close()
                    if type(self.fault) is HTTPException:
                        raise self.fault

        for handler in (console.ContractConsoleHandler, trader.TraderUiHandler):
            for stage in ("open", "read", "close", "error-read", "error-close"):
                with self.subTest(handler=handler, stage=stage), \
                        patch.object(console.urllib.request, "build_opener") as opener:
                    if stage == "open":
                        fault = BadStatusLine(detail)
                        opener.return_value.open.side_effect = fault
                    else:
                        fault = IncompleteRead(detail.encode(), 7) if stage.endswith("read") else HTTPException(detail)
                        response = Response(fault)
                        if stage.startswith("error-"):
                            opener.return_value.open.side_effect = HTTPError(
                                HOST, 401, detail, response.headers, response)
                        else:
                            opener.return_value.open.return_value = response
                    h = object.__new__(handler)
                    try:
                        h.execute_upstream_request(environment="testnet", signer=signer,
                            torii_url=HOST, mode="read", path="/v1/status", query={"p": ["a:b"]})
                    except ConnectionError as exc:
                        self.assertEqual(exc.args, ("Torii request failed.",))
                        self.assertIs(exc.__context__, fault)
                        self.assertIsNone(exc.__cause__)
                        self.assertTrue(exc.__suppress_context__)
                        # Inspect the live traceback before unittest clears it.
                        rendered = traceback.format_exc()
                        self.assertIn("ConnectionError: Torii request failed.", rendered)
                        for hidden in (detail, AUTH[1], HEADER, type(fault).__name__, "HTTPError"):
                            self.assertNotIn(hidden, rendered)
                    else:
                        self.fail("a protocol error must terminate the request")
                    opener.return_value.open.assert_called_once()
                    request = opener.return_value.open.call_args.args[0]
                    self.assertIsInstance(opener.call_args.args[0], console.NoRedirectHandler)
                    self.assertEqual(request.full_url, HOST + "/v1/status?p=a%3Ab")
                    self.assertEqual(request.get_method(), "GET")
                    self.assertEqual(request.get_header("Authorization"), HEADER)
                    if stage != "open":
                        self.assertTrue(response.closed)

    def test_reply(self):
        for body, mime in [(HEADER, None), ("ok", "text/plain;" + HEADER)]:
            with self.assertRaises(OSError):
                console.reject_upstream_credential_echo(body, basic_auth=AUTH, request_payload=None,
                                                       canonical_headers={}, content_type=mime)

    def test_shell_dispatch(self):
        build_lean_modules("SoraSwap.CredentialRoute")
        program = r"""import Lean
import SoraSwap.CredentialRoute
open SoraSwap.CredentialRoute.Projection
def report (x : Upstream) :=
  match dispatch "local-hash" ["redacted"] (fun _ => .other) x with
  | .error (status,hash,message) =>
    [toString status,hash,message,toString (retry status true 1 5)]
  | .ok (status,body,_) => [toString status,body]
def cases : List Upstream :=
  ([Failure.os,.invalid,.protocol,.timedOut,.reset,.refused,.address].map
    (fun cause => .error (cause,"private detail"))) ++
  [.ok (200,"redacted",none),.ok (503,"ok",some "te\\u0078t/redacted"),
   .ok (401,"red\\u0061cted",none),.ok (503,"public",none)]
#eval IO.println (Lean.toJson (cases.map report)).compress
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        denied = ["75", "local-hash", "Torii request failed. Check transaction local-hash.", "false"]
        self.assertEqual(json.loads(result.stdout), [denied] * 10 + [["503", "public"]])

    def test_shell_dispatch_drift(self):
        original = [p.read_text() for p in (proof.SHELL, proof.CONSOLE, proof.COMMON)]
        for index, before, after in (
            (0, "except (OSError, ValueError, HTTPException)", "except (OSError, ValueError)"),
            (0, 'mode != "call-submit"', 'mode == "call-submit"'),
            (0, 'ConnectionError("Torii request failed.") from None', 'ConnectionError(str(exc))'),
            (0, "reason.errno == errno.EADDRNOTAVAIL", "True"),
            (0, "raise SystemExit(75)", "raise SystemExit(1)"),
            (0, "transaction {result['attempted_tx_hash']}", "transaction {result['error']}"),
            (1, '"attempted_tx_hash": expected_hash', '"attempted_tx_hash": "other"'),
            (1, 'mode="call-submit"', 'mode="call-prepare"'),
            (2, "invoke_status != 75", "invoke_status == 75"),
            (2, "invoke_status=$?", "invoke_status=1"),
            (2, 'return "$invoke_status"', "return 1"),
        ):
            sources = original.copy()
            self.assertIn(before, sources[index])
            sources[index] = sources[index].replace(before, after)
            with self.subTest(fragment=before), self.assertRaises(ValueError):
                proof.check_shell(sources[0], ast.parse(sources[1]), sources[2])

    def test_source_and_model(self):
        original = [p.read_text() for p in (proof.CONSOLE, proof.TRADER, proof.MODEL)]
        proof.check(*original)
        failure = 'raise ConnectionError("Torii request failed.")'
        protocol_changes = (
            ("from http.client import HTTPException", "from http.client import BadStatusLine as HTTPException"),
            (f"except (OSError, ValueError, HTTPException):\n            {failure}",
             f"except (OSError, ValueError):\n            {failure}"),
            (failure + " from None", failure),
        )
        for i, old, new in [
            *((i, old, new) for i in (0, 1) for old, new in protocol_changes),
            (0, "and not signer.torii_url:", "and False:"),
            (0, "require_https=basic_auth is not None", "require_https=False"),
            (0, "!= configured_origin:", "== configured_origin:"),
            (1, "basic_auth=signer.basic_auth,", "basic_auth=None,"),
            (2, "auth.isSome && cfg.isNone", "false"),
            (2, "!denyOrigin r.target root.origin", "true"),
            (2, '.error _ => .error "Torii request failed."', '.error (_,detail) => .error detail'),
            (2, "DecodedReply.wireGate ts", "DecodedReply.wireGate []"),
            (2, ".ok (status,body,mime)\n    else", ".ok (status,body,none)\n    else"),
            (2, "code != 75", "code == 75"),
            (2, ".error (75, hash,", ".error (1, hash,"),
            (2, "shell true ts parse", "shell false ts parse"),
        ]:
            changed = original.copy()
            self.assertIn(old, changed[i])
            changed[i] = changed[i].replace(old, new)
            with self.subTest(old=old), self.assertRaises(ValueError):
                proof.check(*changed)


if __name__ == "__main__":
    unittest.main()
