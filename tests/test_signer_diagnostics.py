"""Synthetic authority conversion and signer diagnostic correspondence checks."""
from __future__ import annotations

import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_signer_diagnostics as proof
import serve_contract_console as console
from lean_test_support import build_lean_modules

MARKER = "synthetic-unpublished-value"
PUBLIC = "synthetic-public"
ACCOUNT = "derived-account"


class SignerDiagnostics(unittest.TestCase):
    def setUp(self):
        fixture = tempfile.TemporaryDirectory()
        self.addCleanup(fixture.cleanup)
        self.root = Path(fixture.name)
        (self.root / "deployments/testnet").mkdir(parents=True)
        self.cli = self.root / MARKER
        self.cli.touch(mode=0o700)
        self.config = self.root / "client.toml"

    def test_bad_toml_drops_chained_error(self):
        for data in (f"[{MARKER}]\n[{MARKER}]".encode(), b"\xff"):
            self.config.write_bytes(data)
            try:
                console.read_signer_config_secure(self.config, "testnet", self.root)
            except ValueError as exc:
                self.assertEqual(str(exc), "signer config is not valid UTF-8 TOML")
                self.assertIsNone(exc.__cause__)
                self.assertTrue(exc.__suppress_context__)
                self.assertNotIn(MARKER, traceback.format_exc())
            else:
                self.fail("malformed signer config was accepted")

    def exercise(self, public_missing, private_missing, reserved, requested, run):
        config = {
            "network_id": console.TAIRA_NETWORK_ID,
            "basic_auth": {"web_login": MARKER + "-login", "password": MARKER + "-password"},
            "torii_url": "https://localhost" if reserved else "https://torii.unit",
            "account": {
                "public_key": "<public>" if public_missing else PUBLIC,
                "private_key": "<private>" if private_missing else MARKER + "-key",
            },
        }
        if private_missing:
            config["account"]["chain_discriminant"] = 369
        cli = self.root / (MARKER + "-missing") if run == "executable" else self.cli
        env = {"SORASWAP_IROHA_CLI_BIN": "" if run == "workspace" else str(cli)}
        call = mock.Mock()
        if run == "exception":
            call.side_effect = subprocess.TimeoutExpired([MARKER], 20, output=MARKER, stderr=MARKER)
        else:
            stdout = {"success": f"{MARKER}\n  {ACCOUNT}  \n \n", "empty": " \n"}.get(run, MARKER)
            call.return_value = subprocess.CompletedProcess([], 7 if run == "failed" else 0, stdout, MARKER)
        prefix = mock.Mock(return_value="369")
        if run == "invalidPrefix":
            prefix.side_effect = ValueError(MARKER)

        with mock.patch.dict(os.environ, env), \
                mock.patch.object(console, "read_signer_config_secure", return_value=config), \
                mock.patch.object(console, "selected_iroha_root", side_effect=ValueError(MARKER)), \
                mock.patch.object(console, "infer_network_prefix", prefix), \
                mock.patch.object(console.subprocess, "run", call):
            try:
                signer = console.load_signer_binding("testnet", str(self.config), requested,
                                                     source="explicit", repo_root=self.root)
            except ValueError as exc:
                observed = ["error", str(exc)]
            else:
                observed = ["ok", signer.authority or "", *signer.warnings]
                state = console.ContractConsoleState(self.root, {"testnet": signer})
                snapshot = console.signer_snapshot(signer)
                catalog = state.load_environment("testnet")["signer"]
                self.assertEqual(snapshot, {**catalog, "warnings": catalog["warnings"][:len(signer.warnings)]})
                observed.extend(["catalog", *catalog["warnings"]])
                self.assertNotIn(MARKER, json.dumps(snapshot))
                if run != "success" or public_missing or private_missing:
                    self.assertFalse(signer.can_call)

        self.assertNotIn(MARKER, json.dumps(observed))
        if public_missing or run in {"workspace", "executable", "invalidPrefix"}:
            call.assert_not_called()
        else:
            call.assert_called_once_with(
                [str(cli), "--output-format", "text", "tools", "address", "convert",
                 "--network-prefix", "369", PUBLIC],
                env={}, close_fds=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                text=True, timeout=20, check=False,
            )
        return observed

    def test_lean_matches_loader_and_public_warnings(self):
        build_lean_modules("SoraSwap.SignerDiagnostics", "SoraSwap.CredentialRoute")
        runs = {
            "workspace": '.workspace "details"',
            "executable": '.executable "path"',
            "invalidPrefix": '.invalidPrefix "details"',
            "exception": '.exception "timeout"',
            "failed": '.finished 7 ["unpublished"] "stderr"',
            "empty": '.finished 0 [] "stderr"',
            "success": f'.finished 0 ["unpublished", "{ACCOUNT}"] "stderr"',
        }
        cases = []
        terms = []
        for pub, priv, endpoint, override in itertools.product(
                (False, True), (False, True), (False, True), (None, ACCOUNT, "other-account")):
            flags = ", ".join(json.dumps(x) for x in (self.config.name, pub, priv, endpoint))
            account = f'some "{override}"' if override else "none"
            for name, run in runs.items():
                if pub and name != "success":
                    continue  # Placeholder public keys skip conversion.
                terms.append(f"evaluate ⟨{flags}, {account}⟩ ({run})")
                cases.append((pub, priv, endpoint, override, name))
        program = """
import SoraSwap.SignerDiagnostics
import SoraSwap.CredentialRoute
open SoraSwap.SignerDiagnostics
def evaluate (p : Flags) (run : Run) : List String :=
  match Projection.load p (.parsed run) with
  | .error message => ["error", message]
  | .ok (authority, warnings) =>
    let cfg := if p.reservedEndpoint then none else some (SoraSwap.MutationConsent.Endpoint.mk "url" "origin")
    let extra := SoraSwap.CredentialRoute.Projection.notice cfg (some ("fixture", "password"))
    ["ok", authority.getD ""] ++ warnings ++ ["catalog"] ++ warnings ++ extra
#eval [""" + ",\n".join(terms) + "]\n"
        check = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                               cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        for case, expected in zip(cases, json.loads(check.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(self.exercise(*case), expected)

    def test_projection_rejects_diagnostic_drift(self):
        source, model = proof.CONSOLE.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ('TOML") from None', 'TOML") from ValueError(raw)'),
            ('    try:\n        config = tomllib.loads(raw',
             '    print(raw)\n    try:\n        config = tomllib.loads(raw'),
            ('return None, "unable to locate the Iroha workspace; set SORASWAP_IROHA_ROOT"',
             'return None, str(REPO_ROOT)'),
            ('"missing executable iroha CLI; check SORASWAP_IROHA_CLI_BIN"', 'str(iroha_cli)'),
            ('"invalid authority network prefix; check the chain discriminant"', 'str(environment)'),
            ('"--network-prefix",\n        network_prefix', '"--network-prefix",\n        public_key'),
            ("stdin=subprocess.DEVNULL,", "stdin=None,"),
            ("stderr=subprocess.DEVNULL,", "stderr=subprocess.PIPE,"),
            ("if completed.returncode != 0:", "if completed.returncode == 0:"),
            ('"failed to derive authority with sibling iroha CLI"', "completed.stderr"),
            ('"failed to derive authority with sibling iroha CLI"', "completed.stdout"),
            ('"failed to derive authority: empty iroha CLI output"', '"unexpected output"'),
            ("return lines[-1], None", "return lines[0], None"),
            ("config_label = resolved_path.name", "config_label = str(resolved_path)"),
            ("warnings: list[str] = []", "warnings: list[str] = [config_path]"),
            ('account.get("public_key")', 'account.get("private_key")'),
            ("basic_auth = (login, password)", "basic_auth = (login, password)\n        warnings.append(password)"),
            ('"private key in {config_label}', '"private key in {private_key}'),
            ("str(public_key), environment", "str(private_key), environment"),
            ("warnings.append(warning)", "warnings.append(str(private_key))"),
            ("authority_override != derived_authority", "authority_override == derived_authority"),
            ("warnings=warnings,", "warnings=[private_key],"),
        ):
            with self.subTest(old=old, new=new):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for old, new in (("code ≠ 0", "code = 0"), ("lines.reverse", "lines"),
                         ("p.basename", "p.requested.getD \"\""), ("warning.toList", "[]")):
            with self.subTest(lean=old), self.assertRaises(ValueError):
                proof.check(source, model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
