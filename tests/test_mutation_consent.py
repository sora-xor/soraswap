"""Offline browser consent tests with synthetic signers and deployment trees."""
from contextlib import ExitStack
from io import BytesIO
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_mutation_consent as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

PROD = "SORASWAP_ALLOW_PRODUCTION_MUTATIONS"
TEST = "SORASWAP_ALLOW_TESTNET_MUTATIONS"
FLAGS = [(None, None), ("1", None), (None, "1"), ("1", "1"),
         ("true", "yes"), ("01", "1 "), ("1", "0"), ("0", "1")]
LABELS = ["local", "testnet", "production", "TESTNET", "custom"]
SIGNER = "https://torii.example.org"
SAME = "https://TORII.EXAMPLE.ORG:443"
# 4 and 5 model a signer with no retained URL after client validation.
# 6 selects a signer from another environment. 7 and 8 keep just the host.
ENDPOINTS = [None, SAME, "https://different.example.org", "not-a-url", None, SAME, SAME,
             "https://torii.example.org:444", "http://torii.example.org"]
CALLERS = [None, "alice", "mallory"]

PROGRAM = """import SoraSwap.MutationConsent
open SoraSwap.Privacy SoraSwap.MutationConsent SoraSwap.MutationConsent.Projection
def checkOne (name : String) (vars : Option String × Option String)
    (i : Nat) (caller : Option String) : List Nat :=
  let flags : Flags := fun k =>
    if k = "SORASWAP_ALLOW_PRODUCTION_MUTATIONS" then vars.1
    else if k = "SORASWAP_ALLOW_TESTNET_MUTATIONS" then vars.2 else none
  let cfg := if i = 4 ∨ i = 5 then none else some (Endpoint.mk "signer" "X")
  let dep : Deployment := match i with
    | 0 | 4 => .missing
    | 2 | 7 => .valid ⟨"deployment", "Y"⟩
    | 8 => if name = "production" then .invalid else .valid ⟨"deployment", "Z"⟩
    | 3 => .invalid
    | _ => .valid ⟨"deployment", "X"⟩
  let s : Scope := ⟨.browser caller, true, true, true, "alice", "net", name,
                    if i = 6 then "elsewhere" else name⟩
  let choice := dispatch String.toLower flags dep cfg s
  let errors := issues String.toLower flags (fun _ => ["stale"]) [name]
  [errors.length, match choice with
    | none => 0
    | some selected => if selected.url = "signer" then 1 else 2]
"""


def expected():
    build_lean_modules("SoraSwap.MutationConsent")

    def option(value):
        return "none" if value is None else "some " + json.dumps(value)

    flags = "[" + ", ".join(f"({option(p)}, {option(t)})" for p, t in FLAGS) + "]"
    callers = "[" + ", ".join(option(account) for account in CALLERS) + "]"
    inputs = f"""#eval ({json.dumps(LABELS)} : List String).flatMap fun label =>
  ({flags} : List (Option String × Option String)).flatMap fun vars =>
    (List.range {len(ENDPOINTS)}).flatMap fun i =>
      ({callers} : List (Option String)).map fun caller => checkOne label vars i caller
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=PROGRAM + inputs, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(result.stderr + result.stdout[:1000])
    return json.loads(result.stdout)


class ConsentTests(unittest.TestCase):
    def test_catalog_and_handlers(self):
        rows = product(LABELS, FLAGS, range(len(ENDPOINTS)), CALLERS)
        for (label, (prod, test), i, authority), (errors, choice) in zip(rows, expected(), strict=True):
            with self.subTest(label=label, flags=(prod, test), url=i, authority=authority), ExitStack() as stack:
                root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
                folder = root / "deployments" / label
                folder.mkdir(parents=True)
                if ENDPOINTS[i]:
                    (folder / "chain.latest.json").write_text(json.dumps({"torii_url": ENDPOINTS[i]}))
                signer = console.SignerBinding(
                    environment="elsewhere" if i == 6 else label, config_path=root / "unused",
                    authority="alice", torii_url=None if i in (4, 5) else SIGNER, network_id="net",
                    private_key="synthetic", public_key="synthetic", basic_auth=None, warnings=[], source="fixture")
                flags = {k: v for k, v in [(PROD, prod), (TEST, test)] if v is not None}
                stack.enter_context(patch.dict(os.environ, flags, clear=True))
                stack.enter_context(patch.object(console, "public_deployment_evidence_issues", return_value=["stale"]))
                console_state = console.ContractConsoleState(root, {label: signer})
                self.assertEqual(len(console.mutation_enabled_public_deployment_evidence_issues(console_state)), errors)
                request = {"environment": label, "contract_address": "address", "entrypoint": "run"}
                if authority:
                    request["authority"] = authority
                wire = json.dumps(request).encode()
                # Test the request-time gate independently of startup success.
                for cls, state in [(console.ContractConsoleHandler, console_state),
                                   (trader.TraderUiHandler, trader.TraderUiState(root, {label: signer}))]:
                    handler = object.__new__(cls)
                    handler.server = SimpleNamespace(state=state)
                    handler.path = "/api/call"
                    handler.headers = {"Content-Type": "application/json", "Content-Length": str(len(wire))}
                    handler.rfile = BytesIO(wire)
                    with patch.object(console, "json_response") as response, \
                            patch.object(console, "execute_detached_contract_call", return_value={"ok": True}) as call:
                        handler.do_POST()
                    response.assert_called_once()
                    if not choice:
                        call.assert_not_called()
                        self.assertIn(response.call_args.args[1], (400, 403))
                    else:
                        call.assert_called_once()
                        sent = call.call_args.kwargs
                        self.assertEqual(sent["torii_url"], SIGNER if choice == 1 else SAME)
                        self.assertIs(sent["signer"], signer)
                        self.assertEqual(sent["environment"], label)
                        self.assertEqual(sent["request_payload"]["authority"], "alice")

    def test_drift(self):
        sources = [path.read_text() for path in (proof.CONSOLE, proof.TRADER, proof.MODEL)]
        proof.check(*sources)
        common = [("bool(policy.get(\"allowed\"))", "True"),
                  ("raise PermissionError(reason)", "return"),
                  ("self.require_mutations_allowed(env_record)", "pass"),
                  ("return loaded, ", "return {}, "),
                  ("with_profile_guards(signer, self.", "with_profile_guards(signer, None and self."),
                  ("return self.server.state", "return None"),
                  ("send_browser_error(self, code)", "send_browser_error(self, code, message)"),
                  ("if evidence_issues:", "if False:"),
                  ("server.state = state", "server.state = None"),
                  ("if not torii_url:", "if False:"),
                  ("self.require_mutations_allowed(env_record)", "env_record.clear(); self.require_mutations_allowed(env_record)")]
        changes = [
            common + [("self.signers = signers", "self.signers = {}"),
                      (TEST, PROD), (PROD, TEST), ('os.environ.get(flag) == "1"', 'os.environ.get(flag) != "0"'),
                      ('environment.strip().lower()', 'environment.strip()'),
                      ('"allowed": enabled', '"allowed": True'),
                      ('deployment_origin != signer_origin', 'deployment_origin == signer_origin'),
                      ('"torii_url": effective_torii_url', '"torii_url": signer.torii_url'),
                      ('"mutation_policy": mutation_policy', '"mutation_policy": {}'),
                      ('environment_record.get("contracts")', 'environment_record.pop("contracts")'),
                      ('not in PUBLIC_MUTATION_ENVIRONMENTS', 'in PUBLIC_MUTATION_ENVIRONMENTS'),
                      ('issues.extend(public_deployment_evidence_issues(state.repo_root, environment))', 'pass')],
            common + [("return self.contract_console_state.signers", "return {}"),
                      ('loaded["preferred_contract_key"]', 'loaded["mutation_policy"]'),
                      ('self.contract_console_state.load_environment(environment)', 'dict()')],
            [(x, "false") for x in ("publicName normalized", "flags flag == some", "names.flatMap",
             "deployed.origin != configured.origin", "scope.entry", "select deployment signer",
             "permits flags (norm scope.requestedEnv)", "dispatch norm flags dep signer d.scope",
             "reaches (passed digest d) .sign stages", "else testnet")],
        ]
        for index, edits in enumerate(changes):
            for old, new in edits:
                with self.subTest(index=index, old=old):
                    self.assertIn(old, sources[index])
                    edited = sources.copy()
                    edited[index] = edited[index].replace(old, new)
                    with self.assertRaises(ValueError):
                        proof.check(*edited)


if __name__ == "__main__":
    unittest.main()
