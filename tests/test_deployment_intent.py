# SPDX-License-Identifier: Apache-2.0
"""Exercise the native handoff without invoking the helper, a signer or a network."""

import base64
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_deployment_intent as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules
from test_call_budget import CAP, CODE, TARGET, TX, response, simulation


PROGRAM = r"""
import Lean
import SoraSwap.DeploymentIntent
import SoraSwap.BrowserExample
open Lean SoraSwap DeploymentIntent

set_option maxRecDepth 4096

deriving instance FromJson for CallBudget.Code, Deployment, Contract

structure Row where
  records : List Deployment
  contracts : List Contract
  expected : Option String
  deriving FromJson

def fixtureQuery : Query := ⟨"fixture","A",BrowserExample.code⟩
def agrees (r : Row) :=
  ((DeploymentIntent.select r.records r.contracts fixtureQuery).map
    (fun x => x.contract.artifact)) == r.expected

-- The earlier browser fixture used a placeholder exchange code. Connect
-- the actual synthetic simulated code to both sides of native verification.
open BrowserExample (code context wire endpoint)
def exchange := {BrowserExample.exchange with
  code := code.codeHash, artifact := code.codeHash, native := by
    intro _
    have old := BrowserExample.exchange.native rfl
    unfold Privacy.Source.intentChecks at *
    rw [show BrowserExample.exchange.code = BrowserExample.exchange.artifact from rfl,
      beq_self_eq_true] at old
    rw [beq_self_eq_true]
    exact old}
def client := {BrowserExample.input with native := fun _ _ => ⟨exchange,rfl⟩}
theorem signed : client.send = some (exchange,wire) := by
  refine (BrowserSubmission.Input.send_iff ..).mpr ⟨?_,
    ((BrowserSubmission.Input.send_iff ..).mp BrowserExample.success).2.1,
    BrowserExample.submitted_ok⟩
  have yes : client.attempt.destination = some endpoint := BrowserExample.destination
  unfold BrowserSignatures.record
  split
  · rename_i off
    rw [yes] at off
    cases off
  · rfl

def sent : BrowserSubmission.Delivery context :=
  ⟨client,exchange,wire,signed,BrowserExample.delivery.decoded⟩
def record : Deployment :=
  ⟨"cover.v1.deploy.json","testnet",SignedExample.address,"cover.v1","cover",code⟩
def file : Contract := ⟨"cover.v1","cover","compiled/cover.to",true,".ko",true,".to"⟩

theorem invoked :
    invoke [record] [file] sent.prep (DetachedSigning.Projection.digest context.blake) =
      some ⟨record,file⟩ := by
  apply launch.mpr
  constructor
  · have prior := BrowserExample.reached
    simp [Privacy.Source.stages,Privacy.reaches] at prior
    change Privacy.reaches _ .verify Privacy.Source.stages = true
    simp [Privacy.Source.stages,Privacy.reaches]
    exact ⟨prior.1,prior.2.1,prior.2.2.1,prior.2.2.2.1,prior.2.2.2.2.1⟩
  · exact ⟨rfl, by decide, rfl, rfl, rfl, by decide, by simp, rfl, rfl⟩

theorem witness : Source [record] [file] sent (fun _ => true) (fun _ => code.codeHash) where
  checked := by rw [verdict,invoked]; rfl
  copied := rfl
  read := by intros; rfl

example : ∃ x, Local [record] [file] (query sent.prep) x ∧
    context.fields sent.sent.req.body "contract_address" = some x.record.address := by
  obtain ⟨x,ok,_,_,addr,_⟩ := delivered witness
  exact ⟨x,ok,addr⟩

example : invoke [record,record] [file] sent.prep
    (DetachedSigning.Projection.digest context.blake) = none := ambiguous (by decide)

def rows : Except String (List Row) := Json.parse INPUT >>= fromJson?
#eval rows.toOption.any fun rs => !rs.isEmpty && rs.all agrees
"""


NAME = "cover.v1"
ALIAS = "cover"
FILE = "artifacts/compiled/cover.to"
NETWORK = "hash:" + "AB" * 32 + "#B99E"


def deployment(key=NAME, *, filename=None, **fields):
    row = dict(contract_key=key, contract_alias=ALIAS, contract_address="A", environment="fixture", **CODE)
    row.update(fields)
    return filename or f"{key}.deploy.json", row


def contract(name=NAME, alias=ALIAS, source="test.ko", artifact=FILE):
    return dict(name=name, alias=alias, source=source, artifact=artifact)


def cases():
    local, entry = deployment(), contract()
    unrelated = deployment("bad", contract_address="B")
    other = contract("extra.v2", "extra", artifact="artifacts/compiled/extra.to")
    yield "single", [local], [entry], True
    yield "order", [unrelated, local], [other, entry], True
    yield "reversed", [local, unrelated], [entry, other], True
    yield "none", [], [entry], False
    yield "duplicate", [local, deployment("extra.v2")], [entry, other], False
    yield "invalid second match", [deployment("bad"), local], [entry], False
    for key in ("a..b", ".x", "a.", "a", "x-a.y", "a.雪", "a.B", "a.K", "_1.x_a.0"):
        yield f"key {key}", [deployment(key)], [contract(key)], key == "_1.x_a.0"
    for field, value in [
        ("environment", "other"), ("filename", "wrong.deploy.json"),
        ("contract_address", "B"), ("code_hash_hex", "f" * 64),
        ("abi_hash_hex", "f" * 64), ("contract_alias", "other"),
    ]:
        yield field, [deployment(**{field: value})], [entry], False
    yield "wrong name", [local], [other], False
    yield "duplicate name", [local], [entry, {**other, "name": NAME}], False
    yield "duplicate artifact", [local], [entry, {**other, "artifact": FILE}], False
    yield "unknown source", [local], [contract(source="gone.ko")], False
    yield "source suffix", [local], [contract(source="test.txt")], False
    yield "outside", [local], [contract(artifact="artifacts/compiled/../outside.to")], False
    yield "suffix", [local], [contract(artifact=FILE + ".bak")], False


def write_project(root, records, entries):
    folder = root / "deployments" / "fixture"
    folder.mkdir(parents=True)
    rows = []
    for filename, row in records:
        (folder / filename).write_text(json.dumps(row))
        rows.append(dict(filename=filename, environment=row["environment"], address=row["contract_address"],
                         key=row["contract_key"], alias=row["contract_alias"],
                         code=dict(codeHash=row["code_hash_hex"], abiHash=row["abi_hash_hex"])))
    (root / "test.ko").touch()
    (root / "test.txt").touch()
    manifest = []
    contracts = []
    for entry in entries:
        manifest.append("[[contracts]]")
        manifest.extend(f"{k} = {json.dumps(v)}" for k, v in entry.items())
        source = root / entry["source"]
        path = (root / entry["artifact"]).resolve()
        contracts.append(dict(name=entry["name"], alias=entry["alias"], artifact=str(path),
                              sourceFile=source.is_file(), sourceSuffix=source.suffix,
                              compiled=path.is_relative_to(root / "artifacts/compiled"),
                              suffix=path.suffix))
    (root / "iroha.contracts.toml").write_text("\n".join(manifest))
    return dict(records=rows, contracts=contracts)


class DeploymentIntentTests(unittest.TestCase):
    def attempt(self, root, handler, expected, *, stop=None):
        signer = console.SignerBinding(
            environment="fixture", config_path=root / "unused.toml", authority="alice",
            torii_url="https://fixture.invalid", network_id=NETWORK, private_key="unused",
            public_key="unused", basic_auth=None, warnings=[])
        env = {"torii_url": signer.torii_url, "mutation_policy": {"allowed": True}}
        server = SimpleNamespace(resolve_environment=Mock(return_value=(env, signer)), repo_root=root)
        instance = object.__new__(handler)
        instance.server = SimpleNamespace(state=server)
        instance.path = "/api/call"
        params = {**TARGET, "authority": "alice", "environment": "fixture",
                  "gas_limit": "auto", "payload": {"amount": 1}}
        data = json.dumps(params).encode()
        instance.headers = {"Content-Type": "application/json", "Content-Length": str(len(data))}
        instance.rfile = BytesIO(data)
        trace = []

        def upstream(*, request_payload, mode, **_):
            trace.append(mode)
            if mode == "call-simulate":
                body = simulation(request_payload, CAP)
                if stop == "code":
                    body["code_hash_hex"] = "f" * 64
            else:
                body = response(request_payload, mode == "call-submit")
                if stop == "bytes" and mode == "call-prepare":
                    body["transaction_payload_b64"] = base64.b64encode(b"synthetic transactioN").decode()
            return {"ok": True, "response_json": body}

        def native(argv, **options):
            trace.append("native")
            self.assertEqual(argv, ["offline-helper", "verify-call", "--config", str(signer.config_path),
                                    "--artifact", str(root / FILE)])
            frame = options["input"]
            split = 4 + int.from_bytes(frame[:4], "little")
            intent = json.loads(frame[4:split])
            self.assertEqual(frame[split:], b"synthetic transactioN" if stop == "bytes" else b"synthetic transaction")
            mismatch = frame[split:] != b"synthetic transaction"
            self.assertEqual(intent["code_hash_hex"], CODE["code_hash_hex"])
            self.assertEqual(intent["contract_address"], TARGET["contract_address"])
            self.assertEqual(intent["payload"], params["payload"])
            self.assertNotIn("private_key", intent)
            network = "hash:" + "CD" * 32 + "#2A02" if stop == "network" else NETWORK
            reply = dict(network_id=network, tx_hash_hex=TX)
            return subprocess.CompletedProcess(argv, int(stop == "helper" or mismatch), json.dumps(reply).encode())

        def sign(*_):
            trace.append("sign")
            return "synthetic"

        with (patch.dict(os.environ, SORASWAP_CONTRACT_DEPLOY_BIN="offline-helper"),
              patch.object(console.shutil, "which", return_value="offline-helper"),
              patch.object(handler, "execute_upstream_request", side_effect=upstream),
              # Model a digest collision. Only the byte comparison can stop this substitution.
              patch.object(console, "iroha_transaction_signing_message", return_value=b"x" * 32),
              patch.object(console, "browser_call_time_ms", return_value=100),
              patch.object(console, "raw_ed25519_public_key_hex", return_value="fixture"),
              patch.object(console, "json_response") as result,
              patch.object(console, "sign_transaction_message_ed25519", side_effect=sign),
              patch.object(console.subprocess, "run", side_effect=native) as verify):
            instance.do_POST()
        result.assert_called_once()
        stages = ["call-simulate", "call-prepare"]
        if expected and stop != "code":
            stages.append("native")
            if stop is None:
                stages += ["sign", "call-submit"]
        self.assertEqual(trace, stages, result.call_args)
        return verify.call_args.args[0][-1] if verify.called else None

    def test_local_selection_and_signing(self):
        build_lean_modules("SoraSwap.DeploymentIntent", "SoraSwap.BrowserExample")
        rows = []
        for name, records, entries, allow in cases():
            with self.subTest(case=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                row = write_project(root, records, entries)
                for handler in (console.ContractConsoleHandler, trader.TraderUiHandler):
                    actual = self.attempt(root, handler, allow)
                    self.assertEqual(actual, str(root / FILE) if allow else None)
                    if name == "single":
                        for denied in ("network", "helper", "code", "bytes"):
                            self.attempt(root, handler, allow, stop=denied)
                rows.append({**row, "expected": actual})
        literal = json.dumps(json.dumps(rows, ensure_ascii=False), ensure_ascii=False)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PROGRAM.replace("INPUT", literal),
                                text=True, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "true")

    def test_selection_guard_drift(self):
        sources = [proof.CONSOLE.read_text(), proof.TOOLCHAIN.read_text(), proof.MODEL.read_text()]
        proof.check(*sources)
        for index, before, after in [
            (0, "if len(matches) != 1:", "if not matches:"),
            (0, 'or record.get("environment") != environment:', ":"),
            (0, 'artifact = contract["artifact"]', 'artifact = request["artifact"]'),
            (0, "artifact: Path | None = None,", 'artifact: Path | None = Path("other.to"),'),
            (1, "if artifact in outputs:", "if False:"),
            (1, 'or artifact.suffix != ".to":', ":"),
            (2, "guard (c.alias == r.alias)", "guard true"),
        ]:
            with self.subTest(replaced=before):
                altered = list(sources)
                self.assertIn(before, altered[index])
                altered[index] = altered[index].replace(before, after)
                with self.assertRaises(ValueError):
                    proof.check(*altered)
