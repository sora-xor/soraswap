# SPDX-License-Identifier: Apache-2.0
"""Compare both browser POST gates with the Lean reader using synthetic inputs."""
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_nested_disclosure as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules
from test_privacy import sanitized


PROGRAM = r"""
import Lean
import SoraSwap.NestedDisclosure
import SoraSwap.BrowserExample
open Lean SoraSwap NestedDisclosure

-- A complete estimated browser send with the existing synthetic tools.
def amount : Item := ⟨"amount", .text "1", BodyCodec.quote "1"⟩
def inbound : Fields :=
  [("entrypoint", .text "fund_reserve"), ("payload", .entry "amount" false (.text "1") .empty)]

example : Protected id 2 BrowserExample.input BrowserExample.exchange BrowserExample.wire := by
  have copy : Copied id 2 inbound BrowserExample.input.prep.payload := by
    have item : ∀ x ∈ [amount], Encoded id 1 x.code x.value := by
      intro x mem
      obtain rfl := List.mem_singleton.mp mem
      exact .string "1"
    exact Encoded.object [amount] [amount] (.refl _) item
  refine protected_wire BrowserExample.concrete copy BrowserExample.fragments.fee ?_
  rw [dispatch, ite_eq_right (by decide)]
  exact BrowserExample.success

-- Sorting cannot erase a nonblank credential.
def secret : Item := ⟨"p:ass-word", .scalar "0", ['0']⟩
def other : Item := ⟨"other", .null, "null".toList⟩
example : Privacy.reject (inspect id 2
    ('{' :: ([','].intercalate ([other,secret].map Item.pair) ++ ['}']))) = true := by
  have items : ∀ x ∈ [other,secret], Encoded id 1 x.code x.value := by
    intro x mem
    simp at mem
    rcases mem with rfl | rfl
    · exact .null
    · exact .literal ['0'] (by decide) (by decide) (by decide)
  rw [(inspect_eq (Encoded.object [secret,other] _ (.swap _ _ []) items)).rejectEq]
  decide

example (ctx : SignedCalls.Context) (i : BrowserSubmission.Input ctx) :
    dispatch id [("payload", .entry "" false
      (.entry "password" false (.scalar "0") .empty) .empty)] i = none := by
  exact blocked (key := "password") (v := .scalar "0") i (by decide)
    (.child (.child .here)) (by decide)

structure Row where
  labels : List (String × String)
  body : List Nat
  display : Option String
  depth : Nat
  denied : Bool
  deriving FromJson

def checkRow (row : Row) :=
  let lower := fun k => (row.labels.lookup k).getD k
  let fields := BodyCodec.decode (row.body.map Nat.toUInt8)
  let tree := decoded lower row.depth (fields "payload")
  let shown := decoded lower row.depth row.display
  Privacy.reject tree == row.denied && Privacy.sanitize .console tree == shown &&
    Privacy.sanitize .trader tree == shown

def rows : Except String (List Row) := Json.parse INPUT >>= fromJson?
#eval rows.toOption.any fun rs => !rs.isEmpty && rs.all checkRow
"""


def vectors():
    yield None, False
    yield {}, False
    yield {"a": [None, False, 0, -1.25, [], {}, "x"]}, False
    yield {"note": '{"private_key":"text"}', "private_key_id": 23}, False
    yield {"signature_b64": "nested", "payload": {"a": "b"}}, False
    yield {"z": [1, {"pass:phrase": ""}], 'a"\\': "value"}, False
    yield {"token": None, "TOKEN": ""}, False
    yield {"authorization": {"kind": "Anyone", "value": None}}, True
    for value in (0, False, True, [], {}, " ", "synthetic"):
        yield {"nested": [[{"PRIVATE界KEY": value}]]}, True
    for name in sorted(console.SENSITIVE_REQUEST_KEYS):
        yield {"z": "first", "a": [{"nested": {":".join(name.upper()): "synthetic"}}]}, True
    yield {"z": [{"p" + "".join(map(chr, range(32))) + '"a\\ss,]}word': "x"}]}, True
    yield {"privateKey": 0}, True
    deep = {"api_key": 1}
    for _ in range(console.MAX_BROWSER_JSON_DEPTH - 5):
        deep = [deep]
    yield {"x": deep}, True


def lower_pairs(value):
    if isinstance(value, dict):
        for name, child in value.items():
            yield name, name.lower()
            yield from lower_pairs(child)
    if isinstance(value, list):
        for child in value:
            yield from lower_pairs(child)


class NestedDisclosure(unittest.TestCase):
    def handler(self, cls, data, denied):
        signer = console.SignerBinding(
            environment="fixture", config_path=Path("unused"), authority="alice",
            torii_url="https://offline.invalid", network_id="fixture", private_key="unused",
            public_key="unused", basic_auth=None, warnings=[])
        record = {"torii_url": signer.torii_url, "mutation_policy": {"allowed": True}}
        resolve = Mock(return_value=(record, signer))
        instance = object.__new__(cls)
        instance.server = SimpleNamespace(state=SimpleNamespace(resolve_environment=resolve, repo_root=ROOT))
        instance.path = "/api/call"
        instance.headers = {"Content-Type": "application/json", "Content-Length": str(len(data))}
        instance.rfile = BytesIO(data)
        with (patch.object(console, "execute_detached_contract_call", return_value={"ok": True}) as send,
              patch.object(console, "json_response") as response):
            instance.do_POST()
        self.assertEqual(response.call_count, 1)
        self.assertEqual(response.call_args.args[1], 400 if denied else 200)
        if denied:
            resolve.assert_not_called()
            send.assert_not_called()
            return None
        send.assert_called_once()
        self.assertTrue(send.call_args.kwargs["estimate_gas"])
        return send.call_args.kwargs["request_payload"]

    def test_classified_payloads(self):
        build_lean_modules("SoraSwap.NestedDisclosure", "SoraSwap.BrowserExample")
        rows = []
        selectors = dict(environment="fixture", authority="alice", contract_address="fixture-farm",
                         entrypoint="stake", gas_limit="auto")
        inputs = list(vectors())
        values = [value for value, _ in inputs]
        displays = sanitized("contract_console", values)
        self.assertEqual(displays, sanitized("trader", values))
        for (value, denied), shown in zip(inputs, displays, strict=True):
            body = dict(selectors, payload=value)
            data = json.dumps(body, ensure_ascii=False).encode()
            self.assertEqual(console.contains_sensitive_request_value(body), denied)
            for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
                with self.subTest(handler=cls.__name__, row=len(rows)):
                    proposed = self.handler(cls, data, denied)
                    if not denied:
                        self.assertEqual("payload" in proposed, value is not None)
                        self.assertEqual(proposed.get("payload"), value)
            # Also exercise the decoder on rejected structures. These are
            # offline comparisons only and never reach the signer.
            obj = dict(authority="alice", signature_b64="synthetic")
            if value is not None:
                obj["payload"] = value
            compact = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
            display = None if shown is None else json.dumps(
                shown, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
            rows.append(dict(labels=list(lower_pairs(value)), body=list(compact.encode()),
                             display=display, depth=console.MAX_BROWSER_JSON_DEPTH, denied=denied))
        data = json.dumps(json.dumps(rows, ensure_ascii=False), ensure_ascii=False)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True,
                                input=PROGRAM.replace("INPUT", data))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "true")

    def test_duplicate_and_unforwarded_fields(self):
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            self.handler(cls, b'{"payload":{"password":null,"password":""}}', True)
            self.handler(cls, b'{"ignored":{"secret":"synthetic"}}', True)

    def test_gate_drift(self):
        sources = [path.read_text() for path in (proof.CONSOLE, proof.TRADER, proof.MODEL)]
        proof.check(*sources)
        for i, old, new in (
            (0, "if contains_sensitive_request_value(body):", "if False:"),
            (0, "return explicit_sensitive_key_error(body)", "return None"),
            (0, "if sensitive_key_error:", "if not sensitive_key_error:"),
            (0, 'entry not in (None, "")', 'entry not in (None, "", 0)'),
            (0, 'return any(contains_sensitive_request_value(entry) for entry in value)', 'return False'),
            (1, "contract_console.explicit_sensitive_key_error(body)", "None"),
            (1, "if sensitive_key_error:", "if not sensitive_key_error:"),
            (1, 'request_payload["payload"] = body["payload"]', 'request_payload["payload"] = {}'),
            (1, 'environment = body.get("environment", "")', 'body.update({}); environment = body.get("environment", "")'),
            (2, 'fields.lookup "payload"', 'fields.lookup "other"'),
            (2, "if reject (request lower fields)", "if false"),
        ):
            with self.subTest(source=i, change=old):
                self.assertIn(old, sources[i])
                changed = sources.copy()
                changed[i] = changed[i].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check(*changed)


if __name__ == "__main__":
    unittest.main()
