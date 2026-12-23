"""Compare the real console's detached browser logic with the Lean projection."""
import ast
import base64
from copy import deepcopy
import io
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_call_budget as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

CAP = 50_000_000
TARGET = {"contract_address": "A", "entrypoint": "run"}
CODE = {"code_hash_hex": "a" * 64, "abi_hash_hex": "b" * 64}
TX = "f" * 64


def fee_charge(kind, amount):
    return {"kind": {"kind": kind, "value": None}, "asset_definition_id": "asset",
            "max_amount": amount}


def simulation(request, used):
    answer = {**TARGET, **CODE, "error": None, "fault": None, "ok": True,
              "gas_limit": request["gas_limit"], "gas_used": used}
    if used is None:
        answer.update(ok=False, fault={"kind": {"kind": "OutOfGas", "value": None}})
    return answer


def response(request, sent):
    # Construct a fresh DTO, including a separately allocated receipt, on each pass.
    hashes = dict.fromkeys(("tx_hash_hex", "entrypoint_hash_hex"), TX if sent else None)
    shared = {**TARGET, **CODE, **hashes, "dataspace": "fixture"}
    fee = deepcopy(request["fee_payment"])
    if not sent:
        fee["value"]["charge_limits"] = [fee_charge("nexus", "0.1")]
    receipt = {**shared, "operation_kind": "contract_call", "transport": "torii",
               "status": "submitted" if sent else "pending_signature", "gas_used": None,
               "gas_limit": fee["value"]["gas_limit"], "fee_payment": fee,
               "contract_alias": None, "payload_digest_hex": "d" * 64}
    payload = b"synthetic transaction"
    digest = console.iroha_transaction_signing_message(payload)
    return {**shared, "ok": True, "submitted": sent, "operation_receipt": receipt,
            "creation_time_ms": request["creation_time_ms"], "pipeline_status": None,
            "transaction_ttl_ms": request["transaction_ttl_ms"],
            "transaction_payload_b64": None if sent else base64.b64encode(payload).decode(),
            "signing_message_b64": None if sent else base64.b64encode(digest).decode()}


class CallBudgetTests(unittest.TestCase):
    def setUp(self):
        self.signer = console.SignerBinding(
            environment="local", config_path=Path("fixture"), authority="alice",
            torii_url="https://fixture.invalid", network_id="network", private_key="unused",
            public_key="public", basic_auth=None, warnings=[])
        for name, value in [("verify_local_call_intent", TX), ("sign_transaction_message_ed25519", "sig"),
                            ("raw_ed25519_public_key_hex", "public"), ("browser_call_time_ms", 100)]:
            self.enterContext(patch.object(console, name, return_value=value))

    def execute(self, upstream):
        return console.execute_detached_contract_call(
            upstream, environment="local", signer=self.signer, torii_url=self.signer.torii_url,
            request_payload={**TARGET, "authority": "alice", "payload": {}},
            timeout=1, estimate_gas=True)

    def test_lean_agrees_with_simulated_sequences(self):
        build_lean_modules("SoraSwap.CallBudget")
        cases = [[None], [0], [CAP + 1], [CAP], [41_666_666], [41_666_665, 1],
                 [1, 1_500_001], [1, 1_500_000], [1_250_001, 1_500_001], [20_000_000, 17]]
        cases.extend([[1] + [None] * retries + [1] for retries in range(17)])
        cases.append([1] + [None] * 17)
        checks, expected = [], []
        for replies in cases:
            recorded, requested = [], []
            remaining = iter(replies)

            def upstream(*, mode, request_payload, **_):
                if mode == "call-simulate":
                    used = next(remaining)
                    limit = request_payload["gas_limit"]
                    recorded.append(f"sample {limit} " + ("none" if used is None else f"(some {used})"))
                    return {"ok": True, "response_json": simulation(request_payload, used)}
                self.assertEqual(mode, "call-prepare")
                requested.append(request_payload["fee_payment"]["value"]["gas_limit"])
                return {"ok": False}

            self.execute(upstream)
            self.assertEqual(list(remaining), [], replies)
            checks.append("project [" + ", ".join(recorded) + "]")
            expected.append(requested[0] if requested else 0)
        self.assertEqual(expected[-2:], [CAP, 0])
        code = '''import SoraSwap.CallBudget
open SoraSwap.CallBudget
def t : Target := ⟨"A", "run"⟩
def sample (n : Nat) (used : Option Nat) : Reply := ⟨t, ⟨"a","b"⟩, n, used⟩
def project (rs : List Reply) := ((estimate t rs).map Prod.snd).getD 0
#eval [\n''' + ",\n".join(checks) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=code, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout), expected)

    def test_signing_and_admission(self):
        for fault in ("", "target", "code", "abi", "fee", "expired", "admission", "receipt"):
            with self.subTest(fault=fault):
                console.sign_transaction_message_ed25519.reset_mock()
                console.browser_call_time_ms.side_effect = [100, 120, 900100 if fault == "expired" else 150, 180]

                def upstream(*, mode, request_payload, **_):
                    if mode == "call-simulate":
                        data = simulation(request_payload, 100)
                        if fault == "target":
                            data["entrypoint"] = "other"
                        if fault == "code" and request_payload["gas_limit"] < CAP:
                            data["code_hash_hex"] = "c" * 64
                    else:
                        sent = mode == "call-submit"
                        if sent:
                            self.assertEqual(request_payload["fee_payment"]["value"]["charge_limits"],
                                             [fee_charge("nexus", "0.1")])
                        data = response(request_payload, sent)
                        receipt = data["operation_receipt"]
                        if fault == "abi":
                            data["abi_hash_hex"] = receipt["abi_hash_hex"] = "e" * 64
                        if fault == "fee":
                            receipt["fee_payment"]["value"]["gas_limit"] += 1
                        if sent and fault == "admission":
                            receipt["fee_payment"]["value"]["charge_limits"][0]["max_amount"] = "1"
                        if sent and fault == "receipt":
                            receipt["tx_hash_hex"] = "c" * 64
                    return {"ok": True, "response_json": data}

                result = self.execute(upstream)
                self.assertEqual(result["ok"], fault == "", result)
                self.assertEqual(console.sign_transaction_message_ed25519.call_count,
                                 int(fault in ("", "admission", "receipt")))

    def test_auto_browser_requests(self):
        # Exercise both real handlers through submission without network or key access.
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            for fields in ({}, {"payload": None}, {"payload": {}}, {"payload": {"fee_payment": "nested"}}):
                with self.subTest(route=cls.__name__, fields=fields):
                    raw = json.dumps({**TARGET, "environment": "local", "gas_limit": "auto",
                                      "creation_time_ms": 7, "transaction_ttl_ms": 9,
                                      "fee_payment": {}, **fields}).encode()
                    handler = object.__new__(cls)
                    handler.server = Mock()
                    handler.server.state.resolve_environment.return_value = (
                        {"torii_url": self.signer.torii_url, "mutation_policy": {"allowed": True}}, self.signer)
                    handler.path = "/api/call"
                    handler.headers = {"Content-Type": "application/json", "Content-Length": str(len(raw))}
                    handler.rfile = io.BytesIO(raw)
                    calls = []

                    def upstream(*, mode, request_payload, **_):
                        calls.append((mode, deepcopy(request_payload)))
                        if mode == "call-simulate":
                            data = simulation(request_payload, 1)
                        else:
                            data = response(request_payload, mode == "call-submit")
                        return {"ok": True, "response_json": data}

                    handler.execute_upstream_request = upstream
                    with patch.object(console, "json_response") as reply:
                        handler.do_POST()
                    self.assertTrue(reply.call_args.args[2]["ok"], reply.call_args)
                    base = {**TARGET, "authority": "alice"}
                    if fields.get("payload") is not None:
                        base.update(fields)
                    fee = console.authority_fee_payment_intent(1_500_000)
                    prepared = {**base, "fee_payment": fee, "creation_time_ms": 100, "transaction_ttl_ms": 900_000}
                    draft = response(prepared, False)
                    self.assertEqual(calls, [
                        ("call-simulate", {**base, "gas_limit": CAP}),
                        ("call-simulate", {**base, "gas_limit": 1_500_000}),
                        ("call-prepare", prepared),
                        ("call-submit", {**prepared, "fee_payment": draft["operation_receipt"]["fee_payment"],
                                         "transaction_payload_b64": draft["transaction_payload_b64"],
                                         "public_key_hex": "public", "signature_b64": "sig"}),
                    ])

    def test_charge_boundaries(self):
        for amount, accepted in [(str(2**511-1), True), (str(2**511), False),
                                 ("0." + "0"*27 + "1", True), ("0." + "0"*28 + "1", False),
                                 ("0", False), ("1.0", False), ("0.01", True)]:
            for kinds in [("nexus",), ("nexus", "pipeline_gas"), ("pipeline_gas", "nexus"),
                          ("nexus", "nexus")]:
                fee = console.authority_fee_payment_intent(CAP)
                fee["value"]["charge_limits"] = [fee_charge(kind, amount) for kind in kinds]
                with self.subTest(amount=amount, kinds=kinds):
                    try:
                        console.validate_authority_fee_payment_intent(
                            fee, expected_gas_limit=CAP, context="test", allow_quoted_charge_limits=True)
                    except ValueError:
                        ok = False
                    else:
                        ok = True
                    self.assertEqual(ok, accepted and list(kinds) == sorted(set(kinds)))

    def test_projection_rejects_drift(self):
        source, model = proof.CONSOLE.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in [
            ("used * 6 + 4", "used * 7 + 4"), ("limit * 5 + 3", "limit * 5 + 4"),
            ("0 < used <= limit", "0 <= used <= limit"), ("len(fraction) > 28", "len(fraction) > 29"),
            ("(1 << 511) - 1", "(1 << 512) - 1"), ("kind_order <= previous", "kind_order < previous"),
            ("hashes != simulated_hashes", "hashes == simulated_hashes"),
            ("preserve_shell_timing: bool = False", "preserve_shell_timing: bool = True"),
            ("if preserve_shell_timing:", "if preserve_shell_timing or estimate_gas:"),
            ('"transaction_ttl_ms": BROWSER_CALL_TTL_MS', '"transaction_ttl_ms": 17'),
            ('stable != expected_preparation["stable"]', 'False'),
            ('"fee_payment": prepared["stable"]["fee_payment"]', '"fee_payment": {}'),
            ('"gas_limit": gas_limit', '"gas_limit": 0'),
            ('submitted["entrypoint_hash_hex"] != expected_hash', 'False'),
        ]:
            with self.subTest(source=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for old in ("50000000", "limit = cap", "r.code = code", "s.created = created",
                    "feeOK s.gas s.fee", "estimate target rs", "c.scale ≤ 28", "(-1) fee.charges"):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, "0"))

    def test_browser_source_drift(self):
        for route in (proof.CONSOLE, proof.TRADER):
            source = route.read_text()
            for old, new in [
                ('body.get("gas_limit") == "auto"', 'body.get("gas_limit") != "auto"'),
                ("estimate_gas=estimate_gas,", "estimate_gas=False,"),
                ("estimate_gas=estimate_gas,", "estimate_gas=estimate_gas, preserve_shell_timing=True,"),
                ('"payload" in body and body["payload"] is not None', 'body.get("payload")'),
                ('["payload"] = body["payload"]', '["payload"] = {}'),
                ('"entrypoint": entrypoint,', '"entrypoint": entrypoint, "contract_alias": "other",'),
            ]:
                with self.subTest(route=route.name, change=new):
                    self.assertIn(old, source)
                    with self.assertRaises(ValueError):
                        proof.browser_call(ast.parse(source.replace(old, new)), trader=route == proof.TRADER)

    def test_browser_lean_drift(self):
        source, model, browser = proof.CONSOLE.read_text(), proof.MODEL.read_text(), proof.BROWSER.read_text()
        for old, new in [
            ("p.replies p.created p.stable", "[] p.created p.stable"),
            ("Prod.snd).getD 0", "Prod.snd).getD CallBudget.cap"),
            ("i.prep.draft, i.native", "i.prep.raw, i.native"),
            ('"payload" => i.prep.payload', '"payload" => none'),
            ("some i.prep.raw.initialAccount", "some i.prep.raw.outbound"),
            ("toString CallBudget.window", "toString i.prep.stable.ttl"),
            ("i.writeFee i.prep.stable.fee", 'i.writeFee ⟨"authority", i.prep.gas, []⟩'),
            ("0 < bs.length", "0 ≤ bs.length"),
            ("bs.length ≤ 256", "bs.length ≤ 257"),
            ("33 ≤ b.toNat", "32 ≤ b.toNat"),
            ("b.toNat ≤ 126", "b.toNat ≤ 127"),
            ("nonceAllowed i.nonce", "true"),
            ("e.draft) .send stages", "e.draft) .sign stages"),
            ("r.stable = d.prep.stable", "r.stable = r.stable"),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, browser)
                with self.assertRaises(ValueError):
                    proof.check(source, model, browser=browser.replace(old, new))


if __name__ == "__main__":
    unittest.main()
