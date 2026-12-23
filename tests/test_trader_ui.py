import base64
from native_deployment_fixture import response as native_deploy_response
import importlib.util
import io
import json
import os
import sys
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from pathlib import Path
from unittest import mock


REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_ROOT = REPO_ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS_ROOT))

# Keep the same console module as any already imported trader handler. Replacing
# sys.modules here detached that handler from the signing and transport mocks.
import serve_contract_console as contract_console

TRADER_MODULE_PATH = SCRIPTS_ROOT / "serve_trader_ui.py"
TRADER_MODULE_NAME = "soraswap_trader_ui"
trader_spec = importlib.util.spec_from_file_location(TRADER_MODULE_NAME, TRADER_MODULE_PATH)
trader_ui = importlib.util.module_from_spec(trader_spec)
sys.modules[TRADER_MODULE_NAME] = trader_ui
assert trader_spec.loader is not None
trader_spec.loader.exec_module(trader_ui)

TRADER_FIXTURE_SERVER_MODULE_PATH = REPO_ROOT / "tests" / "run_trader_fixture_server.py"
TRADER_FIXTURE_SERVER_MODULE_NAME = "soraswap_trader_fixture_test_support"
trader_fixture_server_spec = importlib.util.spec_from_file_location(
    TRADER_FIXTURE_SERVER_MODULE_NAME,
    TRADER_FIXTURE_SERVER_MODULE_PATH,
)
trader_fixture_server = importlib.util.module_from_spec(trader_fixture_server_spec)
sys.modules[TRADER_FIXTURE_SERVER_MODULE_NAME] = trader_fixture_server
assert trader_fixture_server_spec.loader is not None
trader_fixture_server_spec.loader.exec_module(trader_fixture_server)

TAIRA_NETWORK_ID = "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"


def canonical_hash_literal(raw_hash: str) -> str:
    body = raw_hash.upper()
    return f"hash:{body}#{contract_console.iroha_literal_crc16('hash', body):04X}"


def current_deploy_response(
    *,
    contract_address: str,
    contract_alias: str,
    dataspace_id: str,
    deploy_nonce: int,
    code_hash_hex: str,
    chain_id: str,
    torii_url: str,
) -> dict[str, object]:
    return native_deploy_response(chain=chain_id, alias=contract_alias, address=contract_address,
                                 nonce=deploy_nonce, code_hash=code_hash_hex, abi_hash="4" * 64)


def current_deployment_record(
    *,
    chain_fingerprint: dict[str, object],
    contract_address: str = "irohac1routerfixture",
    deploy_nonce: int = 12,
) -> dict[str, object]:
    contract_alias = "dlmm_router::dlmm.universal"
    dataspace_alias = "universal"
    dataspace_id = "0"
    code_hash_hex = "3" * 64
    return {
        "contract_key": "dlmm.dlmm_router",
        "generated_at": "20260406T000000Z",
        "environment": "testnet",
        "contract_source": "contracts/dlmm/dlmm_router.ko",
        "contract_alias": contract_alias,
        "dataspace_alias": dataspace_alias,
        "dataspace_id": dataspace_id,
        "contract_address": contract_address,
        "deploy_nonce": deploy_nonce,
        "code_hash_hex": code_hash_hex,
        "abi_hash_hex": "4" * 64,
        "deploy_strategy": "soraswap_contract_deploy",
        "chain_fingerprint": chain_fingerprint,
        "response": current_deploy_response(
            contract_address=contract_address,
            contract_alias=contract_alias,
            dataspace_id=dataspace_id,
            deploy_nonce=deploy_nonce,
            code_hash_hex=code_hash_hex,
            chain_id=str(chain_fingerprint["chain"]),
            torii_url=str(chain_fingerprint["torii_url"]),
        ),
    }


def write_json(path: Path, payload: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def write_migration_register(root: Path, rows: list[tuple[str, str, str]] | None = None) -> None:
    if rows is None:
        rows = [("dlmm.dlmm_router", "DLMM router", "ported")]
    path = root / "docs" / "parity" / "migration_register.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = [
        "| Module | Scope | Status | Notes |",
        "| --- | --- | --- | --- |",
    ]
    for module, scope, status in rows:
        lines.append(f"| {module} | {scope} | {status} | fixture |")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def write_public_readiness_evidence(root: Path, environment_name: str, chain: dict[str, object]) -> None:
    environment = root / "deployments" / environment_name
    chain_fingerprint = {
        "torii_url": chain["torii_url"],
        "chain": chain["chain"],
        "block_1_hash": chain["block_1_hash"],
    }
    write_json(
        environment / "nested_call_probe.latest.json",
        {
            "generated_at": "20260406T000040Z",
            "environment": environment_name,
            "chain_fingerprint": chain_fingerprint,
            "supported": True,
            "state_bytes_roundtrip_supported": True,
            "nested_call_supported": True,
            "nested_asset_ops_supported": True,
        },
    )
    write_json(
        environment / "preflight.latest.json",
        {
            "generated_at": "20260406T000050Z",
            "target_environment": environment_name,
            "status": "ready",
            "blockers": [],
            "warnings": [],
            "environment": {
                "mutations_allowed": True,
                "oracle_client_config_present": True,
                "oracle_client_config_valid": True,
                "oracle_account_derivable": True,
                "oracle_account_distinct": True,
                "oracle_client_config_source": "fixture",
            },
            "endpoint": {
                "mcp_http_status": "200",
                "mcp": {
                    "enabled": True,
                    "metadata_valid": True,
                    "protocol_version": "2026-07-28",
                    "server_name": "iroha-torii-mcp",
                    "server_version": "0.0.0-dev",
                    "tool_count": 12,
                    "toolset_version": "fixture-tools-v1",
                },
                "health_issues": [],
                "health": {
                    "status": {"http_status": "200", "json_available": True},
                    "sumeragi": {"http_status": "200", "json_available": True},
                },
            },
            "chain": {
                "fingerprint_available": True,
                "fingerprint": chain_fingerprint,
                "saved_snapshot_exists": True,
                "saved_snapshot_matches": True,
                "saved_snapshot_environment": environment_name,
            },
            "nested_call_probe": {
                "latest_exists": True,
                "matches_current_chain": True,
                "generated_at": "20260406T000040Z",
                "environment": environment_name,
                "chain_fingerprint": chain_fingerprint,
                "supported": True,
            },
            "signer": {
                "authority_derivable": True,
                "account_exists": True,
                "assets_query_available": True,
                "fee_balance": "1",
            },
        },
    )


class TraderUiFixture:
    def __init__(self) -> None:
        self.tempdir = tempfile.TemporaryDirectory()
        self.root = Path(self.tempdir.name)
        write_migration_register(self.root)
        (self.root / "ui" / "trader").mkdir(parents=True, exist_ok=True)
        (self.root / "ui" / "trader" / "index.html").write_text(
            "<!doctype html><html><body>trader fixture</body></html>",
            encoding="utf-8",
        )
        (self.root / "contracts" / "dlmm").mkdir(parents=True, exist_ok=True)
        (self.root / "contracts" / "dlmm" / "dlmm_router.ko").write_text(
            "// fixture router contract\n",
            encoding="utf-8",
        )
        environment = self.root / "deployments" / "testnet"
        self.chain = {
            "generated_at": "20260406T000000Z",
            "torii_url": "https://taira.sora.org",
            "chain": "test-chain",
            "block_1_hash": "block-1",
            "environment": "testnet",
        }
        self.chain_fingerprint = {
            "torii_url": self.chain["torii_url"],
            "chain": self.chain["chain"],
            "block_1_hash": self.chain["block_1_hash"],
        }
        write_json(environment / "chain.latest.json", self.chain)
        write_public_readiness_evidence(self.root, "testnet", self.chain)
        write_json(
            environment / "contracts.latest.json",
            {
                "generated_at": "20260406T000000Z",
                "status": "completed",
                "environment": "testnet",
                "chain_fingerprint": self.chain_fingerprint,
                "contracts": [current_deployment_record(chain_fingerprint=self.chain_fingerprint)],
            },
        )
        write_json(
            environment / "dlmm.dlmm_router.manifest.json",
            {
                "generated_at": "20260406T000200Z",
                "environment": "testnet",
                "contract_key": "dlmm.dlmm_router",
                "code_hash": canonical_hash_literal("3" * 64),
                "abi_hash": canonical_hash_literal("4" * 64),
                "entrypoints": [
                    {"name": "router_config", "kind": {"kind": "View"}, "params": [], "return_type": "tuple"},
                    {
                        "name": "route_swap",
                        "kind": {"kind": "Kotoage"},
                        "params": [
                            {"name": "amount_in", "type_name": "quantity"},
                            {"name": "input_is_base", "type_name": "int"},
                            {"name": "min_out", "type_name": "quantity"},
                        ],
                        "return_type": "quantity",
                    },
                ]
            },
        )

    def write_completed_deploy_evidence(self, *, include_contract_record: bool = True) -> None:
        environment = self.root / "deployments" / "testnet"
        write_json(
            environment / "deploy.latest.json",
            {
                "generated_at": "20260406T000100Z",
                "status": "completed",
                "environment": "testnet",
                "chain_fingerprint": self.chain_fingerprint,
                "phases": {
                    "preflight": {
                        "status": "completed",
                        "detail": {
                            "signer_ready_check": {
                                "status": "completed",
                            },
                        },
                    },
                    "compile": {"status": "completed"},
                    "nested_call_probe": {"status": "completed"},
                    "deploy": {"status": "completed"},
                    "bootstrap_contract_state": {"status": "completed"},
                    "deployment_records_snapshot": {"status": "completed"},
                },
            },
        )
        if not include_contract_record:
            return
        write_json(
            environment / "dlmm.dlmm_router.deploy.json",
            {
                **current_deployment_record(chain_fingerprint=self.chain_fingerprint),
                "generated_at": "20260406T000200Z",
            },
        )

    def close(self) -> None:
        self.tempdir.cleanup()


DETACHED_TEST_PRIVATE_KEY = "8026209d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
DETACHED_TEST_PUBLIC_KEY = "ed0120d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
DETACHED_TEST_TRANSACTION = b"canonical-trader-prepared-transaction"
DETACHED_TEST_TRANSACTION_B64 = base64.b64encode(DETACHED_TEST_TRANSACTION).decode("ascii")
DETACHED_TEST_SIGNING_MESSAGE_B64 = base64.b64encode(
    contract_console.iroha_transaction_signing_message(DETACHED_TEST_TRANSACTION)
).decode("ascii")


def make_signer(
    *,
    environment: str = "testnet",
    authority: str = "i105fixture",
    torii_url: str = "https://taira.sora.org",
    private_key: str | None = DETACHED_TEST_PRIVATE_KEY,
    public_key: str | None = DETACHED_TEST_PUBLIC_KEY,
) -> contract_console.SignerBinding:
    return contract_console.SignerBinding(
        environment=environment,
        config_path=Path("/tmp/test-trader-signer.toml"),
        authority=authority,
        torii_url=torii_url,
        network_id=TAIRA_NETWORK_ID,
        private_key=private_key,
        public_key=public_key,
        basic_auth=("user", "fixture-pass-42"),
        warnings=[],
        source="explicit",
    )


def contract_call_response(*, submitted: bool, gas_limit: int, creation_time_ms: int) -> dict[str, object]:
    fee_payment = contract_console.authority_fee_payment_intent(gas_limit)
    fee_payment["value"]["charge_limits"] = [{"kind": {"kind": "nexus", "value": None},
        "asset_definition_id": "6TEAJqbb8oEPmLncoNiMRbLEK6tw", "max_amount": "75"}]
    receipt = {
        "operation_kind": "contract_call",
        "contract_alias": None,
        "gas_used": None,
        "tx_hash_hex": None,
        "entrypoint_hash_hex": None,
        "status": "submitted" if submitted else "pending_signature",
        "transport": "torii",
        "dataspace": "apps",
        "contract_address": "irohac1routerfixture",
        "code_hash_hex": "45" * 32,
        "abi_hash_hex": "67" * 32,
        "entrypoint": "route_swap",
        "gas_limit": gas_limit,
        "fee_payment": fee_payment,
        "payload_digest_hex": "89" * 32,
    }
    if submitted:
        receipt["tx_hash_hex"] = "ab" * 32
        receipt["entrypoint_hash_hex"] = "ab" * 32
    return {
        "ok": True,
        "submitted": submitted,
        "dataspace": "apps",
        "contract_address": "irohac1routerfixture",
        "code_hash_hex": "45" * 32,
        "abi_hash_hex": "67" * 32,
        "transaction_ttl_ms": 900_000,
        "pipeline_status": None,
        "creation_time_ms": creation_time_ms,
        "tx_hash_hex": "ab" * 32 if submitted else None,
        "entrypoint_hash_hex": "ab" * 32 if submitted else None,
        "transaction_payload_b64": None if submitted else DETACHED_TEST_TRANSACTION_B64,
        "signing_message_b64": None if submitted else DETACHED_TEST_SIGNING_MESSAGE_B64,
        "entrypoint": "route_swap",
        "operation_receipt": receipt,
    }


class RunningTraderServer:
    def __init__(self, state: trader_ui.TraderUiState) -> None:
        self.server = trader_ui.FastThreadingHTTPServer(("127.0.0.1", 0), trader_ui.TraderUiHandler)
        self.server.state = state  # type: ignore[attr-defined]
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    @property
    def base_url(self) -> str:
        host, port = self.server.server_address
        return f"http://{host}:{port}"

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, exc_type, exc, tb):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=5)


def request_json(url: str, payload: dict | None = None) -> tuple[int, dict]:
    if payload is None:
        request = urllib.request.Request(url)
    else:
        request = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            method="POST",
            headers={"Content-Type": "application/json"},
        )
    try:
        with urllib.request.urlopen(request, timeout=5) as response:
            return response.status, json.loads(response.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        try:
            return exc.code, json.loads(exc.read().decode("utf-8"))
        finally:
            exc.close()


def request_response(url: str) -> tuple[int, object, bytes]:
    with urllib.request.urlopen(urllib.request.Request(url), timeout=5) as response:
        return response.status, response.headers, response.read()


def assert_browser_security_headers(testcase: unittest.TestCase, headers: object) -> None:
    testcase.assertEqual(headers.get("X-Content-Type-Options"), "nosniff")
    testcase.assertEqual(headers.get("X-Frame-Options"), "DENY")
    testcase.assertEqual(headers.get("Referrer-Policy"), "no-referrer")
    testcase.assertEqual(headers.get("Cross-Origin-Opener-Policy"), "same-origin")
    testcase.assertEqual(headers.get("Cross-Origin-Resource-Policy"), "same-origin")
    testcase.assertEqual(
        headers.get("Permissions-Policy"),
        "camera=(), geolocation=(), microphone=(), payment=(), usb=()",
    )
    testcase.assertEqual(
        headers.get("Content-Security-Policy"),
        contract_console.BROWSER_SECURITY_HEADERS["Content-Security-Policy"],
    )


class TraderRollupFixtureTests(unittest.TestCase):
    def test_fractional_fills_keep_exact_amounts_with_approximate_prices(self) -> None:
        state = trader_fixture_server.MockToriiState()
        authority = "fractional-buyer"
        state.append_swap_fill(authority, 1, "0.5", "0.25", "0.1999999999999999999999999999")
        query = {"authority": [authority]}
        item, = state.swaps_fills_rollup(query)["items"]
        self.assertEqual(item["amountIn"], "0.5")
        self.assertEqual(item["amountOut"], "0.25")
        self.assertEqual(item["minOut"], "0.1999999999999999999999999999")
        self.assertEqual(item["price"], 2)
        self.assertAlmostEqual(item["protectionRatio"], 0.25)
        candle, = state.swaps_candles_rollup(query)["items"]
        self.assertEqual(candle["close"], 2)
        self.assertEqual(candle["baseVolume"], 0.5)
        self.assertEqual(candle["quoteVolume"], 0.25)
        activity, = state.trader_activity_rollup(query)["items"]
        self.assertEqual(activity["event_kind"], "swap_executed")
        self.assertEqual(activity["contract_address"], trader_fixture_server.FIXTURE_ROUTER_ADDRESS)
        self.assertEqual(activity["execution_hash_hex"], item["executionHash"])
        self.assertEqual(activity["payload"], {
            "record_id": str(item["recordId"]), "input_is_base": "1", "amount_in": "0.5",
            "amount_out": "0.25", "min_out": item["minOut"],
        })
        self.assertEqual(state.mirror_swap_history(item["recordId"]), [
            authority, "1", "0.5", "0.25", item["minOut"], str(activity["block_height"]),
        ])

    def test_fractional_inventory_is_exact_and_incomplete_basis_stays_unknown(self) -> None:
        state = trader_fixture_server.MockToriiState()
        authority = "fractional-seller"
        state.append_swap_fill(authority, 1, "0.3", "0.3", "0")
        state.append_swap_fill(authority, 0, "0.1", "0.2", "0")
        state.append_swap_fill(authority, 0, "0.2", "0.4", "0")
        metrics = state.compute_swap_metrics(authority)
        self.assertEqual(metrics["openQuoteAmount"], 0)
        self.assertAlmostEqual(metrics["realizedPnlBase"], 0.3)
        self.assertEqual(metrics["winRate"], 1)
        state.append_swap_fill(authority, 1, "0.1", "0.1", "0")
        state.append_swap_fill(authority, 0, "0.1000000000000000000000000001", "0.2", "0")
        metrics = state.compute_swap_metrics(authority)
        self.assertAlmostEqual(metrics["totalBaseRealized"], 0.8)
        for field in ("realizedPnlBase", "unrealizedPnlBase", "totalPnlBase", "winRate"):
            self.assertIsNone(metrics[field])
        self.assertEqual(state.build_module_cards(authority)[0]["hero"], "Unknown")


class TraderLaunchpadAllocationTests(unittest.TestCase):
    def setUp(self) -> None:
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.torii = "https://127.0.0.1:9090"
        trader_fixture_server.build_fixture_repo(root, self.torii)
        self.signer = make_signer(
            environment="fixture", authority=trader_fixture_server.FIXTURE_AUTHORITY, torii_url=self.torii,
        )
        self.state = trader_ui.TraderUiState(root, {"fixture": self.signer})
        self.proxy = self.enterContext(mock.patch.object(contract_console, "proxy_torii_request"))
        server = self.enterContext(RunningTraderServer(self.state))
        self.url = server.base_url + "/api/launchpad/allocation"
        self.body = {
            "environment": "fixture", "authority": self.signer.authority,
            "contract_address": trader_fixture_server.FIXTURE_LAUNCHPAD_ADDRESS,
            "allocation": r'東/割当,"1"\a',
        }
        self.values = {
            "AllocationSale": r'銘柄/round,"1"\b', "AllocationBuyer": self.signer.authority,
            "AllocationPaymentAmount": "9007199254740994.0000000000000000000000000001",
            "AllocationSaleAmount": "300", "AllocationClaimed": "0.125", "AllocationRefunded": "0",
            "SaleAsset": trader_fixture_server.QUOTE_ASSET_ID, "PaymentAsset": trader_fixture_server.BASE_ASSET_ID,
            "Closed": "1", "Successful": "1", "Seeded": "1", "SeedDeadlineSlot": "170",
            "ClaimInventory": "1000", "ClaimStartSlot": "100", "ClaimEndSlot": "200",
        }
        allocation = json.dumps(self.body["allocation"], ensure_ascii=False)
        sale = json.dumps(self.values["AllocationSale"], ensure_ascii=False)
        self.paths = [
            f"{field}/json-{allocation if field.startswith('Allocation') else sale}" for field in self.values
        ]

    def record(self, *, discovery=False, missing=()) -> dict:
        paths = self.paths[:2] if discovery else self.paths[:]
        entries = []
        for path in paths:
            field = path.split("/", 1)[0]
            entry = {"path": path, "found": field not in missing}
            if entry["found"]:
                entry["value_json"] = self.values[field]
            entries.append(entry)
        return {
            "contract_address": self.body["contract_address"], "paths": paths, "entries": entries,
            "offset": 0, "limit": len(paths),
        }

    def lookup(self, *records) -> tuple[int, dict]:
        self.proxy.reset_mock()
        self.proxy.side_effect = [(200, json.dumps(record), "application/json") for record in records]
        return request_json(self.url, self.body)

    def test_reads_only_exact_quoted_selectors_as_the_bound_signer(self) -> None:
        status, result = self.lookup(self.record(discovery=True), self.record())
        self.assertEqual(status, 200, result)
        self.assertEqual(result, {
            "ok": True, "environment": "fixture", "contract_address": self.body["contract_address"],
            "allocation": self.body["allocation"], "state": self.values,
        })
        self.assertEqual(self.proxy.call_args_list, [
            mock.call(
                torii_url=self.torii, path="/v1/contracts/state", method="GET", payload=None,
                query={
                    "contract_address": self.body["contract_address"], "paths": ",".join(paths),
                    "include_value": "false", "decode": "json",
                },
                basic_auth=self.signer.basic_auth, timeout=10, canonical_signer=self.signer, environment="fixture",
            )
            for paths in (self.paths[:2], self.paths)
        ])

    def test_unsuccessful_sale_can_have_no_seed_deadline(self) -> None:
        self.values.update(Successful="0", Seeded="0", AllocationClaimed="0")
        del self.values["SeedDeadlineSlot"]
        status, result = self.lookup(self.record(discovery=True), self.record(missing={"SeedDeadlineSlot"}))
        self.assertEqual(status, 200, result)
        self.assertEqual(result["state"], self.values)

    def test_rejects_unbound_signers_wrong_deployments_and_selector_overrides_before_reading(self) -> None:
        for changes, expected in (
            ({"authority": "other"}, 400), ({"environment": "missing"}, 404),
            ({"contract_address": trader_fixture_server.FIXTURE_ROUTER_ADDRESS}, 400),
            ({"paths": "Other/json-1"}, 400), ({"allocation": 1}, 400),
            ({"environment": ["fixture"]}, 400), ({"authority": {}}, 400),
            ({"allocation": ""}, 400), ({"allocation": " padded"}, 400), ({"allocation": "東" * 86}, 400),
            ({"allocation": "x\u202ey"}, 400), ({"allocation": "e\u0301"}, 400),
            ({"allocation": "wrong#id"}, 400), ({"allocation": "two words"}, 400),
        ):
            with self.subTest(changes=changes):
                status, result = request_json(self.url, self.body | changes)
                self.assertEqual(status, expected, result)
                self.assertFalse(result["ok"])
        signers = self.state.contract_console_state.signers
        signers["fixture"] = make_signer(environment="other", authority=self.signer.authority, torii_url=self.torii)
        self.assertEqual(request_json(self.url, self.body)[0], 400)
        signers.clear()
        self.assertEqual(request_json(self.url, self.body)[0], 400)
        self.proxy.assert_not_called()

    def test_stops_discovery_for_unknown_or_foreign_allocations(self) -> None:
        for missing, error in (({"AllocationSale", "AllocationBuyer"}, "does not exist"), (set(), "does not belong")):
            with self.subTest(missing=missing):
                self.values["AllocationBuyer"] = "other"
                status, result = self.lookup(self.record(discovery=True, missing=missing))
                self.assertEqual(status, 400, result)
                self.assertIn(error, result["error"])
                self.assertNotIn("state", result)
                self.proxy.assert_called_once()

    def test_discovery_and_full_record_must_agree_on_sale_and_buyer(self) -> None:
        for index, error in ((0, "sale changed"), (1, "does not belong")):
            with self.subTest(index=index):
                full = self.record()
                full["entries"][index]["value_json"] = "other"
                status, result = self.lookup(self.record(discovery=True), full)
                self.assertEqual(status, 400, result)
                self.assertIn(error, result["error"])
                self.assertNotIn("state", result)
                self.assertEqual(self.proxy.call_count, 2)

    def test_rejects_partial_reordered_or_malformed_torii_records(self) -> None:
        full = self.record()
        entries = full["entries"]
        for name, invalid in (
            ("contract", full | {"contract_address": trader_fixture_server.FIXTURE_ROUTER_ADDRESS}),
            ("selectors", full | {"paths": self.paths[::-1]}),
            ("order", full | {"entries": entries[::-1]}),
            ("truncated", full | {"entries": entries[:-1]}),
            ("offset", full | {"offset": False}),
            ("limit", full | {"limit": len(entries) - 1}),
            ("required", self.record(missing={"ClaimInventory"})),
            ("deadline", self.record(missing={"SeedDeadlineSlot"})),
            ("flag", full | {"entries": [entries[0] | {"found": 1}, *entries[1:]]}),
            ("numeric", full | {"entries": [*entries[:2], entries[2] | {"value_json": 5}, *entries[3:]]}),
            ("extra", full | {"entries": [entries[0] | {"value": "raw"}, *entries[1:]]}),
        ):
            with self.subTest(name=name):
                status, result = self.lookup(self.record(discovery=True), invalid)
                self.assertEqual(status, 400, result)
                self.assertFalse(result["ok"])
                self.assertNotIn("state", result)
                self.assertEqual(self.proxy.call_count, 2)

    def test_does_not_forward_upstream_connection_details(self) -> None:
        self.proxy.side_effect = OSError("private connection details")
        status, result = request_json(self.url, self.body)
        self.assertEqual(status, 502, result)
        self.assertFalse(result["ok"])
        self.assertNotIn("private connection details", result["error"])


class TraderUiBackendTests(unittest.TestCase):
    def setUp(self) -> None:
        self.fixture = TraderUiFixture()
        self.state = trader_ui.TraderUiState(self.fixture.root, {})

    def tearDown(self) -> None:
        self.fixture.close()

    def test_argument_parser_rejects_invalid_ports(self) -> None:
        parser = trader_ui.build_argument_parser()
        self.assertEqual(parser.parse_args(["--port", "65535"]).port, 65535)

        for value in ("0", "-1", "65536", "not-a-port", "1.5"):
            with self.subTest(value=value):
                with mock.patch("sys.stderr", new=io.StringIO()):
                    with self.assertRaises(SystemExit) as error:
                        parser.parse_args(["--port", value])
                self.assertEqual(error.exception.code, 2)

    def test_fixture_enforces_exact_launchpad_allocation_payloads(self) -> None:
        state = trader_fixture_server.MockToriiState()

        for entrypoint in ("claim_allocation", "refund_allocation"):
            with self.subTest(entrypoint=entrypoint, payload="canonical"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": trader_fixture_server.FIXTURE_LAUNCHPAD_ADDRESS,
                        "entrypoint": entrypoint,
                        "payload": {"allocation": "alloc-alpha"},
                    }
                )
                self.assertNotIn("error", response)
                self.assertEqual(
                    state.contract_events[-1]["payload"],
                    {"allocation": "alloc-alpha"},
                )

            with self.subTest(entrypoint=entrypoint, payload="retired-sale-field"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": trader_fixture_server.FIXTURE_LAUNCHPAD_ADDRESS,
                        "entrypoint": entrypoint,
                        "payload": {"sale": "seed-alpha", "allocation": "alloc-alpha"},
                    }
                )
                self.assertEqual(response, {"error": "invalid_payload_schema"})

            with self.subTest(entrypoint=entrypoint, payload="missing-allocation"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": trader_fixture_server.FIXTURE_LAUNCHPAD_ADDRESS,
                        "entrypoint": entrypoint,
                        "payload": {},
                    }
                )
                self.assertEqual(response, {"error": "invalid_payload_schema"})

    def test_fixture_enforces_current_payloads_of_fixed_contracts(self) -> None:
        state = trader_fixture_server.MockToriiState()
        canonical_calls = [
            (trader_fixture_server.FIXTURE_VAULTS_ADDRESS, "deposit", {"vault_id": "n3x-savings", "amount": "250"}),
            (
                trader_fixture_server.FIXTURE_VAULTS_ADDRESS,
                "request_redeem",
                {"vault_id": "n3x-savings", "request_id": "redeem-1", "shares": "40"},
            ),
            (trader_fixture_server.FIXTURE_VAULTS_ADDRESS, "claim_redeem", {"request_id": "redeem-1"}),
            (
                trader_fixture_server.FIXTURE_COVER_ADDRESS,
                "register_policy",
                {
                    "lower_bound": "9000",
                    "upper_bound": "11000",
                    "payout_amount": "260",
                    "term_slots": "7200",
                    "breach_duration_slots": "10",
                    "required_observations": "2",
                    "covered_notional": "1100",
                    "premium_paid": "32",
                },
            ),
            (
                trader_fixture_server.FIXTURE_N3X_ADDRESS,
                "deposit_and_mint",
                {"usdt_in": "3334", "usdc_in": "3333", "kusd_in": "3333"},
            ),
            (
                trader_fixture_server.FIXTURE_MARGIN_ADDRESS,
                "approve_exposure",
                {"market_id": "perps-btc", "account_key": "alice", "max_exposure": "300"},
            ),
            (
                trader_fixture_server.FIXTURE_OPTIONS_FACTORY_ADDRESS,
                "fund_series_collateral",
                {"series_id": "12", "amount": "1000"},
            ),
            (
                trader_fixture_server.FIXTURE_OPTIONS_FACTORY_ADDRESS,
                "withdraw_series_collateral",
                {"series_id": "12", "amount": "100"},
            ),
            (trader_fixture_server.FIXTURE_OPTIONS_FACTORY_ADDRESS, "settle_expired_position", {"position_id": "77"}),
            (trader_fixture_server.FIXTURE_OPTIONS_FACTORY_ADDRESS, "close_series", {"series_id": "12"}),
            (trader_fixture_server.FIXTURE_LAUNCHPAD_ADDRESS, "close_due_sale", {"sale": "seed-alpha"}),
            (trader_fixture_server.FIXTURE_DLMM_HOOKS_ADDRESS, "remove_stale_twamm", {"order_id": "twamm-1"}),
        ]
        for contract_address, entrypoint, payload in canonical_calls:
            with self.subTest(entrypoint=entrypoint, payload="canonical"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": contract_address,
                        "entrypoint": entrypoint,
                        "payload": payload,
                    }
                )
                self.assertNotIn("error", response)
                self.assertEqual(state.activities[-1]["contract_entrypoint"], entrypoint)

        retired_calls = [
            (
                trader_fixture_server.FIXTURE_VAULTS_ADDRESS,
                "deposit",
                {"vault_id": "n3x-savings", "position_id": "pos-1", "amount": "250"},
            ),
            (
                trader_fixture_server.FIXTURE_VAULTS_ADDRESS,
                "request_redeem",
                {
                    "vault_id": "n3x-savings",
                    "request_id": "redeem-1",
                    "position_id": "pos-1",
                    "shares": "40",
                    "claim_slot": "1",
                },
            ),
            (
                trader_fixture_server.FIXTURE_COVER_ADDRESS,
                "register_policy",
                {
                    "lower_bound": "9000",
                    "upper_bound": "11000",
                    "payout_amount": "260",
                    "monitoring_window_slots": "3",
                    "required_observations": "2",
                    "covered_notional": "1100",
                    "premium_paid": "32",
                },
            ),
        ]
        for contract_address, entrypoint, payload in retired_calls:
            with self.subTest(entrypoint=entrypoint, payload="retired"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": contract_address,
                        "entrypoint": entrypoint,
                        "payload": payload,
                    }
                )
                self.assertEqual(response, {"error": "invalid_payload_schema"})

    def test_fixture_enforces_the_twamm_start_slot_rule_above_height_one(self) -> None:
        state = trader_fixture_server.MockToriiState()
        height = state.current_height()
        self.assertGreater(height, 1)

        def schedule(order_id: str, start_slot: int) -> dict:
            return state.submit_call(
                {
                    "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                    "contract_address": trader_fixture_server.FIXTURE_DLMM_HOOKS_ADDRESS,
                    "entrypoint": "schedule_twamm",
                    "payload": {
                        "order_id": order_id,
                        "input_is_base": "1",
                        "total_in": "1000",
                        "slice_in": "100",
                        "min_total_out": "950",
                        "interval_slots": "2",
                        "start_slot": str(start_slot),
                    },
                }
            )

        # The call lands in the next block, so the start slot must be at least that block and
        # at most the maximum wait after it.
        self.assertEqual(schedule("twamm-stale", 1), {"error": "InvalidStartSlot"})
        self.assertEqual(schedule("twamm-now", height), {"error": "InvalidStartSlot"})
        self.assertEqual(
            schedule("twamm-far", height + 1 + trader_fixture_server.TWAMM_MAX_WAIT_SLOTS + 1),
            {"error": "InvalidStartSlot"},
        )
        self.assertEqual(state.current_height(), height)
        accepted = schedule("twamm-next", height + 12)
        self.assertNotIn("error", accepted)
        self.assertEqual(state.current_height(), height + 1)
        self.assertEqual(state.contract_events[-1]["block_height"], height + 1)

    def test_chain_height_proxy_reads_status_blocks(self) -> None:
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})
        upstream_bodies = iter(["4321", "0", '"4321"'])

        def fake_proxy(torii_url, path, *, method, payload, query, basic_auth, timeout, accept="application/json", canonical_signer=None, environment=None):
            self.assertEqual(path, "/status/blocks")
            self.assertEqual(method, "GET")
            self.assertEqual(query, {})
            return 200, next(upstream_bodies), "application/json"

        with mock.patch.object(contract_console, "proxy_torii_request", side_effect=fake_proxy) as proxy:
            with RunningTraderServer(state) as server:
                ok_status, ok_payload = request_json(
                    f"{server.base_url}/api/status/blocks?environment=testnet&private_key=drop-me"
                )
                zero_status, zero_payload = request_json(f"{server.base_url}/api/status/blocks?environment=testnet")
                text_status, text_payload = request_json(f"{server.base_url}/api/status/blocks?environment=testnet")
                missing_status, missing_payload = request_json(f"{server.base_url}/api/status/blocks")

        self.assertEqual(ok_status, 200)
        self.assertTrue(ok_payload["ok"])
        self.assertEqual(ok_payload["block_height"], 4321)
        self.assertEqual(ok_payload["query"], {})
        for status, payload in ((zero_status, zero_payload), (text_status, text_payload)):
            self.assertEqual(status, 502)
            self.assertFalse(payload["ok"])
            self.assertEqual(payload["error_code"], "invalid_upstream_block_height")
            self.assertNotIn("block_height", payload)
        self.assertEqual(missing_status, 400)
        self.assertFalse(missing_payload["ok"])
        self.assertIn("environment is required", missing_payload["error"])
        self.assertEqual(proxy.call_count, 3)

    def test_fixture_enforces_exact_perps_payloads_and_current_views(self) -> None:
        state = trader_fixture_server.MockToriiState()
        canonical_payloads = {
            "open_position": {
                "market_id": "1",
                "size": "-520",
                "margin": "120",
                "requested_leverage_bps": "40000",
            },
            "modify_position": {
                "position_id": "7",
                "size_delta": "-40",
                "margin_delta": "-10",
                "requested_leverage_bps": "40000",
            },
            "add_margin": {"position_id": "7", "amount": "24"},
            "remove_margin": {"position_id": "7", "amount": "12"},
            "close_position": {"position_id": "7"},
            "claim_funding_owed": {"position_id": "9007199254740993"},
        }

        for entrypoint, payload in canonical_payloads.items():
            with self.subTest(entrypoint=entrypoint, payload="canonical"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": trader_fixture_server.FIXTURE_PERPS_ADDRESS,
                        "entrypoint": entrypoint,
                        "payload": payload,
                    }
                )
                self.assertNotIn("error", response)
                self.assertEqual(state.contract_events[-1]["payload"], payload)

        retired_open_payload = {
            **canonical_payloads["open_position"],
            "position_id": "8",
        }
        retired_modify_payload = {
            key: value
            for key, value in canonical_payloads["modify_position"].items()
            if key != "requested_leverage_bps"
        }
        retired_modify_payload["market_id"] = "1"
        for entrypoint, payload in (
            ("open_position", retired_open_payload),
            ("modify_position", retired_modify_payload),
            ("claim_funding_owed", {}),
            ("claim_funding_owed", {"position_id": "7", "amount": "20"}),
            ("claim_funding_owed", {"position_id": "7.5"}),
        ):
            with self.subTest(entrypoint=entrypoint, payload="retired"):
                response = state.submit_call(
                    {
                        "authority": trader_fixture_server.FIXTURE_AUTHORITY,
                        "contract_address": trader_fixture_server.FIXTURE_PERPS_ADDRESS,
                        "entrypoint": entrypoint,
                        "payload": payload,
                    }
                )
                self.assertEqual(response, {"error": "invalid_payload_schema"})

        self.assertEqual(
            state.view(trader_fixture_server.FIXTURE_PERPS_ADDRESS, "engine_config", {}),
            [
                "usdt#soraswap.universal",
                "perps-custody@universal",
                "perps-oracle@universal",
                0,
                2,
                8,
                201,
                202,
                64,
            ],
        )
        self.assertEqual(
            state.view(trader_fixture_server.FIXTURE_PERPS_ADDRESS, "collateral_pool_state", {}),
            ["perps-custody@universal", 1000, 110, 890],
        )
        self.assertEqual(
            state.view(
                trader_fixture_server.FIXTURE_PERPS_ADDRESS,
                "market_oracle_state",
                {"market_id": 1},
            ),
            [10000, 10000, 25, 100, 174],
        )

    def test_access_log_redacts_sensitive_query_values(self) -> None:
        class FakeHandler:
            state = mock.Mock(contract_console_state=mock.Mock(signers={}))

            def address_string(self) -> str:
                return "127.0.0.1"

        stderr = io.StringIO()
        with mock.patch("sys.stderr", new=stderr):
            trader_ui.TraderUiHandler.log_message(
                FakeHandler(),
                "%s %s %s",
                '"GET /api/pipeline/transactions/status?environment=testnet&hash=pending'
                '&private_key=drop-me&bearer_token=token-secret&password=password-secret'
                '&access_token=access-secret&refreshToken=refresh-secret'
                '&callback=https%3A%2F%2Fuser%3Acallback-secret%40node.example.invalid%2Fpath'
                '&payload=%7B%22password%22%3A%22nested-password%22%2C%22visible%22%3A%22ok%22%7D'
                f'&long={"x" * (contract_console.ACCESS_LOG_QUERY_VALUE_CHARS + 1)}'
                '&visible=ok HTTP/1.1"',
                "200",
                "-",
            )

        log = stderr.getvalue()
        self.assertIn("private_key=[redacted]", log)
        self.assertIn("bearer_token=[redacted]", log)
        self.assertIn("password=[redacted]", log)
        self.assertIn("access_token=[redacted]", log)
        self.assertIn("refreshToken=[redacted]", log)
        self.assertIn("callback=[redacted]", log)
        self.assertIn("payload=[redacted]", log)
        self.assertIn(f"long=[truncated:{contract_console.ACCESS_LOG_QUERY_VALUE_CHARS + 1}]", log)
        self.assertIn("visible=ok", log)
        self.assertNotIn("drop-me", log)
        self.assertNotIn("token-secret", log)
        self.assertNotIn("password-secret", log)
        self.assertNotIn("callback-secret", log)
        self.assertNotIn("access-secret", log)
        self.assertNotIn("refresh-secret", log)
        self.assertNotIn("nested-password", log)
        self.assertNotIn("%22password%22", log)
        self.assertNotIn("x" * (contract_console.ACCESS_LOG_QUERY_VALUE_CHARS + 1), log)

    def test_http_responses_include_browser_security_headers(self) -> None:
        with RunningTraderServer(self.state) as server:
            static_status, static_headers, static_body = request_response(f"{server.base_url}/")
            api_status, api_headers, api_body = request_response(f"{server.base_url}/api/catalog")

        self.assertEqual(static_status, 200)
        self.assertIn(b"trader fixture", static_body)
        assert_browser_security_headers(self, static_headers)
        self.assertEqual(static_headers.get("Cache-Control"), "no-store")

        self.assertEqual(api_status, 200)
        self.assertIn(b"generated_at", api_body)
        assert_browser_security_headers(self, api_headers)
        self.assertEqual(api_headers.get("Cache-Control"), "no-store")

    def test_catalog_prefers_dlmm_router(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        catalog = self.state.load_catalog()
        environment = catalog["environments"][0]

        self.assertEqual(catalog["repo_name"], self.fixture.root.name)
        self.assertEqual(catalog["repo_root"], self.fixture.root.name)
        self.assertNotIn(str(self.fixture.root.parent), json.dumps(catalog))
        self.assertEqual(catalog["preferred_contract_key"], "dlmm.dlmm_router")
        self.assertEqual(environment["preferred_contract"]["contract_key"], "dlmm.dlmm_router")

    def test_trader_proxy_rejects_out_of_range_browser_gas_limits(self) -> None:
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})

        with mock.patch.object(contract_console, "proxy_torii_request") as proxy:
            with RunningTraderServer(state) as server:
                batch_status, batch_payload = request_json(
                    f"{server.base_url}/api/view/batch",
                    {
                        "environment": "testnet",
                        "authority": "i105fixture",
                        "items": [{"contract_address": "irohac1routerfixture", "entrypoint": "router_config"}],
                        "gas_limit": 0,
                    },
                )
                call_status, call_payload = request_json(
                    f"{server.base_url}/api/call",
                    {
                        "environment": "testnet",
                        "contract_address": "irohac1routerfixture",
                        "entrypoint": "route_swap",
                        "authority": "i105fixture",
                        "gas_limit": contract_console.MAX_BROWSER_GAS_LIMIT + 1,
                    },
                )

        self.assertEqual(batch_status, 400)
        self.assertFalse(batch_payload["ok"])
        self.assertIn("gas_limit must be between", batch_payload["error"])
        self.assertEqual(call_status, 400)
        self.assertFalse(call_payload["ok"])
        self.assertIn("gas_limit must be between", call_payload["error"])
        proxy.assert_not_called()

    @mock.patch.object(contract_console, "verify_local_call_intent", autospec=True, return_value="ab" * 32)
    def test_trader_call_uses_exact_two_phase_detached_signing(self, verify_intent) -> None:
        self.fixture.write_completed_deploy_evidence()
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})
        captured_payloads: list[dict] = []

        def fake_proxy(torii_url, path, *, method, payload, query, basic_auth, timeout, accept="application/json", canonical_signer=None, environment=None):
            self.assertEqual(path, "/v1/contracts/call")
            self.assertEqual(method, "POST")
            captured_payloads.append(payload)
            return (
                200,
                json.dumps(contract_call_response(
                    submitted=len(captured_payloads) == 2, gas_limit=123456,
                    creation_time_ms=payload["creation_time_ms"],
                )),
                "application/json",
            )

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=False):
            with mock.patch.object(contract_console, "proxy_torii_request", side_effect=fake_proxy):
                with RunningTraderServer(state) as server:
                    status, payload = request_json(
                        f"{server.base_url}/api/call",
                        {
                            "environment": "testnet",
                            "contract_address": "irohac1routerfixture",
                            "entrypoint": "route_swap",
                            "gas_limit": 123456,
                            "payload": {
                                "amount_in": "10",
                                "input_is_base": "1",
                                "min_out": "9",
                            },
                        },
                    )

        verify_intent.assert_called_once()
        self.assertEqual(status, 200)
        self.assertTrue(payload["ok"])
        self.assertEqual(len(captured_payloads), 2)
        self.assertNotIn("gas_limit", captured_payloads[0])
        self.assertNotIn("private_key", json.dumps(captured_payloads))
        self.assertEqual(
            captured_payloads[0]["fee_payment"],
            contract_console.authority_fee_payment_intent(123456),
        )
        self.assertEqual(captured_payloads[1]["fee_payment"]["value"]["charge_limits"][0]["max_amount"], "75")
        self.assertEqual(captured_payloads[1]["transaction_payload_b64"], DETACHED_TEST_TRANSACTION_B64)
        self.assertNotIn("transaction_payload_b64", captured_payloads[0])
        self.assertEqual(
            captured_payloads[1]["public_key_hex"],
            DETACHED_TEST_PUBLIC_KEY.removeprefix("ed0120"),
        )
        self.assertEqual(captured_payloads[1]["creation_time_ms"], captured_payloads[0]["creation_time_ms"])
        self.assertEqual([call["transaction_ttl_ms"] for call in captured_payloads], [900_000, 900_000])
        self.assertEqual(verify_intent.call_args.args[3], captured_payloads[0])

    def test_trader_proxy_rejects_json_number_manifest_numeric_arguments(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})

        with mock.patch.object(contract_console, "proxy_torii_request") as proxy:
            with RunningTraderServer(state) as server:
                status, payload = request_json(
                    f"{server.base_url}/api/call",
                    {
                        "environment": "testnet",
                        "contract_address": "irohac1routerfixture",
                        "entrypoint": "route_swap",
                        "payload": {
                            "amount_in": 10,
                            "input_is_base": "1",
                            "min_out": "9",
                        },
                    },
                )

        self.assertEqual(status, 400)
        self.assertFalse(payload["ok"])
        self.assertIn(
            "payload.amount_in for manifest type quantity must be an exact canonical JSON string",
            payload["error"],
        )
        proxy.assert_not_called()

    def test_read_proxy_caps_large_history_windows(self) -> None:
        query = trader_ui.bounded_read_proxy_query(
            "/v1/contracts/rollups/swaps/fills",
            {
                "environment": ["testnet"],
                "authority": ["i105fixture@universal"],
                "limit": ["999999"],
                "offset": ["-5"],
                "private_key": ["should-not-forward"],
            },
        )

        self.assertEqual(query["authority"], "i105fixture@universal")
        self.assertEqual(query["limit"], "500")
        self.assertEqual(query["offset"], "0")
        self.assertNotIn("environment", query)
        self.assertNotIn("private_key", query)

    def test_read_proxy_caps_bucket_interval_and_text_filters(self) -> None:
        query = trader_ui.bounded_read_proxy_query(
            "/v1/contracts/rollups/swaps/candles",
            {
                "authority": ["i105fixture@universal"],
                "contract_address": ["irohac1" + ("a" * 300)],
                "bucket_secs": ["999999"],
                "limit": ["10"],
                "private_key": ["should-not-forward"],
            },
        )

        self.assertEqual(query["authority"], "i105fixture@universal")
        self.assertEqual(len(query["contract_address"]), trader_ui.DEFAULT_SSE_QUERY_TEXT_CAP)
        self.assertEqual(query["bucket_secs"], "86400")
        self.assertEqual(query["limit"], "10")
        self.assertNotIn("private_key", query)

    def test_read_proxy_sanitizes_account_rollup_query(self) -> None:
        query = trader_ui.bounded_read_proxy_query(
            "/v1/contracts/rollups/trader/account",
            {
                "authority": ["i105fixture@universal"],
                "contract_address": ["irohac1routerfixture"],
                "cursor": ["cursor-1"],
                "module": ["swaps"],
                "bucket_secs": ["999999"],
                "limit": ["999999"],
                "offset": ["999999"],
                "from": ["999999"],
                "private_key": ["should-not-forward"],
                "unknown": ["drop-me"],
            },
        )

        self.assertEqual(query, {"authority": "i105fixture@universal"})

    def test_read_proxy_uses_route_default_for_missing_or_invalid_limit(self) -> None:
        missing_limit_query = trader_ui.bounded_read_proxy_query(
            "/v1/contracts/rollups/swaps/fills",
            {
                "authority": ["i105fixture@universal"],
            },
        )
        invalid_limit_query = trader_ui.bounded_read_proxy_query(
            "/v1/contracts/rollups/trader/activity",
            {
                "authority": ["i105fixture@universal"],
                "limit": ["not-a-number"],
            },
        )

        self.assertEqual(missing_limit_query["limit"], "120")
        self.assertEqual(invalid_limit_query["limit"], "64")

    def test_read_proxy_leaves_uncapped_queries_unchanged(self) -> None:
        query = trader_ui.bounded_read_proxy_query(
            "/v1/pipeline/transactions/status",
            {
                "hash": ["abc123"],
                "limit": ["999999"],
            },
        )

        self.assertEqual(query["hash"], "abc123")
        self.assertEqual(query["limit"], "999999")

    def test_sse_proxy_drops_unknown_query_and_caps_values(self) -> None:
        query = trader_ui.bounded_sse_proxy_query(
            {
                "authority": ["i105fixture@universal"],
                "contract_address": ["irohac1" + ("a" * 300)],
                "cursor": ["cursor-" + ("b" * 300)],
                "module": ["swaps"],
                "limit": ["999999"],
                "from": ["-5"],
                "offset": ["999999"],
                "private_key": ["should-not-forward"],
                "unknown": ["drop-me"],
            },
        )

        self.assertEqual(query["authority"], "i105fixture@universal")
        self.assertEqual(len(query["contract_address"]), trader_ui.DEFAULT_SSE_QUERY_TEXT_CAP)
        self.assertEqual(len(query["cursor"]), trader_ui.DEFAULT_SSE_QUERY_TEXT_CAP)
        self.assertEqual(query["module"], "swaps")
        self.assertEqual(query["limit"], "500")
        self.assertEqual(query["from"], "0")
        self.assertEqual(query["offset"], "10000")
        self.assertNotIn("private_key", query)
        self.assertNotIn("unknown", query)

    def test_get_proxies_reject_unbounded_raw_queries_before_forwarding(self) -> None:
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})
        too_many_fields = "&".join(
            ["environment=testnet"]
            + [f"k{index}=v" for index in range(contract_console.MAX_BROWSER_QUERY_FIELDS)]
        )
        long_query = "environment=testnet&payload=" + (
            "x" * contract_console.MAX_BROWSER_QUERY_STRING_CHARS
        )

        with mock.patch.object(contract_console, "proxy_torii_request") as proxy:
            with RunningTraderServer(state) as server:
                too_many_status, too_many_payload = request_json(
                    f"{server.base_url}/api/contracts/rollups/swaps/fills?{too_many_fields}"
                )
                long_status, long_payload = request_json(
                    f"{server.base_url}/api/pipeline/transactions/status?{long_query}"
                )

        self.assertEqual(too_many_status, 400)
        self.assertFalse(too_many_payload["ok"])
        self.assertIn("too many fields", too_many_payload["error"])
        self.assertEqual(long_status, 400)
        self.assertFalse(long_payload["ok"])
        self.assertIn("query string exceeds", long_payload["error"])
        proxy.assert_not_called()

    def test_sse_proxy_rejects_oversized_stream_line(self) -> None:
        self.assertEqual(
            trader_ui.read_bounded_sse_line(io.BytesIO(b"event: ready\n")),
            b"event: ready\n",
        )

        oversized = io.BytesIO(b"x" * (trader_ui.MAX_SSE_LINE_BYTES + 1))
        with self.assertRaisesRegex(OSError, "SSE upstream line exceeds"):
            trader_ui.read_bounded_sse_line(oversized)

    def test_pipeline_status_proxy_requires_and_bounds_hash(self) -> None:
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})
        tx_hash = "66" * 32

        def fake_proxy(torii_url, path, *, method, payload, query, basic_auth, timeout, accept="application/json", canonical_signer=None, environment=None):
            self.assertEqual(path, "/v1/pipeline/transactions/status")
            self.assertEqual(method, "GET")
            self.assertEqual(query, {"hash": tx_hash, "scope": "global"})
            return 200, json.dumps({
                "hash": tx_hash,
                "status": {"kind": "Queued"},
                "scope": "global",
                "resolved_from": "queue",
            }), "application/json"

        with mock.patch.object(contract_console, "proxy_torii_request", side_effect=fake_proxy) as proxy:
            with RunningTraderServer(state) as server:
                ok_status, ok_payload = request_json(
                    f"{server.base_url}/api/pipeline/transactions/status"
                    f"?environment=testnet&hash={tx_hash}&private_key=drop-me"
                )
                missing_status, missing_payload = request_json(
                    f"{server.base_url}/api/pipeline/transactions/status?environment=testnet"
                )
                long_status, long_payload = request_json(
                    f"{server.base_url}/api/pipeline/transactions/status?environment=testnet&hash={'a' * 129}"
                )
                unsafe_status, unsafe_payload = request_json(
                    f"{server.base_url}/api/pipeline/transactions/status?environment=testnet&hash=bad%20hash"
                )

        self.assertEqual(ok_status, 200)
        self.assertTrue(ok_payload["ok"])
        self.assertEqual(ok_payload["query"], {"hash": tx_hash, "scope": "global"})
        self.assertEqual(ok_payload["status_kind"], "Queued")
        self.assertEqual(ok_payload["status_scope"], "global")
        self.assertEqual(ok_payload["status_resolved_from"], "queue")
        self.assertNotIn("status_summary", ok_payload)
        self.assertNotIn("status_diagnostics", ok_payload)
        self.assertNotIn("rejection_reason", ok_payload)
        self.assertEqual(missing_status, 400)
        self.assertFalse(missing_payload["ok"])
        self.assertIn("hash is required", missing_payload["error"])
        self.assertEqual(long_status, 400)
        self.assertFalse(long_payload["ok"])
        self.assertIn("nonzero lowercase 32-byte", long_payload["error"])
        self.assertEqual(unsafe_status, 400)
        self.assertFalse(unsafe_payload["ok"])
        self.assertIn("nonzero lowercase 32-byte", unsafe_payload["error"])
        self.assertEqual(proxy.call_count, 1)

    def test_pipeline_status_proxy_normalizes_missing_upstream_hash(self) -> None:
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})
        tx_hash = "77" * 32

        with mock.patch.object(
            contract_console,
            "proxy_torii_request",
            return_value=(404, json.dumps({"code": "status_missing"}), "application/json"),
        ):
            with RunningTraderServer(state) as server:
                status, payload = request_json(
                    f"{server.base_url}/api/pipeline/transactions/status?environment=testnet&hash={tx_hash}"
                )

        self.assertEqual(status, 200)
        self.assertFalse(payload["ok"])
        self.assertEqual(payload["status_kind"], "NotFound")
        self.assertEqual(payload["status_scope"], "global")

    def test_trader_post_rejects_explicit_sensitive_key_in_browser_json(self) -> None:
        signer = make_signer()
        state = trader_ui.TraderUiState(self.fixture.root, {"testnet": signer})

        with mock.patch.object(contract_console, "proxy_torii_request") as proxy:
            with RunningTraderServer(state) as server:
                status, payload = request_json(
                    f"{server.base_url}/api/call",
                    {
                        "environment": "testnet",
                        "authority": "i105fixture",
                        "contract_address": "irohac1routerfixture",
                        "entrypoint": "route_swap",
                        "gas_limit": 100000,
                        "private_key": "should-not-be-here",
                        "payload": {"amount_in": 10},
                    },
                )
                secret_status, secret_payload = request_json(
                    f"{server.base_url}/api/call",
                    {
                        "environment": "testnet",
                        "authority": "i105fixture",
                        "contract_address": "irohac1routerfixture",
                        "entrypoint": "route_swap",
                        "gas_limit": 100000,
                        "secret": "should-not-be-here",
                        "payload": {"amount_in": 10},
                    },
                )
                nested_status, nested_payload = request_json(
                    f"{server.base_url}/api/call",
                    {
                        "environment": "testnet",
                        "authority": "i105fixture",
                        "contract_address": "irohac1routerfixture",
                        "entrypoint": "route_swap",
                        "gas_limit": 100000,
                        "payload": {"amount_in": 10, "secret": "should-not-be-here"},
                    },
                )
                token_status, token_payload = request_json(
                    f"{server.base_url}/api/call",
                    {
                        "environment": "testnet",
                        "authority": "i105fixture",
                        "contract_address": "irohac1routerfixture",
                        "entrypoint": "route_swap",
                        "gas_limit": 100000,
                        "payload": {
                            "amount_in": 10,
                            "apiKey": "should-not-be-here",
                            "access_token": "should-not-be-here",
                            "clientSecret": "should-not-be-here",
                            "authorization": "Bearer should-not-be-here",
                            "password": "should-not-be-here",
                        },
                    },
                )

        self.assertEqual(status, 400)
        self.assertFalse(payload["ok"])
        self.assertIn("browser JSON must not include private keys", payload["error"])
        self.assertIn("tokens", payload["error"])
        self.assertIn("authorization", payload["error"])
        self.assertEqual(secret_status, 400)
        self.assertFalse(secret_payload["ok"])
        self.assertIn("browser JSON must not include private keys", secret_payload["error"])
        self.assertIn("tokens", secret_payload["error"])
        self.assertIn("authorization", secret_payload["error"])
        self.assertEqual(nested_status, 400)
        self.assertFalse(nested_payload["ok"])
        self.assertIn("browser JSON must not include private keys", nested_payload["error"])
        self.assertIn("tokens", nested_payload["error"])
        self.assertIn("authorization", nested_payload["error"])
        self.assertEqual(token_status, 400)
        self.assertFalse(token_payload["ok"])
        self.assertIn("browser JSON must not include private keys", token_payload["error"])
        self.assertIn("passwords", token_payload["error"])
        proxy.assert_not_called()

    def test_readonly_trader_allows_incomplete_public_deploy_evidence(self) -> None:
        with mock.patch.dict(os.environ, {}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertEqual(issues, [])

    def test_mutation_enabled_trader_rejects_missing_public_deploy_evidence(self) -> None:
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("missing deployments/testnet/deploy.latest.json" in issue for issue in issues))

    def test_mutation_enabled_trader_accepts_matching_public_deploy_evidence(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertEqual(issues, [])

    def test_mutation_enabled_trader_rejects_invalid_oracle_client_config(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        preflight_path = self.fixture.root / "deployments" / "testnet" / "preflight.latest.json"
        preflight = json.loads(preflight_path.read_text(encoding="utf-8"))
        preflight["environment"]["oracle_client_config_valid"] = False
        write_json(preflight_path, preflight)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("preflight.latest.json is not ready for the current chain" in issue for issue in issues))

    def test_mutation_enabled_trader_rejects_preflight_health_issues(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        preflight_path = self.fixture.root / "deployments" / "testnet" / "preflight.latest.json"
        preflight = json.loads(preflight_path.read_text(encoding="utf-8"))
        preflight["endpoint"]["health_issues"] = [
            "status endpoint did not return JSON private_key=802620TRADERSECRET "
            "Authorization: Bearer trader-token-secret "
            "https://user:trader-url-secret@node.example.invalid/v1?access_token=trader-query-secret "
            "/Users/operator/dev/soraswap/tmp/trader-health.log"
        ]
        write_json(preflight_path, preflight)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("preflight.latest.json is not ready for the current chain" in issue for issue in issues))
        serialized_issues = json.dumps(issues)
        self.assertIn("private_key=[redacted]", serialized_issues)
        self.assertIn("Authorization: Bearer [redacted]", serialized_issues)
        self.assertIn("https://[redacted]@node.example.invalid/v1?access_token=[redacted]", serialized_issues)
        self.assertIn("[local-path]/trader-health.log", serialized_issues)
        self.assertNotIn("802620TRADERSECRET", serialized_issues)
        self.assertNotIn("trader-token-secret", serialized_issues)
        self.assertNotIn("trader-url-secret", serialized_issues)
        self.assertNotIn("trader-query-secret", serialized_issues)
        self.assertNotIn("/Users/operator/dev/soraswap", serialized_issues)

    def test_mutation_enabled_trader_rejects_preflight_missing_health_snapshots(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        preflight_path = self.fixture.root / "deployments" / "testnet" / "preflight.latest.json"
        preflight = json.loads(preflight_path.read_text(encoding="utf-8"))
        preflight["status"] = "ready"
        preflight["blockers"] = []
        preflight["warnings"] = []
        preflight["endpoint"]["health_issues"] = []
        del preflight["endpoint"]["health"]
        write_json(preflight_path, preflight)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("preflight.latest.json is not ready for the current chain" in issue for issue in issues))
        self.assertTrue(
            any("preflight.latest.json status endpoint health snapshot is not JSON-ready" in issue for issue in issues)
        )
        self.assertTrue(
            any("preflight.latest.json sumeragi endpoint health snapshot is not JSON-ready" in issue for issue in issues)
        )

    def test_mutation_enabled_trader_rejects_sensitive_per_contract_evidence(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        environment = self.fixture.root / "deployments" / "testnet"

        deploy_record_path = environment / "dlmm.dlmm_router.deploy.json"
        deploy_record = json.loads(deploy_record_path.read_text(encoding="utf-8"))
        deploy_record["diagnostics"] = "contract deploy retained --client-secret router-secret"
        write_json(deploy_record_path, deploy_record)

        manifest_path = environment / "dlmm.dlmm_router.manifest.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["diagnostics"] = "manifest written at file:///private/tmp/soraswap/router.manifest.json"
        write_json(manifest_path, manifest)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        serialized_issues = json.dumps(issues)
        self.assertTrue(
            any(
                "deployments/testnet/dlmm.dlmm_router.deploy.json contains unredacted sensitive diagnostics" in issue
                for issue in issues
            )
        )
        self.assertTrue(
            any(
                "deployments/testnet/dlmm.dlmm_router.manifest.json contains raw local path diagnostics" in issue
                for issue in issues
            )
        )
        self.assertNotIn("router-secret", serialized_issues)
        self.assertNotIn("/private/tmp/soraswap", serialized_issues)

    def test_mutation_enabled_trader_rejects_missing_required_contract_snapshot(self) -> None:
        (self.fixture.root / "contracts" / "n3x").mkdir(parents=True, exist_ok=True)
        (self.fixture.root / "contracts" / "n3x" / "n3x_hub.ko").write_text(
            "// fixture n3x contract\n",
            encoding="utf-8",
        )
        self.fixture.write_completed_deploy_evidence()
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any("contracts.latest.json is missing required contract snapshots: n3x.n3x_hub" in issue for issue in issues)
        )

    def test_mutation_enabled_trader_rejects_duplicate_contract_snapshot(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        contracts_path = self.fixture.root / "deployments" / "testnet" / "contracts.latest.json"
        contracts = json.loads(contracts_path.read_text(encoding="utf-8"))
        contracts["contracts"].append(dict(contracts["contracts"][0]))
        write_json(contracts_path, contracts)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any(
                "contracts.latest.json contains duplicate contract snapshots: dlmm.dlmm_router" in issue
                for issue in issues
            )
        )

    def test_mutation_enabled_trader_rejects_missing_per_contract_deploy_evidence(self) -> None:
        self.fixture.write_completed_deploy_evidence(include_contract_record=False)
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("missing deployments/testnet/dlmm.dlmm_router.deploy.json" in issue for issue in issues))

    def test_mutation_enabled_trader_rejects_untimestamped_per_contract_deploy_evidence(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        deploy_record_path = self.fixture.root / "deployments" / "testnet" / "dlmm.dlmm_router.deploy.json"
        deploy_record = json.loads(deploy_record_path.read_text(encoding="utf-8"))
        deploy_record.pop("generated_at", None)
        write_json(deploy_record_path, deploy_record)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("dlmm.dlmm_router.deploy.json is missing generated_at" in issue for issue in issues))

    def test_mutation_enabled_trader_rejects_chain_snapshot_missing_torii_url(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        chain_path = self.fixture.root / "deployments" / "testnet" / "chain.latest.json"
        chain = json.loads(chain_path.read_text(encoding="utf-8"))
        chain.pop("torii_url", None)
        write_json(chain_path, chain)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(any("chain.latest.json must include torii_url" in issue for issue in issues))

    def test_mutation_enabled_trader_rejects_wrong_environment_contract_snapshot(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        contracts_path = self.fixture.root / "deployments" / "testnet" / "contracts.latest.json"
        contracts = json.loads(contracts_path.read_text(encoding="utf-8"))
        contracts["contracts"][0]["environment"] = "production"
        write_json(contracts_path, contracts)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any(
                "contracts.latest.json contains contract snapshots for the wrong environment: dlmm.dlmm_router"
                in issue
                for issue in issues
            )
        )

    def test_mutation_enabled_trader_rejects_stale_contract_snapshot_key(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        contracts_path = self.fixture.root / "deployments" / "testnet" / "contracts.latest.json"
        contracts = json.loads(contracts_path.read_text(encoding="utf-8"))
        contracts["contracts"].append(
            {
                "contract_key": "options.series_manager",
                "environment": "testnet",
                "contract_address": "irohac1stale",
                "deploy_nonce": 99,
            }
        )
        write_json(contracts_path, contracts)
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any(
                "contracts.latest.json contains stale or unknown contract snapshots: options.series_manager" in issue
                for issue in issues
            )
        )

    def test_mutation_enabled_trader_rejects_stale_extra_deploy_record(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        write_json(
            self.fixture.root / "deployments" / "testnet" / "options.series_manager.deploy.json",
            {
                "generated_at": "20260406T000300Z",
                "contract_key": "options.series_manager",
                "environment": "testnet",
                "contract_address": "irohac1stale",
                "deploy_nonce": 99,
                "chain_fingerprint": self.fixture.chain,
            },
        )
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any("options.series_manager.deploy.json is stale or unknown for current contracts/" in issue for issue in issues)
        )

    def test_mutation_enabled_trader_rejects_stale_extra_manifest(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        write_json(
            self.fixture.root / "deployments" / "testnet" / "options.series_manager.manifest.json",
            {
                "code_hash": canonical_hash_literal("9" * 64),
                "abi_hash": canonical_hash_literal("0" * 64),
                "entrypoints": [],
            },
        )
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any("options.series_manager.manifest.json is stale or unknown for current contracts/" in issue for issue in issues)
        )

    def test_mutation_enabled_trader_rejects_missing_deploy_nonce(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        deploy_record_path = self.fixture.root / "deployments" / "testnet" / "dlmm.dlmm_router.deploy.json"
        deploy_record = json.loads(deploy_record_path.read_text(encoding="utf-8"))
        deploy_record.pop("deploy_nonce")
        deploy_record["response"]["preflight"].pop("deploy_nonce")
        write_json(deploy_record_path, deploy_record)
        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any(
                "dlmm.dlmm_router.deploy.json deploy nonce is missing from contracts.latest.json or the deployment record"
                in issue
                for issue in issues
            )
        )

    def test_mutation_enabled_trader_rejects_deploy_hash_mismatch(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        deploy_record_path = self.fixture.root / "deployments" / "testnet" / "dlmm.dlmm_router.deploy.json"
        deploy_record = json.loads(deploy_record_path.read_text(encoding="utf-8"))
        deploy_record["code_hash_hex"] = "f" * 64
        write_json(deploy_record_path, deploy_record)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any("dlmm.dlmm_router.deploy.json code or ABI hash does not match contracts.latest.json" in issue for issue in issues)
        )

    def test_mutation_enabled_trader_rejects_manifest_missing_generated_at(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        manifest_path = self.fixture.root / "deployments" / "testnet" / "dlmm.dlmm_router.manifest.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest.pop("generated_at")
        write_json(manifest_path, manifest)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any("dlmm.dlmm_router.manifest.json is missing generated_at" in issue for issue in issues)
        )

    def test_mutation_enabled_trader_rejects_manifest_contract_key_mismatch(self) -> None:
        self.fixture.write_completed_deploy_evidence()
        manifest_path = self.fixture.root / "deployments" / "testnet" / "dlmm.dlmm_router.manifest.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["contract_key"] = "dlmm.other"
        write_json(manifest_path, manifest)

        with mock.patch.dict(os.environ, {"SORASWAP_ALLOW_TESTNET_MUTATIONS": "1"}, clear=True):
            issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
                self.state.contract_console_state
            )

        self.assertTrue(
            any("dlmm.dlmm_router.manifest.json manifest contract_key does not match filename" in issue for issue in issues)
        )


if __name__ == "__main__":
    unittest.main()
