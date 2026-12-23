#!/usr/bin/env python3
from __future__ import annotations

import base64
import hashlib
import importlib.util
import json
from native_deployment_fixture import response as native_deploy_response
import os
import signal
import socketserver
import sys
import tempfile
import threading
import urllib.parse
from datetime import datetime, timezone
from decimal import Decimal, localcontext
from fractions import Fraction
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
MODULE_PATH = REPO_ROOT / "scripts" / "serve_trader_ui.py"
MODULE_NAME = "soraswap_trader_fixture_server"

if str(MODULE_PATH.parent) not in sys.path:
    sys.path.insert(0, str(MODULE_PATH.parent))

spec = importlib.util.spec_from_file_location(MODULE_NAME, MODULE_PATH)
trader_ui = importlib.util.module_from_spec(spec)
assert spec.loader is not None
sys.modules[MODULE_NAME] = trader_ui
spec.loader.exec_module(trader_ui)


FIXTURE_ROUTER_ADDRESS = "irohac1fixturerouter00000000000000000000000000000000000"
FIXTURE_BATCH_AUCTION_ADDRESS = "irohac1fixtureauction000000000000000000000000000000"
FIXTURE_N3X_ADDRESS = "irohac1fixturen3x000000000000000000000000000000000000"
FIXTURE_PERPS_ADDRESS = "irohac1fixtureperps000000000000000000000000000000000"
FIXTURE_FARMS_ADDRESS = "irohac1fixturefarms000000000000000000000000000000000"
FIXTURE_LAUNCHPAD_ADDRESS = "irohac1fixturelaunchpad00000000000000000000000000000"
FIXTURE_OPTIONS_FACTORY_ADDRESS = "irohac1fixtureoptfactory000000000000000000000000000"
FIXTURE_COVER_ADDRESS = "irohac1fixturecover000000000000000000000000000000000"
FIXTURE_INTENTS_ADDRESS = "irohac1fixtureintents000000000000000000000000000000"
FIXTURE_VAULTS_ADDRESS = "irohac1fixturevaults0000000000000000000000000000000"
FIXTURE_ESCROW_ADDRESS = "irohac1fixtureescrow0000000000000000000000000000000"
FIXTURE_OPERATORS_ADDRESS = "irohac1fixtureoperators0000000000000000000000000000"
FIXTURE_MARGIN_ADDRESS = "irohac1fixturemargin00000000000000000000000000000"
FIXTURE_RWA_ADDRESS = "irohac1fixturerwa0000000000000000000000000000000"
FIXTURE_DLMM_HOOKS_ADDRESS = "irohac1fixturehooks000000000000000000000000000000"

FIXTURE_AUTHORITY = "i105fixturetrader@universal"
# The fixture chain starts well above height 1, and each contract event is one block, so a
# client that reads no height cannot pass for one that does.
FIXTURE_GENESIS_HEIGHT = 4200
# `DEFAULT_TWAMM_MAX_WAIT_SLOTS` of `contracts/dlmm_hooks/hook_manager.ko`.
TWAMM_MAX_WAIT_SLOTS = 7200
OTHER_AUTHORITY = "i105othertrader@universal"
FIXTURE_NETWORK_ID = "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"
FIXTURE_PRIVATE_KEY = "8026209d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
FIXTURE_PUBLIC_KEY = "ed0120d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

BASE_ASSET_ID = "xor#universal"
QUOTE_ASSET_ID = "usdt#soraswap.universal"
USDC_ASSET_ID = "usdc#soraswap.universal"
KUSD_ASSET_ID = "kusd#soraswap.universal"
N3X_ASSET_ID = "n3x#soraswap.universal"
ASSET_SCALES = {
    BASE_ASSET_ID: 9,
    QUOTE_ASSET_ID: 6,
}

CONTRACTS = [
    {
        "contract_key": "dlmm.dlmm_router",
        "contract_source": "contracts/dlmm/dlmm_router.ko",
        "contract_address": FIXTURE_ROUTER_ADDRESS,
        "deploy_nonce": 4,
    },
    {
        "contract_key": "batch_amm.epoch_auction",
        "contract_source": "contracts/batch_amm/epoch_auction.ko",
        "contract_address": FIXTURE_BATCH_AUCTION_ADDRESS,
        "deploy_nonce": 18,
    },
    {
        "contract_key": "n3x.n3x_hub",
        "contract_source": "contracts/n3x/n3x_hub.ko",
        "contract_address": FIXTURE_N3X_ADDRESS,
        "deploy_nonce": 5,
    },
    {
        "contract_key": "perps.perps_engine",
        "contract_source": "contracts/perps/perps_engine.ko",
        "contract_address": FIXTURE_PERPS_ADDRESS,
        "deploy_nonce": 6,
    },
    {
        "contract_key": "farms.farm",
        "contract_source": "contracts/farms/farm.ko",
        "contract_address": FIXTURE_FARMS_ADDRESS,
        "deploy_nonce": 7,
    },
    {
        "contract_key": "launchpad.sale_factory",
        "contract_source": "contracts/launchpad/sale_factory.ko",
        "contract_address": FIXTURE_LAUNCHPAD_ADDRESS,
        "deploy_nonce": 8,
    },
    {
        "contract_key": "options.factory",
        "contract_source": "contracts/options/factory.ko",
        "contract_address": FIXTURE_OPTIONS_FACTORY_ADDRESS,
        "deploy_nonce": 10,
    },
    {
        "contract_key": "cover.policy_manager",
        "contract_source": "contracts/cover/policy_manager.ko",
        "contract_address": FIXTURE_COVER_ADDRESS,
        "deploy_nonce": 11,
    },
    {
        "contract_key": "intents.settlement_router",
        "contract_source": "contracts/intents/settlement_router.ko",
        "contract_address": FIXTURE_INTENTS_ADDRESS,
        "deploy_nonce": 12,
    },
    {
        "contract_key": "vaults.manager",
        "contract_source": "contracts/vaults/manager.ko",
        "contract_address": FIXTURE_VAULTS_ADDRESS,
        "deploy_nonce": 13,
    },
    {
        "contract_key": "escrow.conditional_escrow",
        "contract_source": "contracts/escrow/conditional_escrow.ko",
        "contract_address": FIXTURE_ESCROW_ADDRESS,
        "deploy_nonce": 19,
    },
    {
        "contract_key": "operators.registry",
        "contract_source": "contracts/operators/registry.ko",
        "contract_address": FIXTURE_OPERATORS_ADDRESS,
        "deploy_nonce": 14,
    },
    {
        "contract_key": "margin.portfolio_margin",
        "contract_source": "contracts/margin/portfolio_margin.ko",
        "contract_address": FIXTURE_MARGIN_ADDRESS,
        "deploy_nonce": 15,
    },
    {
        "contract_key": "rwa.market",
        "contract_source": "contracts/rwa/market.ko",
        "contract_address": FIXTURE_RWA_ADDRESS,
        "deploy_nonce": 16,
    },
    {
        "contract_key": "dlmm_hooks.hook_manager",
        "contract_source": "contracts/dlmm_hooks/hook_manager.ko",
        "contract_address": FIXTURE_DLMM_HOOKS_ADDRESS,
        "deploy_nonce": 17,
    },
]

FIXTURE_GENERATED_AT = "20260415T000000Z"
ALIAS_TO_ADDRESS = {contract["contract_key"]: contract["contract_address"] for contract in CONTRACTS}
ADDRESS_TO_ALIAS = {contract["contract_address"]: contract["contract_key"] for contract in CONTRACTS}
MODULE_TO_CONTRACT_KEY = {
    "swaps": "dlmm.dlmm_router",
    "batchAuction": "batch_amm.epoch_auction",
    "n3x": "n3x.n3x_hub",
    "perps": "perps.perps_engine",
    "farms": "farms.farm",
    "launchpad": "launchpad.sale_factory",
    "options": "options.factory",
    "cover": "cover.policy_manager",
    "intents": "intents.settlement_router",
    "vaults": "vaults.manager",
    "escrow": "escrow.conditional_escrow",
    "operators": "operators.registry",
    "margin": "margin.portfolio_margin",
    "rwa": "rwa.market",
    "dlmmHooks": "dlmm_hooks.hook_manager",
}
MODULE_LABELS = {
    "swaps": "Swaps",
    "batchAuction": "Batch Auction",
    "n3x": "n3x",
    "perps": "Perps",
    "farms": "Farms",
    "launchpad": "Launchpad",
    "options": "Options",
    "cover": "Cover",
    "intents": "Intents",
    "vaults": "Vaults",
    "escrow": "Escrow",
    "operators": "Operators",
    "margin": "Margin",
    "rwa": "RWA",
    "dlmmHooks": "DLMM Hooks",
}
MODULE_ORDER = [
    "swaps",
    "batchAuction",
    "n3x",
    "perps",
    "farms",
    "launchpad",
    "options",
    "cover",
    "intents",
    "vaults",
    "escrow",
    "operators",
    "margin",
    "rwa",
    "dlmmHooks",
]


def load_current_manifest_entrypoints() -> dict[str, dict[str, dict[str, Any]]]:
    loaded: dict[str, dict[str, dict[str, Any]]] = {}
    for contract in CONTRACTS:
        source = Path(contract["contract_source"])
        manifest_path = (
            REPO_ROOT
            / "artifacts"
            / "compiled"
            / source.relative_to("contracts").with_suffix(".manifest.json")
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        loaded[contract["contract_key"]] = {
            entrypoint["name"]: entrypoint
            for entrypoint in manifest.get("entrypoints") or []
        }
    return loaded


CURRENT_MANIFEST_ENTRYPOINTS = load_current_manifest_entrypoints()


def fixture_hash(seed: int, offset: int) -> str:
    return f"{seed + offset:064x}"


def fixture_code_hash(contract: dict[str, Any]) -> str:
    return fixture_hash(int(contract["deploy_nonce"]), 0x1000)


def fixture_abi_hash(contract: dict[str, Any]) -> str:
    return fixture_hash(int(contract["deploy_nonce"]), 0x2000)


def canonical_hash_literal(raw_hash: str) -> str:
    body = raw_hash.upper()
    crc = trader_ui.contract_console.iroha_literal_crc16("hash", body)
    return f"hash:{body}#{crc:04X}"


def fixture_contract_alias(contract: dict[str, Any]) -> str:
    contract_namespace, contract_name = str(contract["contract_key"]).rsplit(".", 1)
    return f"{contract_name}::{contract_namespace}.universal"


def current_deploy_response(contract: dict[str, Any], torii_url: str) -> dict[str, Any]:
    return native_deploy_response(chain="fixture-chain", alias=fixture_contract_alias(contract),
                                 address=contract["contract_address"], nonce=int(contract["deploy_nonce"]),
                                 code_hash=fixture_code_hash(contract), abi_hash=fixture_abi_hash(contract))


def fixture_entrypoints(contract_key: str) -> list[dict[str, Any]]:
    current_entrypoints = CURRENT_MANIFEST_ENTRYPOINTS[contract_key]
    return [
        {
            "name": name,
            "kind": current_entrypoints[name]["kind"],
            "params": current_entrypoints[name].get("params") or [],
            "return_type": current_entrypoints[name].get("return_type"),
            "permission": current_entrypoints[name].get("permission"),
        }
        for name in sorted(current_entrypoints)
    ]


def current_contract_call_response(
    request: dict[str, Any],
    *,
    submitted: bool,
    tx_hash_hex: str | None = None,
) -> dict[str, Any]:
    contract_address = str(request.get("contract_address") or "")
    contract_key = ADDRESS_TO_ALIAS[contract_address]
    contract = next(item for item in CONTRACTS if item["contract_key"] == contract_key)
    entrypoint = str(request.get("entrypoint") or "")
    fee_payment = request["fee_payment"]
    canonical_call = json.dumps(
        {
            "authority": request.get("authority"),
            "contract_address": contract_address,
            "entrypoint": entrypoint,
            "fee_payment": fee_payment,
            "creation_time_ms": request["creation_time_ms"],
            "transaction_ttl_ms": request["transaction_ttl_ms"],
            "payload": request.get("payload"),
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    payload_digest_hex = hashlib.blake2b(canonical_call, digest_size=32).hexdigest()
    entrypoint_hash_hex = tx_hash_hex
    transaction_payload = b"fixture-current-contract-call:" + canonical_call
    receipt: dict[str, Any] = {
        "operation_kind": "contract_call",
        "contract_alias": None,
        "gas_used": None,
        "tx_hash_hex": None,
        "entrypoint_hash_hex": None,
        "status": "submitted" if submitted else "pending_signature",
        "transport": "torii",
        "dataspace": "0",
        "contract_address": contract_address,
        "code_hash_hex": fixture_code_hash(contract),
        "abi_hash_hex": fixture_abi_hash(contract),
        "entrypoint": entrypoint,
        "gas_limit": fee_payment["value"]["gas_limit"],
        "fee_payment": fee_payment,
        "payload_digest_hex": payload_digest_hex,
    }
    if submitted:
        receipt["tx_hash_hex"] = tx_hash_hex
        receipt["entrypoint_hash_hex"] = entrypoint_hash_hex
    return {
        "ok": True,
        "submitted": submitted,
        "dataspace": "0",
        "contract_address": contract_address,
        "code_hash_hex": fixture_code_hash(contract),
        "abi_hash_hex": fixture_abi_hash(contract),
        "transaction_ttl_ms": request["transaction_ttl_ms"],
        "pipeline_status": None,
        "creation_time_ms": request["creation_time_ms"],
        "tx_hash_hex": tx_hash_hex if submitted else None,
        "entrypoint_hash_hex": entrypoint_hash_hex if submitted else None,
        "transaction_payload_b64": None
        if submitted
        else base64.b64encode(transaction_payload).decode("ascii"),
        "signing_message_b64": None
        if submitted
        else base64.b64encode(
            trader_ui.contract_console.iroha_transaction_signing_message(transaction_payload)
        ).decode("ascii"),
        "entrypoint": entrypoint,
        "operation_receipt": receipt,
    }


ALIAS_TO_MODULE = {
    "dlmm.dlmm_router": "swaps",
    "batch_amm.epoch_auction": "batchAuction",
    "n3x.n3x_hub": "n3x",
    "perps.perps_engine": "perps",
    "farms.farm": "farms",
    "launchpad.sale_factory": "launchpad",
    "options.factory": "options",
    "cover.policy_manager": "cover",
    "intents.settlement_router": "intents",
    "vaults.manager": "vaults",
    "escrow.conditional_escrow": "escrow",
    "operators.registry": "operators",
    "margin.portfolio_margin": "margin",
    "rwa.market": "rwa",
    "dlmm_hooks.hook_manager": "dlmmHooks",
}
ENTRYPOINT_TO_EVENT_KIND = {
    "route_swap": "swap_executed",
    "submit_order": "batch_auction_order_submitted",
    "cancel_order": "batch_auction_order_cancelled",
    "settle_order": "batch_auction_order_settled",
    "deposit_and_mint": "n3x_minted",
    "burn_and_redeem": "n3x_redeemed",
    "open_position": "perps_position_opened",
    "modify_position": "perps_position_modified",
    "add_margin": "perps_margin_added",
    "remove_margin": "perps_margin_removed",
    "close_position": "perps_position_closed",
    "claim_funding_owed": "perps_funding_claimed",
    "sync_funding": "perps_funding_synced",
    "run_liquidation_pass": "perps_liquidation_pass",
    "stake": "farm_staked",
    "unstake": "farm_unstaked",
    "claim": "farm_rewards_claimed",
    "contribute_recorded": "launchpad_contributed",
    "claim_allocation": "launchpad_claimed",
    "refund_allocation": "launchpad_refunded",
    "close_due_sale": "launchpad_sale_closed",
    "finalize_sale_activation": "launchpad_activation_finalized",
    "buy_shout": "options_position_bought",
    "buy_outperformance": "options_position_bought",
    "publish_shout_mark": "options_shout_mark_published",
    "exercise_shout_position": "options_position_exercised",
    "exercise_outperformance_position": "options_position_exercised",
    "settle_expired_position": "options_position_settled",
    "settle_outperformance_series": "options_series_settled",
    "settle_shout_series": "options_series_settled",
    "fund_series_collateral": "options_collateral_funded",
    "withdraw_series_collateral": "options_collateral_withdrawn",
    "close_series": "options_series_closed",
    "register_policy": "cover_policy_opened",
    "record_observation": "cover_observation_recorded",
    "route_claim": "cover_claim_routed",
    "expire_policy": "cover_policy_expired",
    "open_intent": "intent_opened",
    "cancel_intent": "intent_cancelled",
    "fill_intent": "intent_filled",
    "register_vault": "vault_registered",
    "deposit": "vault_deposited",
    "request_redeem": "vault_redeem_requested",
    "claim_redeem": "vault_redeem_claimed",
    "open_escrow": "escrow_opened",
    "accept_escrow": "escrow_accepted",
    "cancel_escrow": "escrow_cancelled",
    "refund_expired": "escrow_refunded",
    "register_operator": "operator_registered",
    "bond": "operator_bonded",
    "heartbeat": "operator_heartbeat",
    "claim_fees": "operator_fees_claimed",
    "register_market": "margin_market_registered",
    "deposit_collateral": "margin_collateral_deposited",
    "approve_exposure": "margin_exposure_approved",
    "withdraw_collateral": "margin_collateral_withdrawn",
    "lock_exposure": "margin_exposure_locked",
    "liquidate_account": "margin_account_liquidated",
    "issue_lot": "rwa_lot_issued",
    "report_nav": "rwa_nav_reported",
    "request_redemption": "rwa_redemption_requested",
    "settle_redemption": "rwa_redemption_settled",
    "configure_hook_policy": "dlmm_hook_configured",
    "place_limit_order": "dlmm_hook_limit_order_placed",
    "schedule_twamm": "dlmm_hook_twamm_scheduled",
    "cancel_twamm": "dlmm_hook_twamm_cancelled",
    "claim_twamm": "dlmm_hook_twamm_claimed",
    "remove_stale_twamm": "dlmm_hook_twamm_removed",
    "record_execution": "dlmm_hook_execution_recorded",
}
SUPPORTED_ENTRYPOINTS = set(ENTRYPOINT_TO_EVENT_KIND)
DEFAULT_BUCKET_MS = 900_000


class FastThreadingHTTPServer(ThreadingHTTPServer):
    def server_bind(self) -> None:
        socketserver.TCPServer.server_bind(self)
        host, port = self.server_address[:2]
        self.server_name = str(host)
        self.server_port = port

    def handle_error(self, request: object, client_address: object) -> None:
        exc_type, _, _ = sys.exc_info()
        if exc_type and issubclass(exc_type, (BrokenPipeError, ConnectionResetError)):
            return
        super().handle_error(request, client_address)


def json_response(handler: BaseHTTPRequestHandler, status: int, payload: dict[str, Any] | list[Any] | Any) -> None:
    body = json.dumps(payload).encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json; charset=utf-8")
    handler.send_header("Content-Length", str(len(body)))
    handler.end_headers()
    handler.wfile.write(body)


def write_json(path: Path, payload: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def build_fixture_repo(root: Path, torii_url: str) -> None:
    (root / "ui").mkdir(parents=True, exist_ok=True)
    os.symlink(REPO_ROOT / "ui" / "trader", root / "ui" / "trader", target_is_directory=True)

    for contract in CONTRACTS:
        source_path = root / contract["contract_source"]
        source_path.parent.mkdir(parents=True, exist_ok=True)
        source_path.write_text("// fixture Kotodama source\n", encoding="utf-8")

    (root / "config").mkdir(parents=True, exist_ok=True)
    (root / "config" / "fixture.client.toml").write_text(
        "\n".join(
            [
                'chain = "fixture-chain"',
                f'network_id = "{FIXTURE_NETWORK_ID}"',
                f'torii_url = "{torii_url}"',
                "",
                "[account]",
                f'public_key = "{FIXTURE_PUBLIC_KEY}"',
                f'private_key = "{FIXTURE_PRIVATE_KEY}"',
                "chain_discriminant = 369",
                "",
            ]
        ),
        encoding="utf-8",
    )

    environment_root = root / "deployments" / "fixture"
    chain_fingerprint = {
        "torii_url": torii_url,
        "chain": "fixture-chain",
        "block_1_hash": "fixture-block-1",
    }
    chain_latest = {
        "generated_at": FIXTURE_GENERATED_AT,
        "environment": "fixture",
        **chain_fingerprint,
    }
    write_json(
        environment_root / "chain.latest.json",
        chain_latest,
    )
    deployment_records = [
        {
            **contract,
            "generated_at": FIXTURE_GENERATED_AT,
            "environment": "fixture",
            "contract_alias": fixture_contract_alias(contract),
            "dataspace_alias": "universal",
            "dataspace_id": "0",
            "code_hash_hex": fixture_code_hash(contract),
            "abi_hash_hex": fixture_abi_hash(contract),
            "deploy_strategy": "soraswap_contract_deploy",
            "chain_fingerprint": chain_fingerprint,
            "response": current_deploy_response(contract, torii_url),
        }
        for contract in CONTRACTS
    ]
    for deployment_record in deployment_records:
        write_json(
            environment_root / f"{deployment_record['contract_key']}.deploy.json",
            deployment_record,
        )
    write_json(
        environment_root / "contracts.latest.json",
        {
            "generated_at": FIXTURE_GENERATED_AT,
            "status": "completed",
            "environment": "fixture",
            "chain_fingerprint": chain_fingerprint,
            "contracts": deployment_records,
        },
    )
    for contract in CONTRACTS:
        write_json(
            environment_root / f"{contract['contract_key']}.manifest.json",
            {
                "generated_at": FIXTURE_GENERATED_AT,
                "environment": "fixture",
                "contract_key": contract["contract_key"],
                "code_hash": canonical_hash_literal(fixture_code_hash(contract)),
                "abi_hash": canonical_hash_literal(fixture_abi_hash(contract)),
                "entrypoints": fixture_entrypoints(contract["contract_key"]),
            },
        )


def parse_int(query: dict[str, list[str]], key: str, default: int) -> int:
    raw = str((query.get(key) or [str(default)])[0] or str(default))
    try:
        return int(raw)
    except ValueError:
        return default


def parse_str(query: dict[str, list[str]], key: str) -> str:
    return str((query.get(key) or [""])[0] or "").strip()


def quantity_text(value: str | int | Decimal) -> str:
    text = format(Decimal(value), "f")
    return text.rstrip("0").rstrip(".") if "." in text else text


def format_amount(value: float, digits: int = 4) -> str:
    text = f"{value:,.{digits}f}"
    return text.rstrip("0").rstrip(".") if digits else text


def format_signed_amount(value: float, symbol: str) -> str:
    sign = "+" if value > 0 else "-" if value < 0 else ""
    return f"{sign}{format_amount(abs(value), 4)} {symbol}"


def format_timestamp_label(timestamp_ms: int | None) -> str:
    if not timestamp_ms:
        return "-"
    timestamp = datetime.fromtimestamp(timestamp_ms / 1000, tz=timezone.utc)
    return f"{timestamp:%b} {timestamp.day}, {timestamp:%H:%M} UTC"


def asset_ticker(asset_id: str) -> str:
    return str(asset_id or "?").split("#")[0].upper()


def humanize_event_kind(event_kind: str) -> str:
    return " ".join(segment.capitalize() for segment in event_kind.split("_") if segment)


class MockToriiState:
    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.sse_condition = threading.Condition()
        self.sse_sequence = 0
        self.sse_payload: dict[str, Any] = {"kind": "bootstrap"}
        self.next_record_id = 0
        self.next_timestamp_ms = 1_713_850_000_000
        self.next_hash_counter = 0
        self.swap_records: list[dict[str, Any]] = []
        self.contract_events: list[dict[str, Any]] = []
        self.activities: list[dict[str, Any]] = []
        self.status_by_hash: dict[str, dict[str, Any]] = {}

        self.seed()

    def seed(self) -> None:
        self.append_swap_fill(FIXTURE_AUTHORITY, 1, 100, 98, 95)
        self.append_swap_fill(FIXTURE_AUTHORITY, 1, 120, 111, 108)
        self.append_swap_fill(OTHER_AUTHORITY, 1, 90, 83, 80)
        self.append_swap_fill(FIXTURE_AUTHORITY, 0, 60, 68, 64)
        self.seed_extra_swap_fills()

        self.append_event("batch_amm.epoch_auction", "submit_order", FIXTURE_AUTHORITY, {
            "order_id": "bid-alpha",
            "side": 1,
            "amount": 250,
            "limit_tick": 1000000,
        })
        self.append_event("n3x.n3x_hub", "deposit_and_mint", FIXTURE_AUTHORITY, {
            "usdt_in": 3334,
            "usdc_in": 3333,
            "kusd_in": 3333,
            "amount": 10000,
        })
        self.append_event("perps.perps_engine", "open_position", FIXTURE_AUTHORITY, {
            "market_id": 1,
            "size": 480,
            "margin": 110,
            "requested_leverage_bps": 40000,
        })
        self.append_event("farms.farm", "stake", FIXTURE_AUTHORITY, {
            "position": "yield-alpha",
            "amount": 550,
        })
        self.append_event("launchpad.sale_factory", "contribute_recorded", FIXTURE_AUTHORITY, {
            "sale": "seed-alpha",
            "allocation": "alloc-alpha",
            "payment_amount": 420,
            "amount": 420,
        })
        self.append_event("options.factory", "buy_shout", FIXTURE_AUTHORITY, {
            "series_id": 12,
            "notional": 260,
        })
        self.append_event("cover.policy_manager", "register_policy", FIXTURE_AUTHORITY, {
            "lower_bound": 9000,
            "upper_bound": 11000,
            "payout_amount": 240,
            "term_slots": 7200,
            "breach_duration_slots": 10,
            "required_observations": 2,
            "covered_notional": 900,
            "premium_paid": 30,
        })
        self.append_event("escrow.conditional_escrow", "open_escrow", FIXTURE_AUTHORITY, {
            "escrow_id": "escrow-alpha",
            "taker": "i105fixturetaker@universal",
            "asset": N3X_ASSET_ID,
            "amount": 75,
            "expiry_slot": 1000000,
            "condition_code": 7,
        })
        self.append_event("dlmm_hooks.hook_manager", "schedule_twamm", FIXTURE_AUTHORITY, {
            "order_id": "twamm-alpha",
            "input_is_base": 1,
            "total_in": 1000,
            "slice_in": 100,
            "min_total_out": 950,
            "interval_slots": 2,
            "start_slot": FIXTURE_GENESIS_HEIGHT + 12,
        })

    def seed_extra_swap_fills(self) -> None:
        raw_count = os.environ.get("SORASWAP_TRADER_FIXTURE_EXTRA_FILLS", "0")
        try:
            count = int(raw_count)
        except ValueError:
            count = 0
        count = max(0, min(1000, count))
        for index in range(count):
            input_is_base = 0 if index % 4 == 3 else 1
            if input_is_base:
                amount_in = 80 + (index % 13)
                amount_out = amount_in + 7 + (index % 5)
                min_out = max(1, amount_out - 4)
            else:
                amount_in = 70 + (index % 11)
                amount_out = amount_in - 6
                min_out = max(1, amount_out - 3)
            self.append_swap_fill(FIXTURE_AUTHORITY, input_is_base, amount_in, amount_out, min_out)

    def next_hash_hex(self) -> str:
        self.next_hash_counter += 1
        return f"{self.next_hash_counter:064x}"

    def next_timestamp(self) -> int:
        timestamp = self.next_timestamp_ms
        self.next_timestamp_ms += 30_000
        return timestamp

    def notify_sse(self, payload: dict[str, Any]) -> None:
        with self.sse_condition:
            self.sse_sequence += 1
            self.sse_payload = payload
            self.sse_condition.notify_all()

    def next_sse_frame(self, last_sequence: int, timeout: float = 1.0) -> tuple[int, dict[str, Any] | None]:
        with self.sse_condition:
            if self.sse_sequence <= last_sequence:
                self.sse_condition.wait(timeout=timeout)
            if self.sse_sequence > last_sequence:
                return self.sse_sequence, dict(self.sse_payload)
            return last_sequence, None

    def append_swap_fill(
        self,
        authority: str,
        input_is_base: int,
        amount_in: str | int | Decimal,
        amount_out: str | int | Decimal,
        min_out: str | int | Decimal,
        tx_hash_hex: str | None = None,
    ) -> dict[str, Any]:
        amount_in = quantity_text(amount_in)
        amount_out = quantity_text(amount_out)
        min_out = quantity_text(min_out)
        self.next_record_id += 1
        timestamp_ms = self.next_timestamp()
        tx_hash_hex = tx_hash_hex or self.next_hash_hex()
        record = {
            "record_id": self.next_record_id,
            "block_height": self.current_height() + 1,
            "authority": authority,
            "input_is_base": input_is_base,
            "amount_in": amount_in,
            "amount_out": amount_out,
            "min_out": min_out,
            "timestamp_ms": timestamp_ms,
            "tx_hash_hex": tx_hash_hex,
        }
        self.swap_records.append(record)
        self.append_event(
            "dlmm.dlmm_router",
            "route_swap",
            authority,
            {
                "record_id": str(record["record_id"]),
                "amount_in": amount_in,
                "amount_out": amount_out,
                "min_out": min_out,
                "input_is_base": str(input_is_base),
            },
            timestamp_ms=timestamp_ms,
            tx_hash_hex=tx_hash_hex,
        )
        return record

    # The height of the last committed block: one block for each contract event.
    def current_height(self) -> int:
        return FIXTURE_GENESIS_HEIGHT + len(self.contract_events)

    def append_event(
        self,
        contract_alias: str,
        entrypoint: str,
        authority: str,
        payload: dict[str, Any],
        *,
        timestamp_ms: int | None = None,
        tx_hash_hex: str | None = None,
    ) -> dict[str, Any]:
        module = ALIAS_TO_MODULE[contract_alias]
        contract_address = ALIAS_TO_ADDRESS[contract_alias]
        event_kind = ENTRYPOINT_TO_EVENT_KIND[entrypoint]
        timestamp_ms = timestamp_ms or self.next_timestamp()
        tx_hash_hex = tx_hash_hex or self.next_hash_hex()
        numeric_fields = {
            key: value
            for key, value in payload.items()
            if isinstance(value, (int, float))
        }
        asset_ids = sorted({
            BASE_ASSET_ID,
            *[
                str(value)
                for value in payload.values()
                if isinstance(value, str) and "#" in value
            ],
        })
        event = {
            "event_id": f"{tx_hash_hex}:0",
            "schema_version": 1,
            "provenance": "emitted",
            "authority": authority,
            "timestamp_ms": timestamp_ms,
            "tx_hash_hex": tx_hash_hex,
            "block_height": self.current_height() + 1,
            "block_hash_hex": f"block-{tx_hash_hex}",
            "result_ok": True,
            "contract_address": contract_address,
            "contract_alias": contract_alias,
            "module": module,
            "event_kind": event_kind,
            "participants": [authority],
            "asset_ids": asset_ids,
            "numeric_fields": numeric_fields,
            "payload": payload,
            "gas_asset_id": BASE_ASSET_ID,
            "fee_sponsor": authority,
            "gas_limit": 100000,
        }
        self.contract_events.append(event)
        self.activities.append(
            {
                "authority": authority,
                "timestamp_ms": timestamp_ms,
                "entrypoint_hash": tx_hash_hex,
                "result_ok": True,
                "contract_address": contract_address,
                "contract_alias": contract_alias,
                "contract_entrypoint": entrypoint,
                "contract_payload": payload,
                "gas_asset_id": BASE_ASSET_ID,
                "fee_sponsor": authority,
                "gas_limit": 100000,
            }
        )
        self.status_by_hash[tx_hash_hex] = {"status": {"kind": "Applied", "block_height": len(self.contract_events)}}
        self.notify_sse(
            {
                "event_id": event["event_id"],
                "module": module,
                "event_kind": event_kind,
                "tx_hash_hex": tx_hash_hex,
            }
        )
        return event

    def mirror_swap_history(self, record_id: int) -> list[Any] | None:
        record = next((item for item in self.swap_records if item["record_id"] == record_id), None)
        if not record:
            return None
        return [
            record["authority"],
            str(record["input_is_base"]),
            record["amount_in"],
            record["amount_out"],
            record["min_out"],
            str(record["block_height"]),
        ]

    def view(self, contract_address: str, entrypoint: str, payload: dict[str, Any]) -> Any:
        if contract_address == FIXTURE_ROUTER_ADDRESS:
            if entrypoint == "router_assets":
                return [BASE_ASSET_ID, QUOTE_ASSET_ID]
            if entrypoint == "swap_history_head":
                return str(self.next_record_id)
            if entrypoint == "mirror_swap_history":
                return self.mirror_swap_history(int(payload.get("record_id") or 0))
        if contract_address == FIXTURE_PERPS_ADDRESS:
            if entrypoint == "engine_config":
                return [
                    "usdt#soraswap.universal",
                    "perps-custody@universal",
                    "perps-oracle@universal",
                    0,
                    2,
                    8,
                    201,
                    202,
                    64,
                ]
            if entrypoint == "collateral_pool_state":
                return ["perps-custody@universal", 1000, 110, 890]
            if entrypoint == "automation_state":
                return [1, 201, 202, 4, 64, 0, 0]
            if entrypoint == "market_state" and int(payload.get("market_id") or 0) == 1:
                return [1, 1, 480, 80000, 50000, 500, 1000, 100, 4, 120, 0, 0, 64]
            if entrypoint == "market_oracle_state" and int(payload.get("market_id") or 0) == 1:
                return [10000, 10000, 25, 100, 174]
            if entrypoint == "risk_state" and int(payload.get("market_id") or 0) == 1:
                return [480, 80000, 0, 60, 0, 0, 0, 0]
            if entrypoint == "position_state" and int(payload.get("position_id") or 0) == 7:
                return [1, 1, 1, 480, 110, 0, 0, 10000, 10000, 10000, 0]
        return None

    def view_batch(self, request: dict[str, Any]) -> dict[str, Any]:
        authority = str(request.get("authority") or FIXTURE_AUTHORITY)
        items = []
        for item in request.get("items") or []:
            contract_address = str(item.get("contract_address") or "")
            contract_alias = str(item.get("contract_alias") or "")
            if not contract_address and contract_alias:
                contract_address = ALIAS_TO_ADDRESS.get(contract_alias, "")
            entrypoint = str(item.get("entrypoint") or "")
            payload = item.get("payload") if isinstance(item.get("payload"), dict) else {}
            result = self.view(contract_address, entrypoint, payload)
            items.append(
                {
                    "request_id": item.get("request_id"),
                    "ok": result is not None,
                    "dataspace": "universal",
                    "contract_address": contract_address,
                    "entrypoint": entrypoint,
                    "result": result,
                    "error": None if result is not None else "unsupported_entrypoint",
                    "authority": authority,
                }
            )
        return {"ok": True, "items": items}

    def list_activity(self, query: dict[str, list[str]]) -> dict[str, Any]:
        authority = parse_str(query, "authority")
        contract_address = parse_str(query, "contract_address")
        contract_entrypoint = parse_str(query, "contract_entrypoint")
        result_ok = parse_str(query, "result_ok").lower() or "true"
        limit = max(1, parse_int(query, "limit", 200))
        offset = max(0, parse_int(query, "offset", 0))

        items = list(reversed(self.activities))
        if authority:
            items = [item for item in items if item["authority"] == authority]
        if contract_address:
            items = [item for item in items if item["contract_address"] == contract_address]
        if contract_entrypoint:
            items = [item for item in items if item["contract_entrypoint"] == contract_entrypoint]
        if result_ok in {"true", "false"}:
            expected = result_ok == "true"
            items = [item for item in items if bool(item["result_ok"]) == expected]
        return {"items": items[offset:offset + limit], "total": len(items)}

    def list_contract_events(self, query: dict[str, list[str]]) -> dict[str, Any]:
        authority = parse_str(query, "authority")
        contract_address = parse_str(query, "contract_address")
        contract_alias = parse_str(query, "contract_alias")
        module = parse_str(query, "module")
        event_kind = parse_str(query, "event_kind")
        participant = parse_str(query, "participant")
        asset_id = parse_str(query, "asset_id")
        provenance = parse_str(query, "provenance")
        result_ok = parse_str(query, "result_ok").lower() or "true"
        limit = max(1, parse_int(query, "limit", 200))
        offset = max(0, parse_int(query, "offset", 0))

        items = list(reversed(self.contract_events))
        if authority:
            items = [item for item in items if item["authority"] == authority]
        if contract_address:
            items = [item for item in items if item["contract_address"] == contract_address]
        if contract_alias:
            items = [item for item in items if item["contract_alias"] == contract_alias]
        if module:
            items = [item for item in items if item["module"] == module]
        if event_kind:
            items = [item for item in items if item["event_kind"] == event_kind]
        if participant:
            items = [item for item in items if participant in item["participants"]]
        if asset_id:
            items = [item for item in items if asset_id in item["asset_ids"]]
        if provenance:
            items = [item for item in items if item["provenance"] == provenance]
        if result_ok in {"true", "false"}:
            expected = result_ok == "true"
            items = [item for item in items if bool(item["result_ok"]) == expected]
        return {"items": items[offset:offset + limit], "total": len(items)}

    def swap_fill_items(
        self,
        authority: str,
        *,
        limit: int,
        offset: int,
    ) -> list[dict[str, Any]]:
        fills = [record for record in reversed(self.swap_records) if record["authority"] == authority]
        items = []
        for record in fills[offset:offset + limit]:
            input_is_base = int(record["input_is_base"])
            amount_in = Decimal(record["amount_in"])
            amount_out = Decimal(record["amount_out"])
            min_out = Decimal(record["min_out"])
            side = "buy" if input_is_base == 1 else "sell"
            price = float(amount_in / amount_out if input_is_base == 1 else amount_out / amount_in)
            protection_ratio = float((amount_out - min_out) / min_out) if min_out > 0 else None
            items.append(
                {
                    "recordId": record["record_id"],
                    "trader": record["authority"],
                    "inputIsBase": input_is_base,
                    "amountIn": record["amount_in"],
                    "amountOut": record["amount_out"],
                    "minOut": record["min_out"],
                    "side": side,
                    "price": price,
                    "protectionRatio": protection_ratio,
                    "timestampMs": record["timestamp_ms"],
                    "executionHash": record["tx_hash_hex"],
                }
            )
        return items

    def swaps_fills_rollup(self, query: dict[str, list[str]]) -> dict[str, Any]:
        authority = parse_str(query, "authority") or FIXTURE_AUTHORITY
        limit = max(1, parse_int(query, "limit", 120))
        offset = max(0, parse_int(query, "offset", 0))
        items = self.swap_fill_items(authority, limit=limit, offset=offset)
        total = len([record for record in self.swap_records if record["authority"] == authority])
        return {
            "ok": True,
            "authority": authority,
            "contract_address": FIXTURE_ROUTER_ADDRESS,
            "contract_alias": "dlmm.dlmm_router",
            "base_asset_id": BASE_ASSET_ID,
            "quote_asset_id": QUOTE_ASSET_ID,
            "history_head": self.next_record_id,
            "scanned": total,
            "total": total,
            "items": items,
        }

    def swaps_candles_rollup(self, query: dict[str, list[str]]) -> dict[str, Any]:
        authority = parse_str(query, "authority") or FIXTURE_AUTHORITY
        if "bucket_secs" in query:
            bucket_ms = parse_int(query, "bucket_secs", DEFAULT_BUCKET_MS // 1000) * 1000
        else:
            bucket_ms = parse_int(query, "bucket_ms", DEFAULT_BUCKET_MS)
        bucket_ms = max(60_000, bucket_ms)
        limit = max(1, parse_int(query, "limit", 120))
        offset = max(0, parse_int(query, "offset", 0))
        buckets: dict[int, dict[str, Any]] = {}

        for record in [item for item in self.swap_records if item["authority"] == authority]:
            timestamp_ms = int(record["timestamp_ms"])
            bucket_start_ms = timestamp_ms - (timestamp_ms % bucket_ms)
            input_is_base = int(record["input_is_base"])
            amount_in = Decimal(record["amount_in"])
            amount_out = Decimal(record["amount_out"])
            price = float(amount_in / amount_out if input_is_base == 1 else amount_out / amount_in)
            entry = buckets.setdefault(
                bucket_start_ms,
                {
                    "bucketStartMs": bucket_start_ms,
                    "open": price,
                    "high": price,
                    "low": price,
                    "close": price,
                    "buyCount": 0,
                    "sellCount": 0,
                    "baseVolume": 0.0,
                    "quoteVolume": 0.0,
                },
            )
            entry["high"] = max(entry["high"], price)
            entry["low"] = min(entry["low"], price)
            entry["close"] = price
            if input_is_base == 1:
                entry["buyCount"] += 1
                entry["baseVolume"] += float(amount_in)
                entry["quoteVolume"] += float(amount_out)
            else:
                entry["sellCount"] += 1
                entry["baseVolume"] += float(amount_out)
                entry["quoteVolume"] += float(amount_in)

        items = [buckets[key] for key in sorted(buckets.keys(), reverse=True)][offset:offset + limit]
        return {
            "ok": True,
            "authority": authority,
            "bucketSecs": bucket_ms // 1000,
            "bucketMs": bucket_ms,
            "items": items,
        }

    def trader_activity_items(self, authority: str, limit: int, offset: int, module: str = "") -> tuple[list[dict[str, Any]], int]:
        events = [
            event
            for event in reversed(self.contract_events)
            if event["authority"] == authority and event["module"] in MODULE_ORDER and event["result_ok"]
        ]
        if module:
            events = [event for event in events if event["module"] == module]

        items = [self.activity_item_from_event(event) for event in events]
        total = len(items)
        return items[offset:offset + limit], total

    def activity_item_from_event(self, event: dict[str, Any]) -> dict[str, Any]:
        payload = event.get("payload") or {}
        module = event["module"]
        event_kind = event["event_kind"]
        action = humanize_event_kind(event_kind)
        exposure = "-"
        context = MODULE_LABELS[module]

        if event_kind == "swap_executed":
            # Native router events are raw projections, without preformatted
            # labels or an entrypoint name supplied by the browser.
            return {
                **{key: event[key] for key in (
                    "event_id", "schema_version", "provenance", "authority", "timestamp_ms",
                    "block_height", "block_hash_hex", "result_ok", "contract_address",
                    "event_kind", "participants", "payload",
                )},
                "execution_hash_hex": event["tx_hash_hex"],
            }
        elif module == "batchAuction":
            order_id = payload.get("order_id")
            amount = payload.get("amount")
            limit_tick = payload.get("limit_tick")
            side = payload.get("side")
            action = {
                "batch_auction_order_submitted": "Submitted auction order",
                "batch_auction_order_cancelled": "Cancelled auction order",
                "batch_auction_order_settled": "Settled auction order",
            }.get(event_kind, action)
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(amount), 0)} {'base' if side == 2 else 'quote'}" if isinstance(amount, (int, float)) else "",
                    f"tick {format_amount(float(limit_tick), 0)}" if isinstance(limit_tick, (int, float)) else "",
                ]
                if part
            ) or "Auction order"
            context = f"Order {order_id}" if isinstance(order_id, str) and order_id else "Epoch auction"
        elif event_kind in {"n3x_minted", "n3x_redeemed"}:
            amount = int(payload.get("amount", payload.get("n3x_amount", 0)) or 0)
            action = "Minted n3x" if event_kind == "n3x_minted" else "Redeemed n3x"
            exposure = f"{format_amount(amount, 0)} {'basket in' if event_kind == 'n3x_minted' else 'N3X'}"
            context = "Basket rebalance"
        elif module == "perps":
            market_id = payload.get("market_id")
            position_id = payload.get("position_id")
            size = payload.get("size", payload.get("size_delta", payload.get("notional")))
            margin = payload.get("margin", payload.get("margin_delta", payload.get("amount")))
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(size), 0)} size" if isinstance(size, (int, float)) else "",
                    f"{format_amount(float(margin), 0)} margin" if isinstance(margin, (int, float)) else "",
                ]
                if part
            ) or "Perp action"
            context = " · ".join(
                part
                for part in [
                    f"Market {market_id}" if isinstance(market_id, int) else "",
                    f"Position #{position_id}" if isinstance(position_id, (int, str)) else "",
                ]
                if part
            ) or "Perps"
            action = {
                "perps_position_opened": "Opened perp",
                "perps_position_modified": "Modified perp",
                "perps_margin_added": "Added margin",
                "perps_margin_removed": "Removed margin",
                "perps_position_closed": "Closed perp",
                "perps_funding_claimed": "Claimed funding",
                "perps_funding_synced": "Synced funding",
                "perps_liquidation_pass": "Liquidation pass",
            }.get(event_kind, action)
        elif module == "farms":
            amount = payload.get("amount")
            position = payload.get("position")
            exposure = format_amount(float(amount), 0) if isinstance(amount, (int, float)) else "Farm action"
            context = f"Position {position}" if isinstance(position, str) and position else "Farm position"
        elif module == "launchpad":
            sale = payload.get("sale")
            allocation = payload.get("allocation")
            amount = payload.get("amount", payload.get("payment_amount"))
            exposure = format_amount(float(amount), 0) if isinstance(amount, (int, float)) else "Launchpad action"
            context = " · ".join(part for part in [sale, allocation] if isinstance(part, str) and part) or "Launchpad"
        elif module == "options":
            series_id = payload.get("series_id")
            position_id = payload.get("position_id")
            notional = payload.get("notional")
            collateral = payload.get("amount")
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(notional), 0)} notional" if isinstance(notional, (int, float)) else "",
                    f"{format_amount(float(collateral), 0)} collateral" if isinstance(collateral, (int, float)) else "",
                ]
                if part
            ) or "Option action"
            context = " · ".join(
                part
                for part in [
                    f"Series #{series_id}" if isinstance(series_id, int) else "",
                    f"Position #{position_id}" if isinstance(position_id, int) else "",
                ]
                if part
            ) or "Options"
        elif module == "cover":
            policy_id = payload.get("policy_id")
            notional = payload.get("notional", payload.get("covered_notional"))
            payout = payload.get("payout_amount")
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(notional), 0)} covered" if isinstance(notional, (int, float)) else "",
                    f"{format_amount(float(payout), 0)} payout" if isinstance(payout, (int, float)) else "",
                ]
                if part
            ) or "Policy action"
            context = f"Policy #{policy_id}" if isinstance(policy_id, int) else "Cover"
        elif module == "intents":
            intent_id = payload.get("intent_id")
            amount_in = payload.get("amount_in")
            amount_out = payload.get("amount_out")
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(amount_in), 0)} in" if isinstance(amount_in, (int, float)) else "",
                    f"{format_amount(float(amount_out), 0)} out" if isinstance(amount_out, (int, float)) else "",
                ]
                if part
            ) or "Intent action"
            context = f"Intent {intent_id}" if isinstance(intent_id, str) and intent_id else "Solver intent"
        elif module == "vaults":
            vault_id = payload.get("vault_id")
            request_id = payload.get("request_id")
            amount = payload.get("amount", payload.get("shares"))
            exposure = format_amount(float(amount), 0) if isinstance(amount, (int, float)) else "Vault action"
            context = " · ".join(part for part in [vault_id, request_id] if isinstance(part, str) and part) or "Vault shares"
        elif module == "escrow":
            escrow_id = payload.get("escrow_id")
            amount = payload.get("amount")
            condition_code = payload.get("condition_code")
            action = {
                "escrow_opened": "Opened escrow",
                "escrow_accepted": "Accepted escrow",
                "escrow_cancelled": "Cancelled escrow",
                "escrow_refunded": "Refunded escrow",
            }.get(event_kind, action)
            exposure = " · ".join(
                part
                for part in [
                    format_amount(float(amount), 0) if isinstance(amount, (int, float)) else "",
                    f"condition {condition_code}" if isinstance(condition_code, int) else "",
                ]
                if part
            ) or "Escrow action"
            context = f"Escrow {escrow_id}" if isinstance(escrow_id, str) and escrow_id else "Conditional escrow"
        elif module == "operators":
            service = payload.get("service")
            amount = payload.get("amount", payload.get("min_bond"))
            health = payload.get("health_bps")
            exposure = " · ".join(
                part
                for part in [
                    format_amount(float(amount), 0) if isinstance(amount, (int, float)) else "",
                    f"{format_amount(float(health) / 100, 2)}% health" if isinstance(health, (int, float)) else "",
                ]
                if part
            ) or "Operator action"
            context = f"Service {service}" if isinstance(service, str) and service else "Bonded operator"
        elif module == "margin":
            market_id = payload.get("market_id")
            account_key = payload.get("account_key")
            amount = payload.get("amount", payload.get("exposure_delta", payload.get("max_exposure")))
            exposure = format_amount(float(amount), 0) if isinstance(amount, (int, float)) else "Margin action"
            context = " · ".join(part for part in [market_id, account_key] if isinstance(part, str) and part) or "Portfolio margin"
        elif module == "rwa":
            market_id = payload.get("market_id")
            redemption_id = payload.get("redemption_id")
            shares = payload.get("shares", payload.get("total_shares"))
            nav = payload.get("nav_per_share", payload.get("initial_nav_per_share"))
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(shares), 0)} shares" if isinstance(shares, (int, float)) else "",
                    f"{format_amount(float(nav), 0)} NAV" if isinstance(nav, (int, float)) else "",
                ]
                if part
            ) or "RWA action"
            context = " · ".join(part for part in [market_id, redemption_id] if isinstance(part, str) and part) or "RWA market"
        elif module == "dlmmHooks":
            hook_id = payload.get("hook_id")
            order_id = payload.get("order_id")
            amount_in = payload.get("amount_in")
            amount_out = payload.get("amount_out", payload.get("min_out"))
            exposure = " · ".join(
                part
                for part in [
                    f"{format_amount(float(amount_in), 0)} in" if isinstance(amount_in, (int, float)) else "",
                    f"{format_amount(float(amount_out), 0)} out" if isinstance(amount_out, (int, float)) else "",
                ]
                if part
            ) or "Hook action"
            context = " · ".join(part for part in [hook_id, order_id] if isinstance(part, str) and part) or "DLMM hook"

        return {
            "moduleKey": module,
            "moduleLabel": MODULE_LABELS[module],
            "timestampMs": event["timestamp_ms"],
            "action": action,
            "exposure": exposure,
            "context": context,
            "executionHash": event["tx_hash_hex"],
        }

    def trader_activity_rollup(self, query: dict[str, list[str]]) -> dict[str, Any]:
        authority = parse_str(query, "authority") or FIXTURE_AUTHORITY
        limit = max(1, parse_int(query, "limit", 64))
        offset = max(0, parse_int(query, "offset", 0))
        module = parse_str(query, "module")
        items, total = self.trader_activity_items(authority, limit, offset, module)
        return {"ok": True, "items": items, "total": total}

    def compute_swap_metrics(self, authority: str) -> dict[str, Any]:
        fills = [record for record in reversed(self.swap_records) if record["authority"] == authority]
        # Preserve all quantity digits when deciding whether a sale has a known basis.
        quote_inventory = Fraction(0)
        known_basis = True
        cost_basis_base = 0.0
        realized_pnl_base = 0.0
        total_base_spent = 0.0
        total_base_realized = 0.0
        total_quote_bought = 0.0
        total_quote_sold = 0.0
        win_count = 0.0
        sell_count = 0.0
        cushion_ratio_sum = 0.0
        cushion_count = 0.0

        normalized_fills = self.swap_fill_items(authority, limit=max(1, len(fills)), offset=0)
        for fill in reversed(normalized_fills):
            amount_in = Fraction(fill["amountIn"])
            amount_out = Fraction(fill["amountOut"])
            if fill["side"] == "buy":
                total_base_spent += float(amount_in)
                total_quote_bought += float(amount_out)
                quote_inventory += amount_out
                cost_basis_base += float(amount_in)
            else:
                total_base_realized += float(amount_out)
                total_quote_sold += float(amount_in)
                sell_count += 1.0
                if amount_in > quote_inventory:
                    known_basis = False
                sold_quote = min(amount_in, quote_inventory)
                cost_portion = cost_basis_base * float(sold_quote / quote_inventory) if quote_inventory else 0.0
                trade_realized = float(amount_out) - cost_portion
                realized_pnl_base += trade_realized
                if trade_realized > 0:
                    win_count += 1.0
                quote_inventory -= sold_quote
                cost_basis_base = max(0.0, cost_basis_base - cost_portion)
            if isinstance(fill.get("protectionRatio"), (int, float)):
                cushion_ratio_sum += float(fill["protectionRatio"])
                cushion_count += 1.0

        avg_entry = (total_base_spent / total_quote_bought) if total_quote_bought > 0 else None
        avg_exit = (total_base_realized / total_quote_sold) if total_quote_sold > 0 else None
        last_price = normalized_fills[0]["price"] if normalized_fills else None
        unrealized_pnl_base = (
            (float(quote_inventory) * last_price) - cost_basis_base
            if known_basis and last_price is not None
            else None
        )
        total_pnl_base = realized_pnl_base + unrealized_pnl_base if unrealized_pnl_base is not None else None

        return {
            "avgEntry": avg_entry,
            "avgExit": avg_exit,
            "openQuoteAmount": float(quote_inventory),
            "realizedPnlBase": realized_pnl_base if known_basis else None,
            "unrealizedPnlBase": unrealized_pnl_base,
            "totalPnlBase": total_pnl_base,
            "totalBaseSpent": total_base_spent,
            "totalBaseRealized": total_base_realized,
            "lastPrice": last_price,
            "winRate": (win_count / sell_count) if known_basis and sell_count > 0 else None,
            "avgCushionRatio": (cushion_ratio_sum / cushion_count) if cushion_count > 0 else None,
        }

    def build_module_cards(self, authority: str) -> list[dict[str, Any]]:
        base_symbol = asset_ticker(BASE_ASSET_ID)
        quote_symbol = asset_ticker(QUOTE_ASSET_ID)
        metrics = self.compute_swap_metrics(authority)
        fills = self.swap_fill_items(authority, limit=120, offset=0)
        activities, _ = self.trader_activity_items(authority, 64, 0)
        latest_by_module = {module: next((item for item in activities if item.get("moduleKey") == module), None) for module in MODULE_ORDER}

        cards = []
        for module in MODULE_ORDER:
            contract_key = MODULE_TO_CONTRACT_KEY[module]
            contract_address = ALIAS_TO_ADDRESS.get(contract_key)
            if module == "swaps":
                cards.append(
                    {
                        "key": "swaps",
                        "label": "Swaps",
                        "contractKey": contract_key,
                        "contractAddress": contract_address,
                        "statusTone": "live" if fills else "watch",
                        "statusLabel": "Trading" if fills else "Awaiting flow",
                        "hero": format_signed_amount(metrics["totalPnlBase"], base_symbol)
                        if isinstance(metrics.get("totalPnlBase"), (int, float))
                        else ("Unknown" if fills else "No personal PnL yet"),
                        "blurb": (
                            f"Avg entry {format_amount(metrics['avgEntry'], 4)} {base_symbol} · "
                            f"Open {format_amount(metrics['openQuoteAmount'], 4)} {quote_symbol} · "
                            f"{len(fills)} executed fills"
                            if fills and isinstance(metrics.get("avgEntry"), (int, float))
                            else ("Cost basis unavailable." if fills else "No successful fills in the visible journal window yet.")
                        ),
                        "radarValue": f"{len(fills)} fills" if fills else "No fills",
                        "metrics": [
                            {
                                "label": "Avg Entry",
                                "value": f"{format_amount(metrics['avgEntry'], 4)} {base_symbol}"
                                if isinstance(metrics.get("avgEntry"), (int, float))
                                else "-",
                            },
                            {
                                "label": "Realized",
                                "value": format_signed_amount(metrics["realizedPnlBase"], base_symbol)
                                if metrics["realizedPnlBase"] is not None else "Unknown",
                            },
                            {
                                "label": "Open Quote",
                                "value": f"{format_amount(metrics['openQuoteAmount'], 4)} {quote_symbol}",
                            },
                        ],
                    }
                )
                continue

            latest = latest_by_module[module]
            if latest is None:
                cards.append(
                    {
                        "key": module,
                        "label": MODULE_LABELS[module],
                        "contractKey": contract_key,
                        "contractAddress": contract_address,
                        "statusTone": "watch",
                        "statusLabel": "Watching",
                        "hero": "No recent wallet activity",
                        "blurb": "This product is deployed, but no recent canonical trader events were found for the selected authority.",
                        "radarValue": "Watching",
                        "metrics": [
                            {"label": "Contract", "value": contract_key},
                            {"label": "Last Action", "value": "None yet"},
                            {"label": "Last Seen", "value": "-"},
                        ],
                    }
                )
                continue

            cards.append(
                {
                    "key": module,
                    "label": MODULE_LABELS[module],
                    "contractKey": contract_key,
                    "contractAddress": contract_address,
                    "statusTone": "live",
                    "statusLabel": "Live",
                    "hero": latest["exposure"],
                    "blurb": f"{latest['action']} · {latest['context']}",
                    "radarValue": latest["action"],
                    "metrics": [
                        {"label": "Latest", "value": latest["action"]},
                        {"label": "Context", "value": latest["context"]},
                        {"label": "Last Seen", "value": format_timestamp_label(latest["timestampMs"])},
                    ],
                }
            )
        return cards

    def trader_account_rollup(self, query: dict[str, list[str]]) -> dict[str, Any]:
        authority = parse_str(query, "authority") or FIXTURE_AUTHORITY
        fills = self.swap_fill_items(authority, limit=120, offset=0)
        return {
            "ok": True,
            "authority": authority,
            "assets": {
                "baseAssetId": BASE_ASSET_ID,
                "quoteAssetId": QUOTE_ASSET_ID,
            },
            "historyHead": self.next_record_id,
            "fillCount": len(fills),
            "metrics": self.compute_swap_metrics(authority),
            "modules": self.build_module_cards(authority),
        }

    def normalize_call_payload(self, entrypoint: str, payload: dict[str, Any]) -> dict[str, Any]:
        normalized = dict(payload)
        if entrypoint == "route_swap":
            normalized.setdefault("amount_in", "100")
            normalized.setdefault("input_is_base", 1)
            normalized.setdefault("min_out", "95")
        elif entrypoint == "submit_order":
            normalized.setdefault("order_id", "bid-1")
            normalized.setdefault("side", 1)
            normalized.setdefault("amount", 100)
            normalized.setdefault("limit_tick", 1000000)
        elif entrypoint in {"cancel_order", "settle_order"}:
            normalized.setdefault("order_id", "bid-1")
        elif entrypoint == "deposit_and_mint":
            normalized.setdefault("usdt_in", 3334)
            normalized.setdefault("usdc_in", 3333)
            normalized.setdefault("kusd_in", 3333)
            normalized.setdefault(
                "amount",
                str(
                    int(normalized["usdt_in"])
                    + int(normalized["usdc_in"])
                    + int(normalized["kusd_in"])
                ),
            )
        elif entrypoint == "burn_and_redeem":
            normalized.setdefault("n3x_amount", 180)
            normalized.setdefault("amount", normalized["n3x_amount"])
        elif entrypoint == "open_position":
            normalized.setdefault("market_id", 1)
            normalized.setdefault("size", 520)
            normalized.setdefault("margin", 120)
            normalized.setdefault("requested_leverage_bps", 40000)
        elif entrypoint == "modify_position":
            normalized.setdefault("position_id", 7)
            normalized.setdefault("size_delta", 40)
            normalized.setdefault("margin_delta", 10)
            normalized.setdefault("requested_leverage_bps", 40000)
        elif entrypoint in {"add_margin", "remove_margin"}:
            normalized.setdefault("position_id", 7)
            normalized.setdefault("amount", 24)
        elif entrypoint == "close_position":
            normalized.setdefault("position_id", 7)
        elif entrypoint in {"stake", "unstake"}:
            normalized.setdefault("position", "yield-alpha")
            normalized.setdefault("amount", 120)
        elif entrypoint == "claim":
            normalized.setdefault("position", "yield-alpha")
            normalized.setdefault("amount", 42)
        elif entrypoint == "contribute_recorded":
            normalized.setdefault("sale", "seed-alpha")
            normalized.setdefault("allocation", "alloc-alpha")
            normalized.setdefault("payment_amount", 260)
            normalized.setdefault("amount", normalized["payment_amount"])
        elif entrypoint in {"claim_allocation", "refund_allocation"}:
            normalized.setdefault("allocation", "alloc-alpha")
        elif entrypoint == "close_due_sale":
            normalized.setdefault("sale", "seed-alpha")
        elif entrypoint == "buy_shout":
            normalized.setdefault("series_id", 12)
            normalized.setdefault("notional", 220)
        elif entrypoint == "buy_outperformance":
            normalized.setdefault("series_id", 12)
            normalized.setdefault("notional", 240)
        elif entrypoint in {"exercise_shout_position", "exercise_outperformance_position", "settle_expired_position"}:
            normalized.setdefault("position_id", 77)
        elif entrypoint == "fund_series_collateral":
            normalized.setdefault("series_id", 12)
            normalized.setdefault("amount", 1000)
        elif entrypoint == "withdraw_series_collateral":
            normalized.setdefault("series_id", 12)
            normalized.setdefault("amount", 100)
        elif entrypoint == "close_series":
            normalized.setdefault("series_id", 12)
        elif entrypoint == "register_policy":
            normalized.setdefault("lower_bound", 9000)
            normalized.setdefault("upper_bound", 11000)
            normalized.setdefault("payout_amount", 260)
            normalized.setdefault("term_slots", 7200)
            normalized.setdefault("breach_duration_slots", 10)
            normalized.setdefault("required_observations", 2)
            normalized.setdefault("covered_notional", 1100)
            normalized.setdefault("premium_paid", 32)
        elif entrypoint == "route_claim":
            normalized.setdefault("policy_id", 5)
        elif entrypoint == "open_intent":
            normalized.setdefault("intent_id", "intent-1")
            normalized.setdefault("amount_in", 100)
            normalized.setdefault("min_out", 97)
            normalized.setdefault("solver_fee_bps", 25)
        elif entrypoint == "fill_intent":
            normalized.setdefault("intent_id", "intent-1")
            normalized.setdefault("amount_out", 99)
        elif entrypoint == "cancel_intent":
            normalized.setdefault("intent_id", "intent-1")
        elif entrypoint == "register_vault":
            normalized.setdefault("vault_id", "n3x-savings")
            normalized.setdefault("strategy_code", 1)
        elif entrypoint == "deposit":
            normalized.setdefault("vault_id", "n3x-savings")
            normalized.setdefault("amount", 250)
        elif entrypoint == "request_redeem":
            normalized.setdefault("vault_id", "n3x-savings")
            normalized.setdefault("request_id", "redeem-1")
            normalized.setdefault("shares", 40)
        elif entrypoint == "claim_redeem":
            normalized.setdefault("request_id", "redeem-1")
        elif entrypoint == "open_escrow":
            normalized.setdefault("escrow_id", "escrow-1")
            normalized.setdefault("taker", "i105fixturetaker@universal")
            normalized.setdefault("asset", N3X_ASSET_ID)
            normalized.setdefault("amount", 100)
            normalized.setdefault("expiry_slot", 1000000)
            normalized.setdefault("condition_code", 7)
        elif entrypoint == "accept_escrow":
            normalized.setdefault("escrow_id", "escrow-1")
            normalized.setdefault("condition_code", 7)
        elif entrypoint in {"cancel_escrow", "refund_expired"}:
            normalized.setdefault("escrow_id", "escrow-1")
        elif entrypoint == "register_operator":
            normalized.setdefault("service", "solver")
            normalized.setdefault("min_bond", 1000)
        elif entrypoint == "bond":
            normalized.setdefault("service", "solver")
            normalized.setdefault("amount", 1000)
        elif entrypoint == "heartbeat":
            normalized.setdefault("service", "solver")
            normalized.setdefault("health_bps", 9700)
        elif entrypoint == "claim_fees":
            normalized.setdefault("service", "solver")
        elif entrypoint == "deposit_collateral":
            normalized.setdefault("market_id", "perps-btc")
            normalized.setdefault("account_key", "alice")
            normalized.setdefault("amount", 500)
        elif entrypoint == "withdraw_collateral":
            normalized.setdefault("account_key", "alice")
            normalized.setdefault("amount", 100)
        elif entrypoint == "approve_exposure":
            normalized.setdefault("market_id", "perps-btc")
            normalized.setdefault("account_key", "alice")
            normalized.setdefault("max_exposure", 300)
        elif entrypoint == "lock_exposure":
            normalized.setdefault("market_id", "perps-btc")
            normalized.setdefault("account_key", "alice")
            normalized.setdefault("exposure_delta", 300)
        elif entrypoint == "liquidate_account":
            normalized.setdefault("account_key", "alice")
        elif entrypoint == "issue_lot":
            normalized.setdefault("market_id", "tbill-1")
            normalized.setdefault("initial_nav_per_share", 101)
            normalized.setdefault("total_shares", 10000)
        elif entrypoint == "report_nav":
            normalized.setdefault("market_id", "tbill-1")
            normalized.setdefault("nav_per_share", 101)
            normalized.setdefault("total_shares", 10000)
        elif entrypoint == "request_redemption":
            normalized.setdefault("market_id", "tbill-1")
            normalized.setdefault("redemption_id", "r-1")
            normalized.setdefault("shares", 250)
            normalized.setdefault("min_payout", 25250)
        elif entrypoint == "settle_redemption":
            normalized.setdefault("redemption_id", "r-1")
        elif entrypoint == "configure_hook_policy":
            normalized.setdefault("hook_id", "limit")
            normalized.setdefault("phase", 3)
            normalized.setdefault("max_fee_pips", 25)
            normalized.setdefault("enabled", 1)
        elif entrypoint == "place_limit_order":
            normalized.setdefault("order_id", "order-1")
            normalized.setdefault("hook_id", "limit")
            normalized.setdefault("amount_in", 100)
            normalized.setdefault("min_out", 99)
        elif entrypoint == "schedule_twamm":
            normalized.setdefault("order_id", "twamm-1")
            normalized.setdefault("input_is_base", 1)
            normalized.setdefault("total_in", 1000)
            normalized.setdefault("slice_in", 100)
            normalized.setdefault("min_total_out", 950)
            normalized.setdefault("interval_slots", 2)
            normalized.setdefault("start_slot", self.current_height() + 12)
        elif entrypoint in {"cancel_twamm", "claim_twamm", "remove_stale_twamm"}:
            normalized.setdefault("order_id", "twamm-1")
        elif entrypoint == "record_execution":
            normalized.setdefault("order_id", "order-1")
            normalized.setdefault("amount_in", 100)
            normalized.setdefault("amount_out", 101)
        return normalized

    def submit_call(self, request: dict[str, Any], *, mutate: bool = True, tx_hash_hex: str | None = None) -> dict[str, Any]:
        authority = str(request.get("authority") or FIXTURE_AUTHORITY)
        entrypoint = str(request.get("entrypoint") or "")
        contract_address = str(request.get("contract_address") or "")
        contract_alias = ADDRESS_TO_ALIAS.get(contract_address)
        if entrypoint not in SUPPORTED_ENTRYPOINTS or not contract_alias:
            return {"error": "unsupported_entrypoint"}

        payload = request.get("payload") if isinstance(request.get("payload"), dict) else {}
        manifest_entrypoint = CURRENT_MANIFEST_ENTRYPOINTS.get(contract_alias, {}).get(entrypoint)
        if not manifest_entrypoint:
            return {"error": "invalid_payload_schema"}
        params = manifest_entrypoint.get("params") or []
        if frozenset(payload) != frozenset(param["name"] for param in params):
            return {"error": "invalid_payload_schema"}
        try:
            trader_ui.contract_console.validate_manifest_numeric_arguments(
                {
                    "contracts": [
                        {
                            "contract_address": contract_address,
                            "entrypoints": [manifest_entrypoint],
                        }
                    ]
                },
                contract_address=contract_address,
                entrypoint_name=entrypoint,
                payload=payload,
            )
        except ValueError:
            return {"error": "invalid_payload_schema"}
        if not mutate:
            return {"validated": True}
        normalized_payload = self.normalize_call_payload(entrypoint, payload)
        if entrypoint == "schedule_twamm":
            # The contract's rule: the order starts at or after the block that includes it and
            # at most `TwammMaxWaitSlots` after it. The call lands in the next block.
            inclusion_height = self.current_height() + 1
            start_slot = int(normalized_payload.get("start_slot", 0))
            if start_slot < inclusion_height or start_slot - inclusion_height > TWAMM_MAX_WAIT_SLOTS:
                return {"error": "InvalidStartSlot"}
        tx_hash_hex = tx_hash_hex or self.next_hash_hex()
        if entrypoint == "route_swap":
            amount_in = Decimal(normalized_payload["amount_in"])
            input_is_base = int(normalized_payload["input_is_base"])
            min_out = Decimal(normalized_payload["min_out"])
            with localcontext() as ctx:
                ctx.prec = 190  # 512-bit mantissa plus 28 decimal places
                if input_is_base == 1:
                    amount_out = max(min_out, amount_in - 7 if amount_in > 7 else amount_in)
                else:
                    amount_out = max(min_out, amount_in + 11)
            self.append_swap_fill(authority, input_is_base, amount_in, amount_out, min_out, tx_hash_hex)
        else:
            self.append_event(contract_alias, entrypoint, authority, normalized_payload, tx_hash_hex=tx_hash_hex)

        return {
            "submitted": True,
            "tx_hash_hex": tx_hash_hex,
            "status": {"kind": "Pending"},
        }


class MockToriiHandler(BaseHTTPRequestHandler):
    server_version = "MockTorii/0.2"

    @property
    def state(self) -> MockToriiState:
        return self.server.state  # type: ignore[attr-defined]

    def log_message(self, format: str, *args: object) -> None:  # noqa: A003
        return

    def parse_json_body(self) -> dict[str, Any]:
        length = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(length) if length > 0 else b"{}"
        self.raw_request_body = raw
        return json.loads(raw.decode("utf-8") or "{}")

    def has_valid_canonical_account_auth(self) -> bool:
        values: dict[str, str] = {}
        for header in trader_ui.contract_console.CANONICAL_ACCOUNT_AUTH_HEADERS:
            entries = self.headers.get_all(header) or []
            if len(entries) != 1:
                return False
            values[header] = entries[0]
        if values["X-Iroha-Account"] != trader_ui.contract_console.canonical_ed25519_account_header(
            FIXTURE_PUBLIC_KEY
        ):
            return False
        raw_key = bytes.fromhex(FIXTURE_PUBLIC_KEY.removeprefix("ed0120"))
        if values["X-Iroha-Public-Key"] != base64.b64encode(raw_key).decode("ascii"):
            return False
        timestamp_raw = values["X-Iroha-Timestamp-Ms"]
        try:
            timestamp_ms = int(timestamp_raw)
        except ValueError:
            return False
        if str(timestamp_ms) != timestamp_raw:
            return False
        try:
            message = trader_ui.contract_console.canonical_account_request_message(
                FIXTURE_NETWORK_ID,
                self.command,
                f"http://fixture{self.path}",
                self.raw_request_body,
                timestamp_ms,
                values["X-Iroha-Nonce"],
            )
            return trader_ui.contract_console.verify_ed25519_signature_b64(
                FIXTURE_PUBLIC_KEY,
                message,
                values["X-Iroha-Signature"],
            )
        except ValueError:
            return False

    def do_GET(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        query = urllib.parse.parse_qs(parsed.query, keep_blank_values=False)

        if parsed.path == "/v1/contracts/state" and query.get("contract_address") == [FIXTURE_LAUNCHPAD_ADDRESS]:
            paths = query["paths"][0].split(",")
            values = {}
            for allocation, sale, paid, amount, success in (
                ("alloc-alpha", "seed-alpha", "259.995", "173.33", "1"),
                ("alloc-refund", "refund-sale", "90", "60", "0"),
            ):
                position = {
                    "AllocationSale": sale, "AllocationBuyer": FIXTURE_AUTHORITY,
                    "AllocationPaymentAmount": paid, "AllocationSaleAmount": amount,
                    "AllocationClaimed": "0", "AllocationRefunded": "0",
                }
                terms = {
                    "PaymentAsset": BASE_ASSET_ID, "SaleAsset": QUOTE_ASSET_ID,
                    "Closed": "1", "Successful": success, "Seeded": success,
                    "ClaimInventory": "200", "ClaimStartSlot": "1", "ClaimEndSlot": "3",
                }
                if success == "1":
                    terms["SeedDeadlineSlot"] = "10"
                for name, fields in ((allocation, position), (sale, terms)):
                    for field, value in fields.items():
                        values[f"{field}/json-{json.dumps(name)}"] = value
            entries = [
                {"path": path, "found": True, "value_json": values[path]}
                if path in values else {"path": path, "found": False}
                for path in paths
            ]
            json_response(self, HTTPStatus.OK, {
                "contract_address": FIXTURE_LAUNCHPAD_ADDRESS, "paths": paths,
                "entries": entries, "offset": 0, "limit": len(paths),
            })
            return

        if parsed.path.startswith("/v1/assets/definitions/"):
            selector = urllib.parse.unquote(parsed.path.removeprefix("/v1/assets/definitions/"))
            scale = ASSET_SCALES.get(selector)
            if scale is None:
                json_response(self, HTTPStatus.NOT_FOUND, {"code": "not_found"})
                return
            json_response(
                self,
                HTTPStatus.OK,
                {
                    "id": f"fixture-{asset_ticker(selector).lower()}-asset-definition",
                    "alias": selector,
                    "spec": {"scale": scale},
                    "alias_binding": {
                        "alias": selector,
                        "status": "permanent",
                        "bound_at_ms": 1,
                    },
                },
            )
            return

        if parsed.path == "/status/blocks":
            with self.state.lock:
                height = self.state.current_height()
            json_response(self, HTTPStatus.OK, height)
            return

        if parsed.path in {"/v1/events/sse", "/v1/contracts/events/sse"}:
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Connection", "keep-alive")
            self.end_headers()
            last_sequence = 0
            try:
                self.wfile.write(b"event: ready\ndata: {\"kind\":\"ready\"}\n\n")
                self.wfile.flush()
                while True:
                    last_sequence, payload = self.state.next_sse_frame(last_sequence, timeout=1.0)
                    if payload is None:
                        self.wfile.write(b": keepalive\n\n")
                    else:
                        self.wfile.write(
                            b"event: contract_event\n" if parsed.path == "/v1/contracts/events/sse" else b"event: pipeline\n"
                        )
                        self.wfile.write(b"data: ")
                        self.wfile.write(json.dumps(payload).encode("utf-8"))
                        self.wfile.write(b"\n\n")
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError):
                return
            return

        with self.state.lock:
            if parsed.path == "/v1/contracts/activity":
                json_response(self, HTTPStatus.OK, self.state.list_activity(query))
                return
            if parsed.path == "/v1/contracts/events":
                json_response(self, HTTPStatus.OK, self.state.list_contract_events(query))
                return
            if parsed.path == "/v1/contracts/rollups/swaps/fills":
                json_response(self, HTTPStatus.OK, self.state.swaps_fills_rollup(query))
                return
            if parsed.path == "/v1/contracts/rollups/swaps/candles":
                json_response(self, HTTPStatus.OK, self.state.swaps_candles_rollup(query))
                return
            if parsed.path == "/v1/contracts/rollups/trader/activity":
                json_response(self, HTTPStatus.OK, self.state.trader_activity_rollup(query))
                return
            if parsed.path == "/v1/contracts/rollups/trader/account":
                json_response(self, HTTPStatus.OK, self.state.trader_account_rollup(query))
                return
            if parsed.path == "/v1/pipeline/transactions/status":
                tx_hash_hex = parse_str(query, "hash")
                scope = parse_str(query, "scope") or "global"
                payload = dict(
                    self.state.status_by_hash.get(tx_hash_hex, {"status": {"kind": "Committed"}})
                )
                resolved_from = "queue" if payload["status"]["kind"] == "Queued" else "state"
                payload.update({"hash": tx_hash_hex, "scope": scope, "resolved_from": resolved_from})
                json_response(
                    self,
                    HTTPStatus.OK,
                    payload,
                )
                return

        json_response(self, HTTPStatus.NOT_FOUND, {"code": "not_found"})

    def do_POST(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        request = self.parse_json_body()
        if (
            parsed.path in trader_ui.contract_console.CANONICAL_ACCOUNT_AUTH_PATHS
            and not self.has_valid_canonical_account_auth()
        ):
            json_response(self, HTTPStatus.UNAUTHORIZED, {"code": "canonical_authentication_required"})
            return

        with self.state.lock:
            if parsed.path == "/v1/contracts/view":
                contract_address = str(request.get("contract_address") or "")
                entrypoint = str(request.get("entrypoint") or "")
                payload = request.get("payload") if isinstance(request.get("payload"), dict) else {}
                response = self.state.view(contract_address, entrypoint, payload)
                if response is None:
                    json_response(self, HTTPStatus.BAD_REQUEST, {"code": "unsupported_entrypoint"})
                    return
                json_response(self, HTTPStatus.OK, response)
                return

            if parsed.path == "/v1/contracts/view/batch":
                json_response(self, HTTPStatus.OK, self.state.view_batch(request))
                return

            if parsed.path == "/v1/contracts/call/simulate":
                contract = next(item for item in CONTRACTS if item["contract_key"] == ADDRESS_TO_ALIAS[request["contract_address"]])
                json_response(self, HTTPStatus.OK, {
                    "ok": True, "error": None, "fault": None, "contract_address": request["contract_address"],
                    "code_hash_hex": fixture_code_hash(contract), "abi_hash_hex": fixture_abi_hash(contract),
                    "entrypoint": request["entrypoint"], "gas_limit": request["gas_limit"], "gas_used": 4_157_075,
                })
                return
            if parsed.path == "/v1/contracts/call":
                if (type(request.get("creation_time_ms")) is not int or request["creation_time_ms"] <= 0
                        or type(request.get("transaction_ttl_ms")) is not int or request["transaction_ttl_ms"] != 900_000):
                    json_response(self, HTTPStatus.BAD_REQUEST, {"code": "invalid_call_lifetime"})
                    return
                submitted = "signature_b64" in request or "public_key_hex" in request
                if submitted and request.get("transaction_payload_b64") != current_contract_call_response(
                    request, submitted=False
                )["transaction_payload_b64"]:
                    json_response(self, HTTPStatus.BAD_REQUEST, {"code": "invalid_prepared_payload"})
                    return
                tx_hash = hashlib.sha256(base64.b64decode(request["transaction_payload_b64"])).hexdigest() if submitted else None
                response = self.state.submit_call(request, mutate=submitted, tx_hash_hex=tx_hash)
                if "error" in response:
                    json_response(self, HTTPStatus.BAD_REQUEST, {"code": response["error"]})
                    return
                json_response(
                    self,
                    HTTPStatus.OK,
                    current_contract_call_response(
                        request,
                        submitted=submitted,
                        tx_hash_hex=str(response.get("tx_hash_hex") or "") if submitted else None,
                    ),
                )
                return

        json_response(self, HTTPStatus.NOT_FOUND, {"code": "not_found"})


def start_server(server: ThreadingHTTPServer) -> threading.Thread:
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    return thread


def verify_fixture_intent(repo_root, environment, signer, request, prepared, artifact):
    expected = current_contract_call_response(request, submitted=False)
    if expected["transaction_payload_b64"] != prepared["transaction_payload_b64"]:
        raise ValueError("prepared call differs from the expected fixture transaction")
    return hashlib.sha256(base64.b64decode(expected["transaction_payload_b64"])).hexdigest()


def main() -> int:
    trader_ui.contract_console.verify_local_call_intent = verify_fixture_intent
    tempdir = tempfile.TemporaryDirectory(prefix="soraswap-trader-fixture-")
    fixture_root = Path(tempdir.name)

    upstream_state = MockToriiState()
    upstream_server = FastThreadingHTTPServer(("127.0.0.1", 0), MockToriiHandler)
    upstream_server.state = upstream_state  # type: ignore[attr-defined]
    upstream_thread = start_server(upstream_server)
    upstream_host, upstream_port = upstream_server.server_address
    upstream_url = f"http://{upstream_host}:{upstream_port}"

    build_fixture_repo(fixture_root, upstream_url)

    signer = trader_ui.contract_console.SignerBinding(
        environment="fixture",
        config_path=fixture_root / "config" / "fixture.client.toml",
        authority=FIXTURE_AUTHORITY,
        torii_url=upstream_url,
        network_id=FIXTURE_NETWORK_ID,
        private_key=FIXTURE_PRIVATE_KEY,
        public_key=FIXTURE_PUBLIC_KEY,
        basic_auth=None,
        warnings=[],
        source="explicit",
    )
    state = trader_ui.TraderUiState(fixture_root, {"fixture": signer})
    app_server = FastThreadingHTTPServer(("127.0.0.1", 0), trader_ui.TraderUiHandler)
    app_server.state = state  # type: ignore[attr-defined]
    app_thread = start_server(app_server)
    app_host, app_port = app_server.server_address
    app_url = f"http://{app_host}:{app_port}"

    stop_event = threading.Event()

    def handle_signal(signum, frame) -> None:  # noqa: ARG001
        stop_event.set()

    signal.signal(signal.SIGTERM, handle_signal)
    signal.signal(signal.SIGINT, handle_signal)

    print(json.dumps({"url": app_url, "upstream_url": upstream_url}), flush=True)

    try:
        while not stop_event.wait(0.25):
            pass
    finally:
        app_server.shutdown()
        upstream_server.shutdown()
        app_server.server_close()
        upstream_server.server_close()
        app_thread.join(timeout=5)
        upstream_thread.join(timeout=5)
        tempdir.cleanup()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
