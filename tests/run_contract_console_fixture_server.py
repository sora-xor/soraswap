#!/usr/bin/env python3
from __future__ import annotations

import importlib.util
import base64
import hashlib
import json
from native_deployment_fixture import response as native_deploy_response
import os
import signal
import sys
import tempfile
import threading
import urllib.parse
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
MODULE_PATH = REPO_ROOT / "scripts" / "serve_contract_console.py"
MODULE_NAME = "soraswap_contract_console_fixture_server"

spec = importlib.util.spec_from_file_location(MODULE_NAME, MODULE_PATH)
contract_console = importlib.util.module_from_spec(spec)
assert spec.loader is not None
sys.modules[MODULE_NAME] = contract_console
spec.loader.exec_module(contract_console)


BRIDGE_ADDRESS = "irohac1fixturebridge00000000000000000000000000000000000"
FIXTURE_GENERATED_AT = "20260407T000000Z"
BRIDGE_CODE_HASH = "1" * 64
BRIDGE_ABI_HASH = "2" * 64
BRIDGE_DEPLOY_NONCE = 1
BRIDGE_TEST_PRIVATE_KEY = "8026209d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
BRIDGE_TEST_PUBLIC_KEY = "ed0120d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
FIXTURE_NETWORK_ID = "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"
XOR_ASSET_DEFINITION_ID = "6TEAJqbb8oEPmLncoNiMRbLEK6tw"


def canonical_hash_literal(raw_hash: str) -> str:
    body = raw_hash.upper()
    return f"hash:{body}#{contract_console.iroha_literal_crc16('hash', body):04X}"


def current_deploy_response(torii_url: str) -> dict[str, Any]:
    return native_deploy_response(chain="fixture-chain", alias="sccp_bridge::bridge.universal",
                                 address=BRIDGE_ADDRESS, nonce=BRIDGE_DEPLOY_NONCE,
                                 code_hash=BRIDGE_CODE_HASH, abi_hash=BRIDGE_ABI_HASH)


def json_response(handler: BaseHTTPRequestHandler, status: int, payload: dict[str, Any]) -> None:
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
    os.symlink(REPO_ROOT / "ui" / "contract_console", root / "ui" / "contract_console", target_is_directory=True)

    bridge_source = root / "contracts" / "bridge" / "sccp_bridge.ko"
    bridge_source.parent.mkdir(parents=True, exist_ok=True)
    bridge_source.write_text("// fixture bridge contract\n", encoding="utf-8")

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
    deployment_record = {
        "contract_key": "bridge.sccp_bridge",
        "generated_at": FIXTURE_GENERATED_AT,
        "environment": "fixture",
        "contract_source": "contracts/bridge/sccp_bridge.ko",
        "contract_alias": "sccp_bridge::bridge.universal",
        "dataspace_alias": "universal",
        "dataspace_id": "0",
        "contract_address": BRIDGE_ADDRESS,
        "deploy_nonce": BRIDGE_DEPLOY_NONCE,
        "code_hash_hex": BRIDGE_CODE_HASH,
        "abi_hash_hex": BRIDGE_ABI_HASH,
        "deploy_strategy": "soraswap_contract_deploy",
        "chain_fingerprint": chain_fingerprint,
        "response": current_deploy_response(torii_url),
    }
    write_json(environment_root / "bridge.sccp_bridge.deploy.json", deployment_record)
    write_json(
        environment_root / "contracts.latest.json",
        {
            "generated_at": FIXTURE_GENERATED_AT,
            "status": "completed",
            "environment": "fixture",
            "chain_fingerprint": chain_fingerprint,
            "contracts": [deployment_record],
        },
    )
    write_json(
        environment_root / "bridge.sccp_bridge.manifest.json",
        {
            "generated_at": FIXTURE_GENERATED_AT,
            "environment": "fixture",
            "contract_key": "bridge.sccp_bridge",
            "code_hash": canonical_hash_literal(BRIDGE_CODE_HASH),
            "abi_hash": canonical_hash_literal(BRIDGE_ABI_HASH),
            "entrypoints": [
                {"name": "listing_config", "kind": {"kind": "View"}, "params": [], "return_type": "tuple"},
                {"name": "mirror_asset", "kind": {"kind": "View"}, "params": [{"name": "asset_key", "type_name": "Name"}], "return_type": "tuple"},
                {"name": "asset_config", "kind": {"kind": "View"}, "params": [{"name": "asset_key", "type_name": "Name"}], "return_type": "tuple"},
                {"name": "mirror_route", "kind": {"kind": "View"}, "params": [{"name": "route", "type_name": "Name"}], "return_type": "tuple"},
                {"name": "route_config", "kind": {"kind": "View"}, "params": [{"name": "route", "type_name": "Name"}], "return_type": "tuple"},
                {"name": "mirror_outbound", "kind": {"kind": "View"}, "params": [{"name": "transfer", "type_name": "Name"}], "return_type": "tuple"},
                {"name": "outbound_config", "kind": {"kind": "View"}, "params": [{"name": "transfer", "type_name": "Name"}], "return_type": "tuple"},
                {"name": "inbound_consumed", "kind": {"kind": "View"}, "params": [{"name": "message_id", "type_name": "Name"}], "return_type": "int"},
                {
                    "name": "lock_to_remote",
                    "kind": {"kind": "Kotoage"},
                    "params": [
                        {"name": "route", "type_name": "Name"},
                        {"name": "transfer", "type_name": "Name"},
                        {"name": "recipient", "type_name": "Name"},
                        {"name": "amount", "type_name": "quantity"},
                    ],
                    "return_type": "int",
                    "permission": "AssetOps",
                },
                {
                    "name": "finalize_inbound",
                    "kind": {"kind": "Kotoage"},
                    "params": [
                        {"name": "route", "type_name": "Name"},
                        {"name": "message_id", "type_name": "Name"},
                        {"name": "recipient", "type_name": "AccountId"},
                        {"name": "amount", "type_name": "quantity"},
                    ],
                    "return_type": "int",
                    "permission": "AssetOps",
                },
            ]
        },
    )


class MockToriiState:
    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.history_items: list[dict[str, Any]] = [
            {"hash": "aa" * 32, "status": "Committed", "kind": "seeded"},
        ]
        self.status_by_hash: dict[str, dict[str, Any]] = {
            "aa" * 32: {"status": {"kind": "Committed"}},
        }

    def register_submission(self, kind: str, request: dict[str, Any], *, terminal: bool = True) -> str:
        with self.lock:
            tx_hash_hex = hashlib.sha256(base64.b64decode(request["transaction_payload_b64"])).hexdigest()
            self.history_items.insert(0, {
                "hash": tx_hash_hex,
                "status": "Committed" if terminal else "Queued",
                "kind": kind,
                "entrypoint": request.get("entrypoint"),
            })
            self.history_items = self.history_items[:10]
            if terminal:
                self.status_by_hash[tx_hash_hex] = {
                    "status": {"kind": "Applied", "block_height": 42},
                }
            else:
                self.status_by_hash[tx_hash_hex] = {
                    "status": {"kind": "Queued"},
                }
            return tx_hash_hex


class MockToriiHandler(BaseHTTPRequestHandler):
    server_version = "MockTorii/0.1"

    @property
    def state(self) -> MockToriiState:
        return self.server.state  # type: ignore[attr-defined]

    def log_message(self, format: str, *args: object) -> None:
        return

    def parse_json_body(self) -> dict[str, Any]:
        length = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(length) if length > 0 else b"{}"
        self.raw_request_body = raw
        return json.loads(raw.decode("utf-8") or "{}")

    def has_valid_canonical_account_auth(self) -> bool:
        values: dict[str, str] = {}
        for header in contract_console.CANONICAL_ACCOUNT_AUTH_HEADERS:
            entries = self.headers.get_all(header) or []
            if len(entries) != 1:
                return False
            values[header] = entries[0]
        if values["X-Iroha-Account"] != contract_console.canonical_ed25519_account_header(
            BRIDGE_TEST_PUBLIC_KEY
        ):
            return False
        raw_key = bytes.fromhex(BRIDGE_TEST_PUBLIC_KEY.removeprefix("ed0120"))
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
            message = contract_console.canonical_account_request_message(
                FIXTURE_NETWORK_ID,
                self.command,
                f"http://fixture{self.path}",
                self.raw_request_body,
                timestamp_ms,
                values["X-Iroha-Nonce"],
            )
            return contract_console.verify_ed25519_signature_b64(
                BRIDGE_TEST_PUBLIC_KEY,
                message,
                values["X-Iroha-Signature"],
            )
        except ValueError:
            return False

    def do_GET(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        query = urllib.parse.parse_qs(parsed.query, keep_blank_values=False)
        if parsed.path.startswith("/v1/assets/definitions/"):
            selector = urllib.parse.unquote(parsed.path.removeprefix("/v1/assets/definitions/"))
            if selector == "xor#universal":
                json_response(
                    self,
                    HTTPStatus.OK,
                    {
                        "id": XOR_ASSET_DEFINITION_ID,
                        "alias": selector,
                        "spec": {"scale": 9},
                        "alias_binding": {
                            "alias": selector,
                            "status": "permanent",
                            "bound_at_ms": 1,
                        },
                    },
                )
                return
            json_response(self, HTTPStatus.NOT_FOUND, {"code": "not_found"})
            return
        if parsed.path == "/v1/sccp/capabilities":
            json_response(self, HTTPStatus.OK, {
                "committed_height": 42,
                "light_client_profiles": [],
                "limits": {"recent_messages": 50, "outbound_page": 256, "controls_page": 64, "rotations_page": 16},
            })
            return
        if parsed.path == "/v1/sccp/registry":
            json_response(self, HTTPStatus.OK, [{
                "network": {"network": "ethereum_mainnet", "profile": None},
                "route_id": "taira_eth_xor",
                "revisions": {"1": {"activation": {"activation": "bidirectional", "detail": None}}},
            }])
            return
        if parsed.path == "/v1/sccp/messages/recent":
            json_response(self, HTTPStatus.OK, {"messages": [], "next_before": None})
            return
        if parsed.path.startswith("/v1/sccp/messages/"):
            message_id = parsed.path.split("/")[4]
            if parsed.path.endswith("/proof"):
                value = {"message_id": list(bytes.fromhex(message_id)), "leaf_index": 0,
                         "path": [], "payload": "AQ==", "deadline_ms": 42,
                         "block": {"height": 2}, "certificate": {"height": 2}}
            else:
                value = {
                    "direction": "outbound",
                    "detail": {
                        "message_id": list(bytes.fromhex(message_id)),
                        "state": {"state": "recorded", "detail": {"deadline_ms": 42, "provable": True}},
                    },
                }
            json_response(self, HTTPStatus.OK, value)
            return
        if parsed.path == "/v1/pipeline/transactions/status":
            tx_hash_hex = str((query.get("hash") or [""])[0])
            scope = str((query.get("scope") or ["global"])[0])
            payload = dict(self.state.status_by_hash.get(
                tx_hash_hex,
                {"status": {"kind": "Committed"}},
            ))
            resolved_from = "queue" if payload["status"]["kind"] == "Queued" else "state"
            payload.update({"hash": tx_hash_hex, "scope": scope, "resolved_from": resolved_from})
            json_response(self, HTTPStatus.OK, payload)
            return
        if parsed.path == "/v1/explorer/transactions":
            json_response(self, HTTPStatus.OK, {"items": list(self.state.history_items), "next_cursor": None})
            return

        json_response(self, HTTPStatus.NOT_FOUND, {"code": "not_found"})

    def do_POST(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        request = self.parse_json_body()
        if parsed.path in contract_console.CANONICAL_ACCOUNT_AUTH_PATHS and not self.has_valid_canonical_account_auth():
            json_response(self, HTTPStatus.UNAUTHORIZED, {"code": "canonical_authentication_required"})
            return
        if parsed.path == "/v1/contracts/view":
            entrypoint = request.get("entrypoint")
            payload = request.get("payload") or {}
            account = request["authority"]
            response_map = {
                "listing_config": [XOR_ASSET_DEFINITION_ID, account, "0", "1"],
                "mirror_asset": ["1", "0", "9", "0"],
                "asset_config": [XOR_ASSET_DEFINITION_ID, account, "0", "9"],
                "asset_vault_bound": "1",
                "asset_vault_account": account,
                "mirror_route": ["1", "1", "1", "2"],
                "route_config": ["xor", "1", XOR_ASSET_DEFINITION_ID, account],
                "route_provenance": ["0", payload.get("route")],
                "mirror_outbound": ["1", "25", "1", "1"],
                "outbound_config": ["fixture_lane", account, "0x" + "11" * 20, "25"],
                "inbound_consumed": "0",
            }
            if entrypoint not in response_map:
                json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "unknown bridge view"})
                return
            json_response(self, HTTPStatus.OK, {
                "ok": True, "dataspace": "universal", "contract_address": BRIDGE_ADDRESS,
                "code_hash_hex": BRIDGE_CODE_HASH, "abi_hash_hex": BRIDGE_ABI_HASH,
                "entrypoint": entrypoint, "result": response_map[entrypoint],
            })
            return
        if parsed.path == "/v1/contracts/call/simulate":
            json_response(self, HTTPStatus.OK, {
                "ok": True, "error": None, "fault": None, "contract_address": request["contract_address"],
                "code_hash_hex": BRIDGE_CODE_HASH, "abi_hash_hex": BRIDGE_ABI_HASH,
                "entrypoint": request["entrypoint"], "gas_limit": request["gas_limit"], "gas_used": 4_157_075,
            })
            return
        if parsed.path == "/v1/contracts/call":
            preparation_keys = {
                "authority",
                "contract_address",
                "entrypoint",
                "fee_payment",
                "creation_time_ms",
                "transaction_ttl_ms",
            }
            if "payload" in request:
                preparation_keys.add("payload")
            submission_keys = preparation_keys | {
                "transaction_payload_b64",
                "public_key_hex",
                "signature_b64",
            }
            request_keys = frozenset(request)
            if request_keys not in {
                frozenset(preparation_keys),
                frozenset(submission_keys),
            }:
                json_response(self, HTTPStatus.BAD_REQUEST, {"code": "closed_dto_violation"})
                return

            creation_time_ms = request["creation_time_ms"]
            if (type(creation_time_ms) is not int or creation_time_ms <= 0
                    or type(request["transaction_ttl_ms"]) is not int or request["transaction_ttl_ms"] != 900_000):
                json_response(self, HTTPStatus.BAD_REQUEST, {"code": "invalid_call_lifetime"})
                return
            prepared_request = {key: request[key] for key in preparation_keys}
            transaction = json.dumps(
                {
                    "creation_time_ms": creation_time_ms,
                    "request": prepared_request,
                },
                separators=(",", ":"),
                sort_keys=True,
            ).encode("utf-8")
            transaction_payload_b64 = base64.b64encode(transaction).decode("ascii")
            signing_message = contract_console.iroha_transaction_signing_message(transaction)
            signing_message_b64 = base64.b64encode(signing_message).decode("ascii")
            fee_payment = request.get("fee_payment")
            try:
                gas_limit = fee_payment["value"]["gas_limit"]
            except (KeyError, TypeError):
                json_response(self, HTTPStatus.BAD_REQUEST, {"code": "invalid_fee_payment"})
                return

            submitted = request_keys == frozenset(submission_keys)
            tx_hash_hex: str | None = None
            entrypoint_hash_hex: str | None = None
            if submitted:
                if (
                    request.get("transaction_payload_b64") != transaction_payload_b64
                    or request.get("public_key_hex")
                    != contract_console.raw_ed25519_public_key_hex(BRIDGE_TEST_PUBLIC_KEY)
                    or not contract_console.verify_ed25519_signature_b64(
                        BRIDGE_TEST_PUBLIC_KEY,
                        signing_message,
                        request.get("signature_b64"),
                    )
                ):
                    json_response(self, HTTPStatus.BAD_REQUEST, {"code": "detached_payload_mismatch"})
                    return
                payload = request.get("payload") if isinstance(request, dict) else {}
                terminal = not (
                    isinstance(payload, dict) and payload.get("route") == "timeout_route"
                )
                tx_hash_hex = self.state.register_submission(
                    "contract_call",
                    request,
                    terminal=terminal,
                )
                entrypoint_hash_hex = tx_hash_hex

            operation_receipt = {
                "operation_kind": "contract_call",
                "status": "submitted" if submitted else "pending_signature",
                "transport": "torii",
                "dataspace": "0",
                "contract_alias": None,
                "contract_address": request["contract_address"],
                "code_hash_hex": BRIDGE_CODE_HASH,
                "abi_hash_hex": BRIDGE_ABI_HASH,
                "tx_hash_hex": tx_hash_hex,
                "entrypoint": request["entrypoint"],
                "entrypoint_hash_hex": entrypoint_hash_hex,
                "gas_limit": gas_limit,
                "gas_used": None,
                "fee_payment": fee_payment,
                "payload_digest_hex": "89" * 32,
            }
            json_response(
                self,
                HTTPStatus.OK,
                {
                    "ok": True,
                    "submitted": submitted,
                    "dataspace": "0",
                    "contract_address": request["contract_address"],
                    "code_hash_hex": BRIDGE_CODE_HASH,
                    "abi_hash_hex": BRIDGE_ABI_HASH,
                    "creation_time_ms": creation_time_ms,
                    "pipeline_status": None,
                    "transaction_ttl_ms": request["transaction_ttl_ms"],
                    "tx_hash_hex": tx_hash_hex,
                    "entrypoint_hash_hex": entrypoint_hash_hex,
                    "transaction_payload_b64": None if submitted else transaction_payload_b64,
                    "signing_message_b64": None if submitted else signing_message_b64,
                    "entrypoint": request["entrypoint"],
                    "operation_receipt": operation_receipt,
                },
            )
            return
        json_response(self, HTTPStatus.NOT_FOUND, {"code": "not_found"})


def start_server(server: ThreadingHTTPServer) -> threading.Thread:
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    return thread


def verify_fixture_intent(repo_root, environment, signer, request, prepared, artifact):
    transaction = json.dumps({"creation_time_ms": prepared["creation_time_ms"], "request": request},
                             separators=(",", ":"), sort_keys=True).encode()
    if base64.b64encode(transaction).decode() != prepared["transaction_payload_b64"]:
        raise ValueError("prepared call differs from the expected fixture transaction")
    return hashlib.sha256(transaction).hexdigest()


def main() -> int:
    contract_console.verify_local_call_intent = verify_fixture_intent
    tempdir = tempfile.TemporaryDirectory(prefix="soraswap-console-fixture-")
    fixture_root = Path(tempdir.name)

    upstream_state = MockToriiState()
    upstream_server = ThreadingHTTPServer(("127.0.0.1", 0), MockToriiHandler)
    upstream_server.state = upstream_state  # type: ignore[attr-defined]
    upstream_thread = start_server(upstream_server)
    upstream_host, upstream_port = upstream_server.server_address
    upstream_url = f"http://{upstream_host}:{upstream_port}"

    build_fixture_repo(fixture_root, upstream_url)

    signer = contract_console.SignerBinding(
        environment="fixture",
        config_path=fixture_root / "config" / "fixture.client.toml",
        authority="i105fixtureoperator@universal",
        torii_url=upstream_url,
        network_id=FIXTURE_NETWORK_ID,
        private_key=BRIDGE_TEST_PRIVATE_KEY,
        public_key=BRIDGE_TEST_PUBLIC_KEY,
        basic_auth=None,
        warnings=[],
        source="explicit",
    )
    state = contract_console.ContractConsoleState(fixture_root, {"fixture": signer})
    app_server = ThreadingHTTPServer(("127.0.0.1", 0), contract_console.ContractConsoleHandler)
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
