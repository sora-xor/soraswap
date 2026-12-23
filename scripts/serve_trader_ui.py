#!/usr/bin/env python3
"""Serve the SoraSwap trader cockpit."""

from __future__ import annotations

import argparse
import base64
import json
import mimetypes
import re
import socketserver
import sys
import unicodedata
import urllib.parse
import urllib.request
import urllib.error
from http import HTTPStatus
from http.client import HTTPException
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

import serve_contract_console as contract_console
from secure_client_config import _decode_output_escapes, event_restart_tails


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_GAS_LIMIT = 1500000
DEFAULT_ROUTER_CONTRACT_KEY = "dlmm.dlmm_router"
LAUNCHPAD_CONTRACT_KEY = "launchpad.sale_factory"
ALLOCATION_FIELDS = (
    "AllocationSale", "AllocationBuyer", "AllocationPaymentAmount", "AllocationSaleAmount",
    "AllocationClaimed", "AllocationRefunded",
)
SALE_PAYOUT_FIELDS = (
    "SaleAsset", "PaymentAsset", "Closed", "Successful", "Seeded", "SeedDeadlineSlot",
    "ClaimInventory", "ClaimStartSlot", "ClaimEndSlot",
)
DEFAULT_READ_PROXY_LIMIT_CAP = 500
DEFAULT_READ_PROXY_OFFSET_CAP = 10000
DEFAULT_SSE_QUERY_TEXT_CAP = 256
MAX_SSE_LINE_BYTES = 1_048_576
READ_PROXY_TEXT_QUERY_KEYS = {"authority", "contract_address", "cursor", "module"}
SSE_TEXT_QUERY_KEYS = {"authority", "contract_address", "cursor", "module"}
READ_PROXY_LIMITS = {
    "/v1/contracts/activity": {"default": 200, "cap": DEFAULT_READ_PROXY_LIMIT_CAP},
    "/v1/contracts/events": {"default": 200, "cap": DEFAULT_READ_PROXY_LIMIT_CAP},
    "/v1/contracts/rollups/swaps/fills": {"default": 120, "cap": DEFAULT_READ_PROXY_LIMIT_CAP},
    "/v1/contracts/rollups/swaps/candles": {"default": 120, "cap": DEFAULT_READ_PROXY_LIMIT_CAP},
    "/v1/contracts/rollups/trader/activity": {"default": 64, "cap": DEFAULT_READ_PROXY_LIMIT_CAP},
}
READ_PROXY_ALLOWLIST_PATHS = set(READ_PROXY_LIMITS) | {
    "/v1/contracts/rollups/trader/account",
}
READ_PROXY_TEXT_QUERY_KEYS_BY_PATH = {
    "/v1/contracts/rollups/trader/account": {"authority"},
}
READ_PROXY_INT_QUERY_LIMITS_BY_PATH = {
    "/v1/contracts/rollups/swaps/candles": {
        "bucket_secs": {"default": 3600, "minimum": 1, "maximum": 86400},
    },
}


class LaunchpadReadError(ValueError):
    """A local validation message safe for the allocation response."""


def launchpad_name(value: object) -> str:
    # Iroha Name is a canonical, case-sensitive UTF-8 key. Never rewrite a
    # pasted ID into the key of a different sale or allocation.
    if not isinstance(value, str) or not value or len(value.encode("utf-8")) > 255:
        raise LaunchpadReadError("Expected a non-empty Launchpad name of at most 255 UTF-8 bytes.")
    if not unicodedata.is_normalized("NFC", value) or re.search(
        r"[\s@#$\x00-\x1f\x7f-\x9f\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]", value
    ):
        raise LaunchpadReadError("Invalid Launchpad name. Copy the exact ID from the contribution.")
    return value


def decode_launchpad_record(
    result: dict[str, Any], address: str, paths: list[str]
) -> dict[str, str]:
    """Accept only a complete, ordered exact-state response for the selected factory."""
    data = result.get("response_json")
    if (
        result.get("ok") is not True or result.get("incomplete")
        or not isinstance(data, dict)
        or set(data) != {"contract_address", "paths", "entries", "offset", "limit"}
        or data["contract_address"] != address or data["paths"] != paths
        or type(data["offset"]) is not int or data["offset"] != 0
        or type(data["limit"]) is not int or data["limit"] != len(paths)
        or not isinstance(data["entries"], list) or len(data["entries"]) != len(paths)
    ):
        raise LaunchpadReadError("Could not verify the exact Launchpad state response.")
    values = {}
    for path, entry in zip(paths, data["entries"], strict=True):
        field = path.split("/", 1)[0]
        if not isinstance(entry, dict) or entry.get("path") != path:
            raise LaunchpadReadError("Unexpected Launchpad record selector.")
        if entry == {"path": path, "found": False} and entry["found"] is False:
            if field == "SeedDeadlineSlot":
                continue
            if field == "AllocationSale":
                raise LaunchpadReadError("This allocation does not exist. Check the allocation ID.")
        value = entry.get("value_json")
        if (
            set(entry) != {"path", "found", "value_json"} or entry["found"] is not True
            or not isinstance(value, str) or not value or value != value.strip()
        ):
            raise LaunchpadReadError(f"Missing or invalid Launchpad field {field}.")
        values[field] = value
    return values


def _first_query_value(value: str | list[str] | tuple[str, ...] | None) -> str | None:
    if value is None:
        return None
    if isinstance(value, list | tuple):
        return str(value[0]) if value else None
    return str(value)


def _bounded_int_query_value(
    value: str | list[str] | tuple[str, ...] | None,
    *,
    default: int,
    minimum: int,
    maximum: int,
) -> str:
    raw = _first_query_value(value)
    try:
        parsed = int(raw) if raw not in (None, "") else default
    except (TypeError, ValueError):
        parsed = default
    parsed = max(minimum, min(maximum, parsed))
    return str(parsed)


def bounded_read_proxy_query(
    upstream_path: str,
    query_params: dict[str, list[str]],
) -> dict[str, str | list[str]]:
    if upstream_path.startswith("/v1/assets/definitions/"):
        return {}
    if upstream_path not in READ_PROXY_ALLOWLIST_PATHS:
        return contract_console.query_dict_from_pairs(query_params)

    query: dict[str, str | list[str]] = {}
    text_query_keys = READ_PROXY_TEXT_QUERY_KEYS_BY_PATH.get(upstream_path, READ_PROXY_TEXT_QUERY_KEYS)
    for key in sorted(text_query_keys):
        value = _bounded_text_query_value(
            query_params.get(key),
            maximum_length=DEFAULT_SSE_QUERY_TEXT_CAP,
        )
        if value:
            query[key] = value

    int_query_limits = READ_PROXY_INT_QUERY_LIMITS_BY_PATH.get(upstream_path, {})
    for key, config in int_query_limits.items():
        if key in query_params:
            query[key] = _bounded_int_query_value(
                query_params.get(key),
                default=config["default"],
                minimum=config["minimum"],
                maximum=config["maximum"],
            )

    limit_config = READ_PROXY_LIMITS.get(upstream_path)
    if limit_config is None:
        return query

    query["limit"] = _bounded_int_query_value(
        query_params.get("limit"),
        default=limit_config["default"],
        minimum=1,
        maximum=limit_config["cap"],
    )
    for offset_key in ("from", "offset"):
        if offset_key in query_params:
            query[offset_key] = _bounded_int_query_value(
                query_params.get(offset_key),
                default=0,
                minimum=0,
                maximum=DEFAULT_READ_PROXY_OFFSET_CAP,
            )
    return query


def _bounded_text_query_value(
    value: str | list[str] | tuple[str, ...] | None,
    *,
    maximum_length: int,
) -> str | None:
    raw = _first_query_value(value)
    if raw in (None, ""):
        return None
    return str(raw)[:maximum_length]


def bounded_sse_proxy_query(query_params: dict[str, list[str]]) -> dict[str, str]:
    query: dict[str, str] = {}
    for key in sorted(SSE_TEXT_QUERY_KEYS):
        value = _bounded_text_query_value(
            query_params.get(key),
            maximum_length=DEFAULT_SSE_QUERY_TEXT_CAP,
        )
        if value:
            query[key] = value

    if "limit" in query_params:
        query["limit"] = _bounded_int_query_value(
            query_params.get("limit"),
            default=DEFAULT_READ_PROXY_LIMIT_CAP,
            minimum=1,
            maximum=DEFAULT_READ_PROXY_LIMIT_CAP,
        )
    if "from" in query_params:
        query["from"] = _bounded_int_query_value(
            query_params.get("from"),
            default=0,
            minimum=0,
            maximum=DEFAULT_READ_PROXY_OFFSET_CAP,
        )
    if "offset" in query_params:
        query["offset"] = _bounded_int_query_value(
            query_params.get("offset"),
            default=0,
            minimum=0,
            maximum=DEFAULT_READ_PROXY_OFFSET_CAP,
        )
    return query


def read_bounded_sse_line(upstream: Any) -> bytes:
    line = upstream.readline(MAX_SSE_LINE_BYTES + 1)
    if len(line) > MAX_SSE_LINE_BYTES:
        raise OSError(f"SSE upstream line exceeds {MAX_SSE_LINE_BYTES} byte limit")
    return line


def checked_sse_tail(tail: bytes, line: bytes, tokens: tuple[bytes, ...]) -> bytes:
    """Reject exact credential echoes, including matches crossing reads."""
    window = tail + line
    if any(token in window for token in tokens):
        raise OSError("SSE response suppressed")
    keep = max((len(token) for token in tokens), default=0)
    return window[-keep:] if keep else b""


def checked_event_seeds(
    signer: contract_console.SignerBinding, tails: tuple[bytes, ...], line: bytes,
) -> tuple[bytes, ...]:
    """Keep bounded history separately for each reading of the stream."""
    if not contract_console.protected_keys(signer):
        return tails
    decoded = _decode_output_escapes(line)
    # Compact before retaining history. Whitespace between Base64 digits
    # may span arbitrarily many physical lines.
    table = bytes.maketrans(b"-_", b"+/")
    views = (line, decoded, line.translate(table, b" \t\n\v\f\r"),
             decoded.translate(table, b" \t\n\v\f\r"))
    windows = tuple(tail + view for tail, view in zip(tails[:4], views, strict=True))
    for window in dict.fromkeys(windows):
        contract_console.require_seed_free(signer, window)
    # A fresh decoder may start inside an escape on an earlier line.
    # Subsequent complete lines append exactly their normal compact view.
    # A crossing frame uses at most 44 compact bytes on either side.
    packed = views[3]
    restarts = event_restart_tails(line)
    for tail in tails[4:]:
        if packed:
            contract_console.require_seed_free(signer, tail + packed[:44])
        if len(packed) < 44:
            restarts.add((tail + packed)[-44:])
    if len(restarts) > 1024:
        raise ValueError("too many event stream continuations")
    extra = tuple(t for t in restarts if not windows[3].endswith(t))
    return tuple(window[-256:] for window in windows) + extra


def open_event_stream(
    torii_url: str, upstream_path: str, query: dict[str, str],
    signer: contract_console.SignerBinding,
) -> Any:
    if upstream_path not in ("/v1/events/sse", "/v1/contracts/events/sse"):
        raise ValueError("invalid SSE path")
    authenticated = signer.basic_auth is not None
    origin = contract_console.url_origin(torii_url, require_https=authenticated, require_root=True)
    target = f"{torii_url.rstrip('/')}{upstream_path}"
    if contract_console.url_origin(target, require_https=authenticated) != origin:
        raise ValueError("invalid SSE origin")
    if query:
        target += "?" + urllib.parse.urlencode(query)
    contract_console.require_seed_free(signer, target.encode("utf-8"))
    contract_console.require_seed_free(signer, urllib.parse.unquote_to_bytes(target))
    contract_console.require_seed_free(signer, urllib.parse.unquote_to_bytes(target.replace("+", " ")))
    contract_console.require_seed_free(signer, b"text/event-stream")
    for login in contract_console.protected_logins(signer):
        contract_console.require_basic_request_free(login, target, "text/event-stream")
    request = urllib.request.Request(target, headers={"Accept": "text/event-stream"}, method="GET")
    if signer.basic_auth is not None:
        if not signer.torii_url or contract_console.url_origin(
            signer.torii_url, require_https=True, require_root=True
        ) != origin:
            raise ValueError("SSE credential origin mismatch")
        login, password = signer.basic_auth
        contract_console.require_seed_free(signer, f"{login}:{password}".encode("utf-8"))
        token = base64.b64encode(f"{login}:{password}".encode("utf-8")).decode("ascii")
        request.add_unredirected_header("Authorization", f"Basic {token}")
    opener = urllib.request.build_opener(contract_console.NoRedirectHandler())
    try:
        return opener.open(request, timeout=300)
    except urllib.error.HTTPError as exc:
        exc.close()
        raise


class FastThreadingHTTPServer(ThreadingHTTPServer):
    def server_bind(self) -> None:
        socketserver.TCPServer.server_bind(self)
        host, port = self.server_address[:2]
        self.server_name = str(host)
        self.server_port = port


class TraderUiState:
    def __init__(self, repo_root: Path, signers: dict[str, contract_console.SignerBinding]) -> None:
        self.repo_root = repo_root
        self.ui_root = repo_root / "ui" / "trader"
        self.contract_console_state = contract_console.ContractConsoleState(repo_root, signers)

    @property
    def signers(self) -> dict[str, contract_console.SignerBinding]:
        return self.contract_console_state.signers

    def list_environments(self) -> list[str]:
        return self.contract_console_state.list_environments()

    def load_environment(self, environment: str) -> dict[str, Any]:
        loaded = self.contract_console_state.load_environment(environment)
        preferred_contract = next(
            (
                contract
                for contract in loaded.get("contracts") or []
                if contract.get("contract_key") == DEFAULT_ROUTER_CONTRACT_KEY
            ),
            None,
        )
        loaded["preferred_contract_key"] = DEFAULT_ROUTER_CONTRACT_KEY
        loaded["preferred_contract"] = preferred_contract
        return loaded

    def load_catalog(self) -> dict[str, Any]:
        return {
            "generated_at": contract_console.utc_timestamp(),
            "repo_name": self.repo_root.name,
            "repo_root": self.repo_root.name,
            "preferred_contract_key": DEFAULT_ROUTER_CONTRACT_KEY,
            "environments": [self.load_environment(name) for name in self.list_environments()],
        }

    def resolve_environment(
        self, environment: str
    ) -> tuple[dict[str, Any], contract_console.SignerBinding]:
        loaded = self.load_environment(environment)
        signer = self.contract_console_state.signers.get(environment) or contract_console.SignerBinding(
            environment=environment,
            config_path=None,
            authority=None,
            torii_url=None,
            network_id=None,
            private_key=None,
            public_key=None,
            basic_auth=None,
            warnings=[],
            source="none",
        )
        return loaded, contract_console.with_profile_guards(signer, self.contract_console_state.signers)


class TraderUiHandler(BaseHTTPRequestHandler):
    server_version = "SoraSwapTraderUi/0.1"

    def parse_request(self) -> bool:
        if not super().parse_request():
            return False
        if not contract_console.local_request_allowed(self):
            contract_console.send_browser_error(self, HTTPStatus.FORBIDDEN)
            return False
        return True

    def send_error(self, code: int, message: str | None = None, explain: str | None = None) -> None:
        contract_console.send_browser_error(self, code)

    @property
    def state(self) -> TraderUiState:
        return self.server.state  # type: ignore[attr-defined]

    def log_message(self, fmt: str, *args: Any) -> None:
        line = f"[trader-ui] {self.address_string()} - {contract_console.redact_access_log_message(fmt % args)}\n"
        contract_console.emit_access_log(self.state.contract_console_state.signers, line)

    def resolve_proxy_environment(
        self, environment: str
    ) -> tuple[dict[str, Any], contract_console.SignerBinding, str]:
        if not environment:
            raise ValueError("environment is required")
        env_record, signer = self.state.resolve_environment(environment)
        torii_url = contract_console.normalize_torii_url(env_record.get("torii_url"))
        if not torii_url:
            raise ValueError(f"no Torii URL is known for environment {environment}")
        return env_record, signer, torii_url

    def require_mutations_allowed(self, env_record: dict[str, Any]) -> None:
        policy = env_record.get("mutation_policy") or {}
        if bool(policy.get("allowed")):
            return
        reason = str(policy.get("reason") or "").strip()
        if not reason:
            reason = (
                f"signed mutations are disabled for environment {env_record.get('name') or 'unknown'}"
            )
        raise PermissionError(reason)

    def execute_upstream_request(
        self,
        *,
        environment: str,
        signer: contract_console.SignerBinding,
        torii_url: str,
        mode: str,
        path: str,
        query: dict[str, Any] | None = None,
        request_payload: dict[str, Any] | None = None,
        timeout: int = 30,
    ) -> dict[str, Any]:
        try:
            upstream_status, response_text, upstream_content_type = contract_console.proxy_torii_request(
                torii_url=torii_url,
                path=path,
                method="GET" if request_payload is None else "POST",
                payload=request_payload,
                query=query,
                basic_auth=signer.basic_auth,
                timeout=timeout,
                canonical_signer=signer,
                environment=environment,
            )
        except (OSError, ValueError, HTTPException):
            raise ConnectionError("Torii request failed.") from None

        return contract_console.build_proxy_result(
            environment=environment,
            torii_url=torii_url,
            signer=signer,
            mode=mode,
            path=path,
            query=query,
            request_payload=request_payload,
            upstream_status=upstream_status,
            upstream_content_type=upstream_content_type,
            response_text=response_text,
        )

    def handle_torii_read_proxy(self, parsed: urllib.parse.ParseResult, upstream_path: str) -> None:
        try:
            query_params = contract_console.parse_bounded_query(parsed.query)
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        request_query = bounded_read_proxy_query(upstream_path, query_params)
        try:
            payload = self.execute_upstream_request(
                environment=environment,
                signer=signer,
                torii_url=torii_url,
                mode="read",
                path=upstream_path,
                query=request_query,
                request_payload=None,
            )
        except ConnectionError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        contract_console.json_response(self, HTTPStatus.OK, payload)

    # The height of the last committed block, read from Torii `/status/blocks`. The cockpit
    # uses it for actions whose arguments name a slot, such as a TWAMM start slot.
    def handle_chain_height(self, parsed: urllib.parse.ParseResult) -> None:
        try:
            query_params = contract_console.parse_bounded_query(parsed.query)
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            payload = self.execute_upstream_request(
                environment=environment,
                signer=signer,
                torii_url=torii_url,
                mode="read",
                path="/status/blocks",
                query={},
                request_payload=None,
            )
        except ConnectionError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        if payload["ok"]:
            height = payload.get("response_json")
            if isinstance(height, bool) or not isinstance(height, int) or height < 1:
                payload["ok"] = False
                payload["error_code"] = "invalid_upstream_block_height"
                payload["error"] = "/status/blocks must return a positive integer height"
                contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, payload)
                return
            payload["block_height"] = height
        contract_console.json_response(self, HTTPStatus.OK, payload)

    def handle_torii_events_sse(
        self, parsed: urllib.parse.ParseResult, upstream_path: str = "/v1/events/sse"
    ) -> None:
        try:
            query_params = contract_console.parse_bounded_query(parsed.query)
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            logins = contract_console.protected_logins(signer)
            tokens = tuple(
                token.encode("utf-8")
                for login in logins
                for token in contract_console._response_credential_tokens(login, None)
            )
            upstream = open_event_stream(torii_url, upstream_path, bounded_sse_proxy_query(query_params), signer)
        except (OSError, ValueError, HTTPException):
            contract_console.json_response(
                self,
                HTTPStatus.BAD_GATEWAY,
                {"ok": False, "error": "SSE upstream unavailable"},
            )
            return

        try:
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Connection", "close")
            contract_console.send_browser_security_headers(self)
            self.end_headers()

            tail = decoded_tail = b""
            seed_tails = (b"",) * 4
            while True:
                line = read_bounded_sse_line(upstream)
                if not line:
                    break
                tail = checked_sse_tail(tail, line, tokens)
                if tokens:
                    decoded_tail = checked_sse_tail(decoded_tail, _decode_output_escapes(line), tokens)
                seed_tails = checked_event_seeds(signer, seed_tails, line)
                for login in logins:
                    contract_console.require_basic_free(login, line)
                if self.wfile.write(line) != len(line):
                    break
                self.wfile.flush()
                # A physical LF cannot be part of an escape. Only EOF can
                # produce a shorter final line without this boundary.
                if not line.endswith(b"\n"):
                    break
        except (OSError, ValueError, HTTPException):
            return
        finally:
            upstream.close()

    def handle_pipeline_transaction_status(self, parsed: urllib.parse.ParseResult) -> None:
        try:
            query_params = contract_console.parse_bounded_query(parsed.query)
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()
        request_query, query_error = contract_console.bounded_status_proxy_query(query_params)
        if query_error:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": query_error})
            return

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            payload = self.execute_upstream_request(
                environment=environment,
                signer=signer,
                torii_url=torii_url,
                mode="status",
                path="/v1/pipeline/transactions/status",
                query=request_query,
                request_payload=None,
            )
        except ConnectionError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        if payload["upstream_status"] == 404 and "status_kind" not in payload:
            payload["status_kind"] = "NotFound"
            payload["status_scope"] = request_query["scope"]
        elif payload["upstream_status"] == 200:
            try:
                typed_status = contract_console.validate_pipeline_status_response(
                    payload.get("response_json"),
                    expected_hash=request_query["hash"],
                    expected_scope=request_query["scope"],
                )
            except ValueError as exc:
                payload["ok"] = False
                payload["error_code"] = "invalid_upstream_status_payload"
                payload["error"] = str(exc)
                contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, payload)
                return
            payload["status_kind"] = typed_status["kind"]
            payload["status_scope"] = typed_status["scope"]
            payload["status_resolved_from"] = typed_status["resolved_from"]
            if typed_status["block_height"] is not None:
                payload["status_block_height"] = typed_status["block_height"]
        contract_console.json_response(self, HTTPStatus.OK, payload)

    def serve_static(self, request_path: str) -> None:
        candidate = request_path or "/"
        if candidate == "/":
            candidate = "/index.html"

        relative_path = candidate.lstrip("/")
        resolved = (self.state.ui_root / relative_path).resolve()
        try:
            resolved.relative_to(self.state.ui_root.resolve())
        except ValueError:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "file not found"})
            return

        if not resolved.exists() or not resolved.is_file():
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "file not found"})
            return

        content = resolved.read_bytes()
        content_type, _ = mimetypes.guess_type(str(resolved))
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", f"{content_type or 'application/octet-stream'}")
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", "no-store")
        contract_console.send_browser_security_headers(self)
        self.end_headers()
        self.wfile.write(content)

    def do_GET(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/api/catalog":
            contract_console.json_response(self, HTTPStatus.OK, self.state.load_catalog())
            return
        if parsed.path.startswith("/api/assets/definitions/"):
            selector, selector_error = contract_console.normalize_asset_definition_selector(
                parsed.path.removeprefix("/api/assets/definitions/")
            )
            if selector_error:
                contract_console.json_response(
                    self,
                    HTTPStatus.BAD_REQUEST,
                    {"ok": False, "error": selector_error},
                )
                return
            encoded_selector = urllib.parse.quote(selector or "", safe="")
            self.handle_torii_read_proxy(
                parsed,
                f"/v1/assets/definitions/{encoded_selector}",
            )
            return
        if parsed.path == "/api/contracts/activity":
            self.handle_torii_read_proxy(parsed, "/v1/contracts/activity")
            return
        if parsed.path == "/api/contracts/events":
            self.handle_torii_read_proxy(parsed, "/v1/contracts/events")
            return
        if parsed.path == "/api/contracts/rollups/swaps/fills":
            self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/swaps/fills")
            return
        if parsed.path == "/api/contracts/rollups/swaps/candles":
            self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/swaps/candles")
            return
        if parsed.path == "/api/contracts/rollups/trader/activity":
            self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/trader/activity")
            return
        if parsed.path == "/api/contracts/rollups/trader/account":
            self.handle_torii_read_proxy(parsed, "/v1/contracts/rollups/trader/account")
            return
        if parsed.path == "/api/events/sse":
            self.handle_torii_events_sse(parsed)
            return
        if parsed.path == "/api/contracts/events/sse":
            self.handle_torii_events_sse(parsed, "/v1/contracts/events/sse")
            return
        if parsed.path == "/api/pipeline/transactions/status":
            self.handle_pipeline_transaction_status(parsed)
            return
        if parsed.path == "/api/status/blocks":
            self.handle_chain_height(parsed)
            return
        self.serve_static(parsed.path)

    def handle_launchpad_allocation(self, body: dict[str, Any]) -> None:
        """Look up one signer's allocation without exposing an arbitrary state proxy."""
        try:
            if set(body) != {"environment", "authority", "contract_address", "allocation"}:
                raise LaunchpadReadError("Expected environment, authority, contract_address and allocation.")
            environment, authority = body["environment"], body["authority"]
            if not isinstance(environment, str) or not isinstance(authority, str):
                raise LaunchpadReadError("Expected a named environment and signing account.")
            record, signer, torii_url = self.resolve_proxy_environment(environment)
            contract_console.require_bound_request_signer(signer, authority=authority, environment=environment)
            factories = [item["contract_address"] for item in record["contracts"]
                         if item["contract_key"] == LAUNCHPAD_CONTRACT_KEY]
            address = body["contract_address"]
            if not isinstance(address, str) or not address or factories != [address]:
                raise LaunchpadReadError("Select the deployed Launchpad sale factory for this environment.")
            allocation = launchpad_name(body["allocation"])
            allocation_key = json.dumps(allocation, ensure_ascii=False)

            def read(paths: list[str]) -> dict[str, str]:
                result = self.execute_upstream_request(
                    environment=environment, signer=signer, torii_url=torii_url, mode="read",
                    path="/v1/contracts/state",
                    query={"contract_address": address, "paths": ",".join(paths),
                           "include_value": "false", "decode": "json"},
                    timeout=10,
                )
                values = decode_launchpad_record(result, address, paths)
                if values["AllocationBuyer"] != authority:
                    raise LaunchpadReadError("This allocation does not belong to the signing account.")
                return values

            # Discover the sale, then read both records in one request. Never
            # combine a payment from one allocation with another sale's terms.
            paths = [f"{field}/json-{allocation_key}" for field in ALLOCATION_FIELDS]
            sale = launchpad_name(read(paths[:2])["AllocationSale"])
            sale_key = json.dumps(sale, ensure_ascii=False)
            values = read(paths + [f"{field}/json-{sale_key}" for field in SALE_PAYOUT_FIELDS])
            if values["AllocationSale"] != sale:
                raise LaunchpadReadError("The allocation's sale changed. Review it again.")
            if (values["Successful"] == "1") != ("SeedDeadlineSlot" in values):
                raise LaunchpadReadError("Could not verify the sale's seeding deadline.")
        except KeyError:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "Unknown environment."})
            return
        except LaunchpadReadError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        except ValueError:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Invalid Launchpad request."})
            return
        except ConnectionError:
            contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": "Launchpad state unavailable."})
            return
        contract_console.json_response(self, HTTPStatus.OK, {
            "ok": True, "environment": environment, "contract_address": address,
            "allocation": allocation, "state": values,
        })

    def do_POST(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path not in {"/api/view", "/api/view/batch", "/api/call", "/api/launchpad/allocation"}:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "unknown API path"})
            return

        try:
            body = contract_console.parse_request_body(self)
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        sensitive_key_error = contract_console.explicit_sensitive_key_error(body)
        if sensitive_key_error:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": sensitive_key_error})
            return

        if parsed.path == "/api/launchpad/allocation":
            self.handle_launchpad_allocation(body)
            return
        environment = body.get("environment", "")
        if parsed.path == "/api/view/batch":
            try:
                env_record, signer, torii_url = self.resolve_proxy_environment(environment)
            except KeyError as exc:
                contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
                return
            except ValueError as exc:
                contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            authority = body.get("authority", signer.authority)
            items = body.get("items")
            if not environment or not authority or not isinstance(items, list) or not items:
                contract_console.json_response(
                    self,
                    HTTPStatus.BAD_REQUEST,
                    {
                        "ok": False,
                        "error": "environment, authority, and a non-empty items list are required",
                    },
                )
                return
            try:
                contract_console.require_bound_request_signer(
                    signer,
                    authority=authority,
                    environment=environment,
                )
            except ValueError as exc:
                contract_console.json_response(
                    self,
                    HTTPStatus.BAD_REQUEST,
                    {"ok": False, "error": str(exc)},
                )
                return

            try:
                for index, item in enumerate(items):
                    if not isinstance(item, dict):
                        raise ValueError(f"items[{index}] must be a JSON object")
                    contract_console.validate_manifest_numeric_arguments(
                        env_record,
                        contract_address=str(item.get("contract_address") or "").strip(),
                        entrypoint_name=str(item.get("entrypoint") or "").strip(),
                        payload=item.get("payload"),
                        context=f"items[{index}].payload",
                    )
            except ValueError as exc:
                contract_console.json_response(
                    self,
                    HTTPStatus.BAD_REQUEST,
                    {"ok": False, "error": str(exc)},
                )
                return

            request_payload: dict[str, Any] = {
                "authority": authority,
                "items": items,
            }
            if "gas_limit" in body and body["gas_limit"] not in (None, ""):
                try:
                    request_payload["gas_limit"] = contract_console.normalize_browser_gas_limit(
                        body["gas_limit"]
                    )
                except ValueError as exc:
                    contract_console.json_response(
                        self,
                        HTTPStatus.BAD_REQUEST,
                        {"ok": False, "error": str(exc)},
                    )
                    return

            try:
                payload = self.execute_upstream_request(
                    environment=environment,
                    signer=signer,
                    torii_url=torii_url,
                    mode="view_batch",
                    path="/v1/contracts/view/batch",
                    request_payload=request_payload,
                )
            except ConnectionError as exc:
                contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
                return

            contract_console.json_response(self, HTTPStatus.OK, payload)
            return

        contract_address = str(body.get("contract_address") or "").strip()
        entrypoint = str(body.get("entrypoint") or "").strip()
        if not environment or not contract_address or not entrypoint:
            contract_console.json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": "environment, contract_address, and entrypoint are required"},
            )
            return

        try:
            env_record, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            contract_console.json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        authority = body.get("authority", signer.authority)
        if not authority:
            contract_console.json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {
                    "ok": False,
                    "error": (
                        "no authority available for this request; pass one in the UI or start the trader with "
                        "--authority ENV=I105..."
                    ),
                },
            )
            return
        try:
            contract_console.require_bound_request_signer(
                signer,
                authority=authority,
                environment=environment,
            )
        except ValueError as exc:
            contract_console.json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": str(exc)},
            )
            return

        estimate_gas = parsed.path == "/api/call" and body.get("gas_limit") == "auto"
        try:
            gas_limit = DEFAULT_GAS_LIMIT if estimate_gas else contract_console.normalize_browser_gas_limit(body.get("gas_limit"))
        except ValueError as exc:
            contract_console.json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": str(exc)},
            )
            return

        try:
            contract_console.validate_manifest_numeric_arguments(
                env_record,
                contract_address=contract_address,
                entrypoint_name=entrypoint,
                payload=body.get("payload"),
            )
        except ValueError as exc:
            contract_console.json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": str(exc)},
            )
            return

        request_payload: dict[str, Any] = {
            "authority": authority,
            "contract_address": contract_address,
            "entrypoint": entrypoint,
        }
        if "payload" in body and body["payload"] is not None:
            request_payload["payload"] = body["payload"]

        mode = "view"
        if parsed.path == "/api/call":
            try:
                self.require_mutations_allowed(env_record)
            except PermissionError as exc:
                contract_console.json_response(self, HTTPStatus.FORBIDDEN, {"ok": False, "error": str(exc)})
                return
            request_payload["fee_payment"] = contract_console.authority_fee_payment_intent(gas_limit)
            try:
                payload = contract_console.execute_detached_contract_call(
                    self.execute_upstream_request,
                    repo_root=self.state.repo_root,
                    estimate_gas=estimate_gas,
                    environment=environment,
                    signer=signer,
                    torii_url=torii_url,
                    request_payload=request_payload,
                    timeout=45,
                )
            except ConnectionError as exc:
                contract_console.json_response(
                    self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)}
                )
                return
            contract_console.json_response(
                self,
                HTTPStatus.OK if payload.get("ok") else HTTPStatus.BAD_GATEWAY,
                payload,
            )
            return

        request_payload["gas_limit"] = gas_limit

        try:
            payload = self.execute_upstream_request(
                environment=environment,
                signer=signer,
                torii_url=torii_url,
                mode=mode,
                path="/v1/contracts/view",
                request_payload=request_payload,
                timeout=45 if mode == "call" else 30,
            )
        except ConnectionError as exc:
            contract_console.json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        contract_console.json_response(self, HTTPStatus.OK, payload)


def build_argument_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Serve the SoraSwap trader cockpit.")
    parser.add_argument("--host", default="127.0.0.1", help="Bind host. Default: 127.0.0.1")
    parser.add_argument("--port", type=contract_console.parse_tcp_port_arg, default=4274, help="Bind port. Default: 4274")
    parser.add_argument(
        "--signer",
        action="append",
        default=[],
        metavar="ENV=PATH",
        help="Bind a signer config to an environment for signed router swaps.",
    )
    parser.add_argument(
        "--authority",
        action="append",
        default=[],
        metavar="ENV=I105...",
        help="Set a default authority for an environment.",
    )
    parser.add_argument(
        "--no-auto-signers",
        action="store_true",
        help="Disable auto-discovery of default signer configs.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_argument_parser()
    args = parser.parse_args(argv)

    try:
        signer_assignments = contract_console.parse_assignment(args.signer, "--signer")
        authority_assignments = contract_console.parse_assignment(args.authority, "--authority")
    except ValueError as exc:
        parser.error(str(exc))
        return 2

    signers = contract_console.build_signer_bindings(
        REPO_ROOT,
        signer_assignments,
        authority_assignments,
        auto_discover=not args.no_auto_signers,
    )
    state = TraderUiState(REPO_ROOT, signers)
    evidence_issues = contract_console.mutation_enabled_public_deployment_evidence_issues(
        state.contract_console_state
    )
    if evidence_issues:
        print(
            "refusing to start mutation-enabled public trader cockpit with stale deployment evidence:",
            file=sys.stderr,
        )
        for issue in evidence_issues:
            contract_console.print_startup(signers, f"  - {issue}", error=True)
        print(
            "Unset the public mutation consent flag for read-only use, or refresh the public evidence.",
            file=sys.stderr,
        )
        return 1

    server = FastThreadingHTTPServer((args.host, args.port), TraderUiHandler)
    server.state = state  # type: ignore[attr-defined]

    contract_console.print_startup(signers, f"SoraSwap trader cockpit listening on http://{args.host}:{args.port}")
    for environment in state.list_environments():
        env_record = state.load_environment(environment)
        signer = env_record["signer"]
        preferred_contract = env_record.get("preferred_contract")
        contract_console.print_startup(
            signers,
            f"  - {environment}: router={'yes' if preferred_contract else 'no'}, "
            f"torii={env_record.get('torii_url') or 'unconfigured'}, "
            f"signer={'yes' if signer.get('configured') else 'no'} "
            f"({signer.get('source', 'none')}), "
            f"call-enabled={'yes' if signer.get('call_enabled') else 'no'}"
        )
        for warning in signer.get("warnings") or []:
            contract_console.print_startup(signers, f"      warning: {warning}")

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nstopping trader cockpit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
