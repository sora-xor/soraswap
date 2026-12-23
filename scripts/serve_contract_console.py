#!/usr/bin/env python3
"""Serve a lightweight browser console for deployed SoraSwap contracts."""

from __future__ import annotations

import argparse
import base64
import dataclasses
import hashlib
import json
import mimetypes
import os
import re
import shutil
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation
from functools import lru_cache
from http import HTTPStatus
from http.client import HTTPException
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

import tomllib

SCRIPT_ROOT = Path(__file__).resolve().parent
if str(SCRIPT_ROOT) not in sys.path:
    sys.path.insert(0, str(SCRIPT_ROOT))

from contract_toolchain import load_project
from native_authorization import is_public_authorization, manifest_policies
from normalize_contract_view_response import ContractViewNormalizationError, canonical_numeric_text
from secure_client_config import (
    ConfigError,
    _decode_output_escapes,
    assert_output_has_no_credentials,
    public_key_role_ok,
    resolve_account_discriminant,
    resolve_network_id,
)
from iroha_i105 import authority_matches
from iroha_canonical_request_auth import (
    CANONICAL_ACCOUNT_AUTH_HEADERS,
    build_account_request_headers,
    canonical_account_request_message,
    canonical_ed25519_account_header,
    canonical_network_id_bytes,
    canonical_request_query,
    raw_ed25519_public_key_hex,
    sign_ed25519_message,
    verify_ed25519_signature_b64,
)


REPO_ROOT = Path(__file__).resolve().parent.parent
DEPLOYMENTS_ROOT = REPO_ROOT / "deployments"
UI_ROOT = REPO_ROOT / "ui" / "contract_console"
DEFAULT_GAS_LIMIT = 1500000
MAX_BROWSER_GAS_LIMIT = 50_000_000
BROWSER_CALL_TTL_MS = 900_000
DEFAULT_NETWORK_PREFIX = "753"
TESTNET_NETWORK_PREFIX = "369"
TAIRA_CHAIN_ID = "fc56984b-2be7-431d-840e-21514d1883f0"
TAIRA_NETWORK_ID = "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"
TAIRA_NETWORK_PREFIX = 369
BRIDGE_CONTRACT_KEY = "bridge.sccp_bridge"
PUBLIC_MUTATION_ENVIRONMENTS = {"testnet", "production"}
MAX_REQUEST_BODY_BYTES = 1_048_576
MAX_UPSTREAM_RESPONSE_BYTES = 10_485_760
MAX_BROWSER_JSON_DEPTH = 64
MAX_BROWSER_QUERY_STRING_CHARS = 4096
MAX_BROWSER_QUERY_FIELDS = 32
HASH_HEX_CHARS = 64
MAX_ASSET_DEFINITION_SELECTOR_CHARS = 512
DEFAULT_UPSTREAM_TIMEOUT_SECONDS = 60
ACCESS_LOG_QUERY_VALUE_CHARS = 256
READ_PROXY_LIMITS = {
    "/v1/sccp/messages/recent": {"default": 25, "cap": 50},
    "/v1/explorer/transactions": {"default": 10, "cap": 100},
}
READ_PROXY_ALLOWED_QUERY_KEYS = {
    "/v1/sccp/capabilities": set(),
    "/v1/sccp/registry": set(),
    "/v1/sccp/messages/recent": {"limit", "before", "direction", "network"},
    "/v1/explorer/transactions": {"limit", "cursor"},
}
PIPELINE_STATUS_KINDS = {"Queued", "Approved", "Committed", "Applied", "Rejected", "Expired"}
PIPELINE_STATUS_SCOPES = {"local", "global"}
PIPELINE_STATUS_SOURCES = {"cache", "queue", "state"}
CONTRACT_CALL_RESPONSE_FIELDS = {
    "ok",
    "submitted",
    "dataspace",
    "contract_address",
    "code_hash_hex",
    "abi_hash_hex",
    "creation_time_ms",
    "transaction_ttl_ms",
    "tx_hash_hex",
    "pipeline_status",
    "entrypoint_hash_hex",
    "transaction_payload_b64",
    "signing_message_b64",
    "entrypoint",
    "operation_receipt",
}
CONTRACT_CALL_RECEIPT_FIELDS = {
    "operation_kind",
    "status",
    "transport",
    "dataspace",
    "contract_alias",
    "contract_address",
    "code_hash_hex",
    "abi_hash_hex",
    "tx_hash_hex",
    "entrypoint",
    "entrypoint_hash_hex",
    "gas_limit",
    "gas_used",
    "fee_payment",
    "payload_digest_hex",
}
CURRENT_DEPLOY_STRATEGY = "soraswap_contract_deploy"
DEPLOYMENT_DATASPACE_ALIAS = "universal"
DEPLOYMENT_DATASPACE_ID = "0"
CHAIN_FINGERPRINT_FIELDS = frozenset({"torii_url", "chain", "block_1_hash"})
DEPLOYMENT_RECORD_FIELDS = frozenset(
    {
        "contract_key",
        "generated_at",
        "environment",
        "contract_source",
        "contract_alias",
        "dataspace_alias",
        "dataspace_id",
        "contract_address",
        "deploy_nonce",
        "code_hash_hex",
        "abi_hash_hex",
        "deploy_strategy",
        "chain_fingerprint",
        "response",
    }
)
CONTRACTS_SNAPSHOT_FIELDS = frozenset(
    {"generated_at", "environment", "status", "chain_fingerprint", "contracts"}
)
CONTRACT_DEPLOY_RESPONSE_FIELDS = frozenset({"preflight", "receipt", "journal"})
CONTRACT_DEPLOY_IDENTITY_FIELDS = frozenset({
    "network_id", "chain_id", "chain_discriminant", "authority", "contract_alias",
    "contract_address", "dataspace_id", "code_hash", "abi_hash",
})
CONTRACT_DEPLOY_PREFLIGHT_FIELDS = CONTRACT_DEPLOY_IDENTITY_FIELDS | {
    "authorization", "deploy_nonce", "previous_contract_address", "observed_block_height",
    "observed_block_hash", "fee_quotes", "transaction_hashes",
}
CONTRACT_DEPLOY_RECEIPT_FIELDS = CONTRACT_DEPLOY_IDENTITY_FIELDS | {
    "version", "contract_subject_account", "commit", "stages", "readback_block_height",
    "readback_block_hash", "stored_artifact_matches",
}
CANONICAL_BASE64_RE = re.compile(r"^[A-Za-z0-9+/]+={0,2}$")
LOWER_NONZERO_HASH_RE = re.compile(r"^[0-9a-f]{64}$")
CANONICAL_HASH_LITERAL_RE = re.compile(r"^hash:([0-9A-F]{64})#([0-9A-F]{4})$")
CANONICAL_DECIMAL_STRING_RE = re.compile(r"^(0|[1-9][0-9]*)$")
CANONICAL_QUANTITY_RE = re.compile(r"^(0|[1-9][0-9]*)(?:\.([0-9]*[1-9]))?$")
MANIFEST_NUMERIC_TYPES = frozenset({"int", "quantity", "decimal"})
FEE_CHARGE_KIND_ORDER = {"nexus": 0, "pipeline_gas": 1}
CANONICAL_ACCOUNT_AUTH_PATHS = frozenset(
    {
        "/v1/contracts/view",
        "/v1/contracts/view/batch",
        "/v1/contracts/call/simulate",
        "/v1/contracts/call",
    }
)
PLACEHOLDER_EXACT_VALUES = {"none", "null", "n/a", "na", "example"}
PLACEHOLDER_TOKEN_RE = re.compile(
    r"change[_ -]?me|changeme|replace[_ -]?me|replaceme|todo|tbd|placeholder", re.IGNORECASE
)
RESERVED_PUBLIC_HOST_SUFFIXES = (".example", ".invalid", ".test", ".localhost")
RESERVED_PUBLIC_HOSTS = {"127.0.0.1", "::1", "localhost", "example.com", "example.org", "example.net"}
RESERVED_PUBLIC_HOST_TRAILING_SUFFIXES = (".example.com", ".example.org", ".example.net")
SIMPLE_PROXY_IDENTIFIER_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]*$")
LOCAL_RUNTIME_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9:/])(?P<path>(?:/private)?/var/folders/[^\s\",}\]]+|(?:/private)?/tmp/[^\s\",}\]]+)"
)
LOCAL_USER_PATH_RE = re.compile(r"(?<![A-Za-z0-9:/])(?P<path>/(?:Users|home)/[^\s\",}\]]+)")
LOCAL_DIAGNOSTIC_PATH_RE = re.compile(
    r"(?:file://(?:localhost)?/(?:Users/|private/var/folders/|var/folders/|private/tmp/|tmp/))"
    r"|(?:file:/(?:Users/|private/var/folders/|var/folders/|private/tmp/|tmp/))"
    r"|(?:(?<![A-Za-z0-9:/])(?:/Users/|/private/var/folders/|/var/folders/|/private/tmp/|/tmp/))"
)
BROWSER_SECURITY_HEADERS = {
    "Content-Security-Policy": (
        "default-src 'self'; "
        "base-uri 'none'; "
        "object-src 'none'; "
        "frame-ancestors 'none'; "
        "form-action 'self'; "
        "connect-src 'self'; "
        "img-src 'self' data:; "
        "script-src 'self'; "
        "style-src 'self'"
    ),
    "Cross-Origin-Opener-Policy": "same-origin",
    "Cross-Origin-Resource-Policy": "same-origin",
    "Permissions-Policy": "camera=(), geolocation=(), microphone=(), payment=(), usb=()",
    "Referrer-Policy": "no-referrer",
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
}


def utc_timestamp() -> str:
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def json_response(handler: BaseHTTPRequestHandler, status: int, payload: dict[str, Any]) -> None:
    encoded = json.dumps(payload, indent=2, sort_keys=False).encode("utf-8")
    try:
        for profile in handler.state.signers.values():
            require_json_seed_free(profile, encoded)
            for login in protected_logins(profile):
                require_json_basic_free(login, encoded)
    except (OSError, ValueError):
        # No partial JSON or diagnostic from the rejected body may be sent.
        status, encoded = HTTPStatus.BAD_GATEWAY, b""
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json; charset=utf-8")
    handler.send_header("Content-Length", str(len(encoded)))
    handler.send_header("Cache-Control", "no-store")
    send_browser_security_headers(handler)
    handler.end_headers()
    handler.wfile.write(encoded)


def send_browser_error(handler: BaseHTTPRequestHandler, code: int) -> None:
    """Keep rejected request text out of HTTP reason phrases and error pages."""
    handler.close_connection = True
    handler.send_response(code)
    handler.send_header("Connection", "close")
    handler.send_header("Content-Length", "0")
    handler.send_header("Cache-Control", "no-store")
    send_browser_security_headers(handler)
    handler.end_headers()


def send_browser_security_headers(handler: BaseHTTPRequestHandler) -> None:
    for header, value in BROWSER_SECURITY_HEADERS.items():
        handler.send_header(header, value)


def local_request_allowed(handler: BaseHTTPRequestHandler) -> bool:
    """Bind a request to this listener's own address before any dispatch.

    A DNS-rebound page reaches this socket with its own name in Host, and any
    other foreign page sends its own Origin on POST. Neither may read
    signer-bound data or have the local key sign a call. Signed calls also
    need a loopback connection because the servers do not authenticate users.
    """
    address, port = handler.connection.getsockname()[:2]
    loopback = address.startswith("127.")
    suffix = "" if port == 80 else f":{port}"
    authorities = [address + suffix, "localhost" + suffix] if loopback else [address + suffix]
    hosts = handler.headers.get_all("Host", [])
    if len(hosts) != 1 or hosts[0] not in authorities:
        return False
    origins = handler.headers.get_all("Origin", [])
    if origins and origins != ["http://" + hosts[0]]:
        return False
    return loopback or urllib.parse.urlparse(handler.path).path != "/api/call"


def normalize_torii_url(value: str | None) -> str | None:
    if not value:
        return None
    return value.rstrip("/")


def url_origin(value: str, *, require_https: bool = False, require_root: bool = False) -> str:
    if not value or any(char.isspace() for char in value) or "\\" in value:
        raise ValueError("Torii URL is invalid")
    try:
        parsed = urllib.parse.urlsplit(value)
        port = parsed.port
    except ValueError as exc:
        raise ValueError("Torii URL is invalid") from exc
    if parsed.scheme.lower() not in {"http", "https"} or not parsed.hostname:
        raise ValueError("Torii URL must be an absolute HTTP(S) URL")
    if require_https and parsed.scheme.lower() != "https":
        raise ValueError("Torii URL must use HTTPS")
    if parsed.username is not None or parsed.password is not None:
        raise ValueError("Torii URL must not contain userinfo")
    if parsed.query or parsed.fragment:
        raise ValueError("Torii URL must not contain a query or fragment")
    if require_root and parsed.path not in {"", "/"}:
        raise ValueError("Torii URL must identify the Torii root")
    host = parsed.hostname.lower().rstrip(".")
    host_literal = f"[{host}]" if ":" in host else host
    default_port = 443 if parsed.scheme.lower() == "https" else 80
    origin = f"{parsed.scheme.lower()}://{host_literal}"
    if port is not None and port != default_port:
        origin += f":{port}"
    return origin


def _file_identity(metadata: os.stat_result) -> tuple[int, ...]:
    return (
        metadata.st_dev,
        metadata.st_ino,
        metadata.st_uid,
        metadata.st_gid,
        stat.S_IFMT(metadata.st_mode),
        stat.S_IMODE(metadata.st_mode),
        metadata.st_nlink,
        metadata.st_size,
        metadata.st_mtime_ns,
        metadata.st_ctime_ns,
    )


def read_signer_config_secure(path: Path, environment: str, repo_root: Path) -> dict[str, Any]:
    production = environment == "production"
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    cloexec = getattr(os, "O_CLOEXEC", 0)
    read_flags = os.O_RDONLY | cloexec | nofollow
    dir_flags = os.O_RDONLY | cloexec | nofollow | getattr(os, "O_DIRECTORY", 0)
    resolved_path = path.expanduser()
    if not resolved_path.is_absolute():
        resolved_path = Path.cwd() / resolved_path

    try:
        if production:
            root_input = repo_root.absolute()
            root = repo_root.resolve()
            absolute = resolved_path.absolute()
            try:
                if os.path.commonpath([str(root_input), str(absolute)]) == str(root_input):
                    relative = os.path.relpath(absolute, root_input)
                elif os.path.commonpath([str(root), str(absolute)]) == str(root):
                    relative = os.path.relpath(absolute, root)
                else:
                    raise ValueError
            except ValueError as exc:
                raise ValueError("production signer config must be inside the repository") from exc
            components = Path(relative).parts
            if not components or any(component in {"", ".", ".."} for component in components):
                raise ValueError("production signer config path is invalid")
            relative_label = os.path.join(*components)
            # Select the executable here. A parent GIT_DIR or GIT_INDEX_FILE
            # must not redirect the production signer checks to a different index.
            git = shutil.which("git")
            if not git:
                raise ValueError("production signer config requires Git")
            repository_check = subprocess.run(
                [git, "-C", str(root), "rev-parse", "--is-inside-work-tree"],
                env={}, stdin=subprocess.DEVNULL, close_fds=True,
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                check=False, timeout=10,
            )
            if repository_check.returncode != 0 or repository_check.stdout != b"true\n":
                raise ValueError("production signer config requires a Git worktree")
            tracked_check = subprocess.run(
                [git, "--literal-pathspecs", "-C", str(root), "ls-files", "-z", "--", relative_label],
                env={}, stdin=subprocess.DEVNULL, close_fds=True,
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                check=False, timeout=10,
            )
            if tracked_check.returncode != 0 or tracked_check.stdout != b"":
                raise ValueError("production signer config must be untracked")
            # The literal index lookup above handles tracked files. Query
            # only the ignore rules here so a tracked glob match is irrelevant.
            ignored_check = subprocess.run(
                [git, "-C", str(root), "check-ignore", "--no-index", "-q", "--", relative_label],
                env={}, stdin=subprocess.DEVNULL, close_fds=True,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                check=False, timeout=10,
            )
            if ignored_check.returncode != 0:
                raise ValueError("production signer config must be ignored by Git")
            directory_fd = os.open(root, dir_flags)
            try:
                for component in components[:-1]:
                    next_fd = os.open(component, dir_flags, dir_fd=directory_fd)
                    os.close(directory_fd)
                    directory_fd = next_fd
                before = os.stat(components[-1], dir_fd=directory_fd, follow_symlinks=False)
                fd = os.open(components[-1], read_flags, dir_fd=directory_fd)
            finally:
                os.close(directory_fd)
        else:
            before = os.lstat(resolved_path)
            fd = os.open(resolved_path, read_flags)
    except ValueError:
        raise
    except OSError as exc:
        raise ValueError("signer config could not be opened securely") from exc

    if stat.S_ISLNK(before.st_mode) or not stat.S_ISREG(before.st_mode):
        os.close(fd)
        raise ValueError("signer config must be a non-symlink regular file")
    try:
        opened = os.fstat(fd)
        if _file_identity(before) != _file_identity(opened):
            raise ValueError("signer config changed while it was opened")
        if production and (
            stat.S_IMODE(opened.st_mode) != 0o600
            or opened.st_nlink != 1
            or opened.st_uid != os.geteuid()
        ):
            raise ValueError(
                "production signer config must have mode 0600, exactly one hard link, and be owned by the effective user"
            )
        with os.fdopen(fd, "rb", closefd=False) as handle:
            raw = handle.read(1_048_577)
        if len(raw) > 1_048_576:
            raise ValueError("signer config exceeds 1048576 bytes")
        after = os.fstat(fd)
        if _file_identity(opened) != _file_identity(after):
            raise ValueError("signer config changed while it was read")
    finally:
        os.close(fd)
    try:
        config = tomllib.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        # Parser exceptions may quote config contents in a startup traceback.
        raise ValueError("signer config is not valid UTF-8 TOML") from None
    if not isinstance(config, dict):
        raise ValueError("signer config root must be a TOML table")
    return config


def decode_canonical_base64(value: Any, field_name: str, *, maximum: int) -> bytes:
    if not isinstance(value, str) or not value or len(value) > 4 * ((maximum + 2) // 3):
        raise ValueError(f"{field_name} must be a non-empty canonical padded-base64 string")
    if not CANONICAL_BASE64_RE.fullmatch(value) or any(char.isspace() for char in value):
        raise ValueError(f"{field_name} must be a non-empty canonical padded-base64 string")
    try:
        decoded = base64.b64decode(value, validate=True)
    except (ValueError, base64.binascii.Error) as exc:
        raise ValueError(f"{field_name} must be a non-empty canonical padded-base64 string") from exc
    if not decoded or len(decoded) > maximum or base64.b64encode(decoded).decode("ascii") != value:
        raise ValueError(f"{field_name} must be a non-empty canonical padded-base64 string")
    return decoded


def iroha_transaction_signing_message(transaction_payload: bytes) -> bytes:
    digest = bytearray(hashlib.blake2b(transaction_payload, digest_size=32).digest())
    digest[-1] |= 1
    return bytes(digest)


def authority_fee_payment_intent(gas_limit: int) -> dict[str, Any]:
    """Return the sole first-release fee intent used by browser-backed mutations."""

    return {
        "payer": "authority",
        "value": {
            "charge_limits": [],
            "gas_limit": gas_limit,
        },
    }


def validate_authority_fee_payment_intent(
    value: Any,
    *,
    expected_gas_limit: int,
    context: str,
    allow_quoted_charge_limits: bool = False,
) -> dict[str, Any]:
    if not isinstance(value, dict) or set(value) != {"payer", "value"}:
        raise ValueError(f"{context} must contain only payer and value")
    if value.get("payer") != "authority":
        raise ValueError(f"{context}.payer must be authority")
    payment = value.get("value")
    if not isinstance(payment, dict) or set(payment) != {"charge_limits", "gas_limit"}:
        raise ValueError(f"{context}.value must contain only charge_limits and gas_limit")
    charge_limits = payment.get("charge_limits")
    if not isinstance(charge_limits, list) or len(charge_limits) > 2:
        raise ValueError(f"{context}.value.charge_limits must be a bounded array")
    if charge_limits and not allow_quoted_charge_limits:
        raise ValueError(f"{context}.value.charge_limits must be empty before fee quotation")
    previous_kind_order = -1
    for index, limit in enumerate(charge_limits):
        limit_context = f"{context}.value.charge_limits[{index}]"
        if not isinstance(limit, dict) or set(limit) != {
            "kind",
            "asset_definition_id",
            "max_amount",
        }:
            raise ValueError(
                f"{limit_context} must contain only kind, asset_definition_id, and max_amount"
            )
        tagged_kind = limit.get("kind")
        if not isinstance(tagged_kind, dict) or set(tagged_kind) != {"kind", "value"}:
            raise ValueError(f"{limit_context}.kind must be an exact tagged fee kind")
        kind = tagged_kind.get("kind")
        if kind not in FEE_CHARGE_KIND_ORDER or tagged_kind.get("value") is not None:
            raise ValueError(f"{limit_context}.kind must be nexus or pipeline_gas with null value")
        kind_order = FEE_CHARGE_KIND_ORDER[kind]
        if kind_order <= previous_kind_order:
            raise ValueError(
                f"{context}.value.charge_limits must be unique and ordered nexus before pipeline_gas"
            )
        previous_kind_order = kind_order
        asset_definition_id = limit.get("asset_definition_id")
        if (
            not isinstance(asset_definition_id, str)
            or not asset_definition_id
            or asset_definition_id != asset_definition_id.strip()
            or any(char.isspace() or ord(char) < 0x20 or ord(char) == 0x7F for char in asset_definition_id)
        ):
            raise ValueError(f"{limit_context}.asset_definition_id must be an exact non-empty ID")
        max_amount = limit.get("max_amount")
        quantity_match = CANONICAL_QUANTITY_RE.fullmatch(
            max_amount if isinstance(max_amount, str) else ""
        )
        if quantity_match is None:
            raise ValueError(f"{limit_context}.max_amount must be a positive canonical Quantity")
        integer, fraction = quantity_match.groups()
        fraction = fraction or ""
        digits = integer + fraction
        if (
            len(fraction) > 28
            or len(digits) > 154
            or int(digits) == 0
            or int(digits) > (1 << 511) - 1
        ):
            raise ValueError(f"{limit_context}.max_amount must be a positive canonical Quantity")
    gas_limit = payment.get("gas_limit")
    if (
        isinstance(gas_limit, bool)
        or not isinstance(gas_limit, int)
        or gas_limit != expected_gas_limit
    ):
        raise ValueError(f"{context}.value.gas_limit does not match the requested gas limit")
    return value


def sign_transaction_message_ed25519(private_key: str, public_key: str | None, message: bytes) -> str:
    if len(message) != 32:
        raise ValueError("signing message must be the exact 32-byte prepared transaction hash")
    return sign_ed25519_message(
        private_key,
        public_key,
        message,
        context="detached transaction signing",
    )


def validate_prepared_transaction(response_json: dict[str, Any], *, context: str) -> dict[str, Any]:
    transaction_payload_b64 = response_json.get("transaction_payload_b64")
    signing_message_b64 = response_json.get("signing_message_b64")
    transaction_payload = decode_canonical_base64(
        transaction_payload_b64,
        "transaction_payload_b64",
        maximum=16 * 1024 * 1024,
    )
    signing_message = decode_canonical_base64(
        signing_message_b64,
        "signing_message_b64",
        maximum=32,
    )
    if len(signing_message) != 32 or signing_message != iroha_transaction_signing_message(
        transaction_payload
    ):
        raise ValueError(
            f"{context} signing message does not match the exact canonical transaction payload"
        )
    return {
        "transaction_payload_b64": transaction_payload_b64,
        "signing_message": signing_message,
        "signing_message_b64": signing_message_b64,
    }


def _required_lower_hash(value: Any, field_name: str) -> str:
    if (
        not isinstance(value, str)
        or LOWER_NONZERO_HASH_RE.fullmatch(value) is None
        or set(value) == {"0"}
    ):
        raise ValueError(f"{field_name} must be a nonzero lowercase 32-byte hash")
    return value


def validate_contract_call_response(
    response_json: Any,
    *,
    expected_request: dict[str, Any],
    submitted: bool,
    expected_preparation: dict[str, Any] | None = None,
) -> dict[str, Any]:
    context = "contract call submission" if submitted else "contract call preparation"
    if not isinstance(response_json, dict):
        raise ValueError(f"{context} response must be a JSON object")
    if set(response_json) != CONTRACT_CALL_RESPONSE_FIELDS:
        raise ValueError(f"{context} response does not match the closed first-release DTO")
    if response_json.get("ok") is not True or response_json.get("submitted") is not submitted:
        raise ValueError(f"{context} response has an invalid ok/submitted state")

    creation_time_ms = response_json.get("creation_time_ms")
    if (
        isinstance(creation_time_ms, bool)
        or not isinstance(creation_time_ms, int)
        or creation_time_ms <= 0
    ):
        raise ValueError(f"{context} response requires a positive creation_time_ms")
    if response_json["pipeline_status"] is not None:
        raise ValueError(f"{context} must report pipeline_status as null")
    ttl_ms = response_json["transaction_ttl_ms"]
    if ttl_ms != expected_request.get("transaction_ttl_ms") or (
        ttl_ms is not None and (type(ttl_ms) is not int or ttl_ms <= 0)
    ):
        raise ValueError(f"{context} changed the requested transaction TTL")
    if creation_time_ms != expected_request.get("creation_time_ms"):
        raise ValueError(f"{context} changed the requested creation_time_ms")
    if response_json.get("contract_address") != expected_request.get("contract_address"):
        raise ValueError(f"{context} response changed the requested contract address")
    if response_json.get("entrypoint") != expected_request.get("entrypoint"):
        raise ValueError(f"{context} response changed the requested entrypoint")
    dataspace = response_json.get("dataspace")
    if not isinstance(dataspace, str) or not dataspace:
        raise ValueError(f"{context} response requires a dataspace")
    code_hash_hex = _required_lower_hash(response_json.get("code_hash_hex"), "code_hash_hex")
    abi_hash_hex = _required_lower_hash(response_json.get("abi_hash_hex"), "abi_hash_hex")

    receipt = response_json.get("operation_receipt")
    if not isinstance(receipt, dict):
        raise ValueError(f"{context} operation_receipt must be an object")
    if set(receipt) != CONTRACT_CALL_RECEIPT_FIELDS:
        raise ValueError(f"{context} operation_receipt does not match the closed first-release DTO")
    expected_status = "submitted" if submitted else "pending_signature"
    if (
        receipt.get("operation_kind") != "contract_call"
        or receipt.get("status") != expected_status
        or receipt.get("transport") != "torii"
        or receipt["contract_alias"] is not None
        or receipt.get("dataspace") != dataspace
        or receipt.get("contract_address") != expected_request.get("contract_address")
        or receipt.get("code_hash_hex") != code_hash_hex
        or receipt.get("abi_hash_hex") != abi_hash_hex
        or receipt.get("entrypoint") != expected_request.get("entrypoint")
    ):
        raise ValueError(f"{context} operation_receipt is not bound to the requested call")
    gas_limit = expected_request["fee_payment"]["value"]["gas_limit"]
    if receipt.get("gas_limit") != gas_limit:
        raise ValueError(f"{context} operation_receipt changed the requested gas limit")
    fee_payment = validate_authority_fee_payment_intent(
        receipt.get("fee_payment"),
        expected_gas_limit=gas_limit,
        context=f"{context} operation_receipt.fee_payment",
        allow_quoted_charge_limits=True,
    )
    if receipt.get("gas_used") is not None:
        raise ValueError(f"{context} operation_receipt.gas_used must be null")
    payload_digest_hex = _required_lower_hash(
        receipt.get("payload_digest_hex"), "payload_digest_hex"
    )

    stable = {
        "dataspace": dataspace,
        "contract_address": response_json["contract_address"],
        "code_hash_hex": code_hash_hex,
        "abi_hash_hex": abi_hash_hex,
        "creation_time_ms": creation_time_ms,
        "transaction_ttl_ms": ttl_ms,
        "entrypoint": response_json["entrypoint"],
        "contract_alias": receipt.get("contract_alias"),
        "gas_limit": gas_limit,
        "fee_payment": fee_payment,
        "payload_digest_hex": payload_digest_hex,
    }
    if expected_preparation is not None and stable != expected_preparation["stable"]:
        raise ValueError("contract call submission metadata does not match preparation")

    if not submitted:
        if any(
            response_json.get(field) is not None
            for field in ("tx_hash_hex", "entrypoint_hash_hex", "pipeline_status")
        ):
            raise ValueError("contract call preparation must not include submission state")
        if receipt["tx_hash_hex"] is not None or receipt["entrypoint_hash_hex"] is not None:
            raise ValueError("contract call preparation receipt contains submission hashes")
        draft = validate_prepared_transaction(response_json, context=context)
        return {**draft, "creation_time_ms": creation_time_ms, "stable": stable}

    tx_hash_hex = _required_lower_hash(response_json.get("tx_hash_hex"), "tx_hash_hex")
    entrypoint_hash_hex = _required_lower_hash(
        response_json.get("entrypoint_hash_hex"), "entrypoint_hash_hex"
    )
    if response_json.get("transaction_payload_b64") is not None or response_json.get(
        "signing_message_b64"
    ) is not None:
        raise ValueError("contract call submission must not return preparation material")
    if receipt.get("tx_hash_hex") != tx_hash_hex or receipt.get("entrypoint_hash_hex") != entrypoint_hash_hex:
        raise ValueError("contract call submission receipt hashes do not match the response")
    return {"tx_hash_hex": tx_hash_hex, "entrypoint_hash_hex": entrypoint_hash_hex, "stable": stable}


def local_call_deployment(repo_root: Path, environment: str, selector: str, value: str) -> dict[str, Any]:
    matches = []
    for path in (repo_root / "deployments" / environment).glob("*.deploy.json"):
        record = safe_read_json(path)
        if not isinstance(record, dict) or record.get(selector) != value:
            continue
        key = record.get("contract_key")
        if not isinstance(key, str) or not re.fullmatch(r"[a-z0-9_]+(?:\.[a-z0-9_]+)+", key):
            raise ValueError("invalid local contract key for the selected call")
        if path.name != f"{key}.deploy.json" or record.get("environment") != environment:
            raise ValueError("local deployment record differs from its environment or filename")
        matches.append(record)
    if len(matches) != 1:
        raise ValueError(f"call requires one local deployment record matching {selector}")
    return matches[0]


def selected_iroha_root(repo_root: Path) -> Path:
    explicit = os.environ.get("SORASWAP_IROHA_ROOT", "").strip()
    if explicit:
        return Path(explicit).expanduser().resolve()
    for parent in repo_root.resolve().parents:
        candidate = parent / "iroha"
        if ((candidate / "Cargo.toml").is_file() and (candidate / "crates/irohad").is_dir()
                and (candidate / "crates/iroha_cli").is_dir()):
            return candidate
    raise ValueError("unable to locate the Iroha workspace; set SORASWAP_IROHA_ROOT")


def verify_local_call_intent(
    repo_root: Path, environment: str, signer: "SignerBinding",
    request: dict[str, Any], prepared: dict[str, Any], artifact: Path | None,
) -> str:
    if artifact is None:
        record = local_call_deployment(repo_root, environment, "contract_address", request["contract_address"])
        if (record.get("code_hash_hex"), record.get("abi_hash_hex")) != (
            prepared["stable"]["code_hash_hex"], prepared["stable"]["abi_hash_hex"],
        ):
            raise ValueError("call preparation differs from the local deployment hashes")
        _, contracts = load_project(repo_root.resolve() / "iroha.contracts.toml")
        contract = next((item for item in contracts if item["name"] == record["contract_key"]), None)
        if contract is None or contract["alias"] != record.get("contract_alias"):
            raise ValueError("local deployment differs from the contract project manifest")
        artifact = contract["artifact"]

    helper = os.environ.get("SORASWAP_CONTRACT_DEPLOY_BIN") or (
        selected_iroha_root(repo_root) / "target/debug/soraswap-contract-deploy"
    )
    intent = {
        **request,
        "fee_payment": prepared["stable"]["fee_payment"],
        "creation_time_ms": prepared["creation_time_ms"],
        "code_hash_hex": prepared["stable"]["code_hash_hex"],
        "payload_digest_hex": prepared["stable"]["payload_digest_hex"],
        "signing_message_hex": prepared["signing_message"].hex(),
    }
    encoded = json.dumps(intent).encode("utf-8")
    if len(encoded) > 2 * 1024 * 1024:
        raise ValueError("call intent exceeds the input limit")
    payload = decode_canonical_base64(
        prepared.get("transaction_payload_b64"), "transaction_payload_b64", maximum=16 * 1024 * 1024,
    )
    verifier_input = len(encoded).to_bytes(4, "little") + encoded + payload
    try:
        executable = shutil.which(str(helper))
        if not executable:
            raise ValueError("unable to run the native call verifier from tools/contract_deploy")
        result = subprocess.run(
            [executable, "verify-call", "--config", str(signer.config_path), "--artifact", str(artifact)],
            env={}, input=verifier_input, close_fds=True,
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            timeout=30, check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError("unable to run the native call verifier from tools/contract_deploy") from exc
    if result.returncode:
        # A verifier that opens the signer configuration can report private
        # values without field names. Never forward either stream on failure.
        raise ValueError("prepared call failed native intent verification")
    # The native helper reopens the client and any referenced network_id_file.
    # Bind the builder's resolved network to the frozen signer before signing.
    try:
        verified = json.loads(result.stdout.decode("utf-8"), object_pairs_hook=_unique_request_fields)
    except (ValueError, RecursionError) as exc:
        raise ValueError("native call verifier returned invalid JSON") from exc
    if not isinstance(verified, dict) or set(verified) != {"network_id", "tx_hash_hex"}:
        raise ValueError("invalid native call verification response")
    canonical_network_id_bytes(verified["network_id"])
    if verified["network_id"] != signer.network_id:
        raise ValueError("native call verifier network differs from the bound signer")
    return _required_lower_hash(verified["tx_hash_hex"], "locally derived transaction hash")


def browser_simulation_gas_used(result: Any, request: dict[str, Any], limit: int) -> int | None:
    if (not isinstance(result, dict)
            or result.get("contract_address") != request["contract_address"]
            or result.get("entrypoint") != request["entrypoint"]
            or type(result.get("gas_limit")) is not int or result["gas_limit"] != limit):
        raise ValueError("Native simulation did not match the requested contract, entrypoint and gas limit.")
    fault = result.get("fault")
    if result.get("ok") is False and isinstance(fault, dict):
        if fault.get("kind") == {"kind": "OutOfGas", "value": None}:
            return None
    if result.get("ok") is not True or result.get("error", True) is not None or result.get("fault", True) is not None:
        raise ValueError("Native simulation did not complete the requested call.")
    used = result.get("gas_used")
    if type(used) is not int or not 0 < used <= limit:
        raise ValueError("Native simulation returned invalid gas usage.")
    return used


def initial_browser_gas_budget(used: int) -> int:
    return min(MAX_BROWSER_GAS_LIMIT, max(DEFAULT_GAS_LIMIT, (used * 6 + 4) // 5))


def browser_call_time_ms() -> int:
    return time.time_ns() // 1_000_000


def require_live_browser_call(expires_at_ms: int) -> None:
    if browser_call_time_ms() >= expires_at_ms:
        raise ValueError("The transaction draft expired. Prepare a new call.")


def execute_detached_contract_call(
    execute_upstream_request: Any,
    *,
    environment: str,
    signer: "SignerBinding",
    torii_url: str,
    request_payload: dict[str, Any],
    timeout: int,
    repo_root: Path = REPO_ROOT,
    artifact: Path | None = None,
    estimate_gas: bool = False,
    preserve_shell_timing: bool = False,
) -> dict[str, Any]:
    """Prepare, verify, sign locally, and submit one current Torii contract call."""

    try:
        require_bound_payload_signer(signer, environment, request_payload)
    except ValueError as exc:
        return {"ok": False, "error_code": "contract_call_detached_signing_failed", "error": str(exc)}

    if "contract_alias" in request_payload:
        try:
            record = local_call_deployment(repo_root, environment, "contract_alias", request_payload["contract_alias"])
            address = nonempty_string(record.get("contract_address"))
            if not address:
                raise ValueError("local deployment record is missing the contract address")
        except (OSError, ValueError) as exc:
            return {"ok": False, "error_code": "contract_call_detached_signing_failed", "error": str(exc)}
        request_payload = dict(request_payload)
        del request_payload["contract_alias"]
        request_payload["contract_address"] = address

    simulated_hashes = None
    if estimate_gas:
        simulation_request = {key: request_payload[key] for key in
                              ("authority", "contract_address", "entrypoint", "payload") if key in request_payload}
        limit = MAX_BROWSER_GAS_LIMIT
        try:
            while True:
                simulation = execute_upstream_request(
                    environment=environment, signer=signer, torii_url=torii_url, mode="call-simulate",
                    path="/v1/contracts/call/simulate",
                    request_payload={**simulation_request, "gas_limit": limit}, timeout=timeout,
                )
                if not simulation.get("ok"):
                    return simulation
                result = simulation.get("response_json")
                used = browser_simulation_gas_used(result, request_payload, limit)
                hashes = tuple(_required_lower_hash(result.get(field), field)
                               for field in ("code_hash_hex", "abi_hash_hex"))
                if simulated_hashes is not None and hashes != simulated_hashes:
                    raise ValueError("Contract code or ABI changed between gas simulations.")
                if used is None:
                    if limit == MAX_BROWSER_GAS_LIMIT:
                        raise ValueError("Native simulation ran out of gas at the browser limit.")
                    limit = min(MAX_BROWSER_GAS_LIMIT, (limit * 5 + 3) // 4)
                    continue
                if simulated_hashes is not None:
                    break
                simulated_hashes = hashes
                candidate = initial_browser_gas_budget(used)
                if candidate == limit:
                    break
                # Nested calls can reserve more gas than they eventually consume.
                limit = candidate
        except ValueError as exc:
            return {"ok": False, "error_code": "contract_call_simulation_failed", "error": str(exc)}
        request_payload = {**request_payload, "fee_payment": authority_fee_payment_intent(limit)}

    # The shell checks its original creation time and TTL against admission.
    # Browser calls always get a fresh window after gas estimation.
    if preserve_shell_timing:
        request_payload = dict(request_payload)
        request_payload.setdefault("creation_time_ms", browser_call_time_ms())
    else:
        request_payload = {
            **request_payload,
            "creation_time_ms": browser_call_time_ms(),
            "transaction_ttl_ms": BROWSER_CALL_TTL_MS,
        }
    # With no shell TTL override, bound local signing without changing the payload.
    expires_at_ms = request_payload["creation_time_ms"] + request_payload.get("transaction_ttl_ms", BROWSER_CALL_TTL_MS)
    preparation_payload = execute_upstream_request(
        environment=environment,
        signer=signer,
        torii_url=torii_url,
        mode="call-prepare",
        path="/v1/contracts/call",
        request_payload=request_payload,
        timeout=timeout,
    )
    if not preparation_payload.get("ok"):
        return preparation_payload
    try:
        prepared = validate_contract_call_response(
            preparation_payload.get("response_json"),
            expected_request=request_payload,
            submitted=False,
        )
        if simulated_hashes and simulated_hashes != (prepared["stable"]["code_hash_hex"], prepared["stable"]["abi_hash_hex"]):
            raise ValueError("contract code or ABI changed after gas simulation")
        require_live_browser_call(expires_at_ms)
        expected_hash = verify_local_call_intent(repo_root, environment, signer, request_payload, prepared, artifact)
        require_bound_payload_signer(signer, environment, request_payload)
        require_live_browser_call(expires_at_ms)
        signature_b64 = sign_transaction_message_ed25519(
            str(signer.private_key or ""),
            signer.public_key,
            prepared["signing_message"],
        )
        public_key_hex = raw_ed25519_public_key_hex(signer.public_key)
        submission_request = {
            **request_payload,
            "transaction_payload_b64": prepared["transaction_payload_b64"],
            "fee_payment": prepared["stable"]["fee_payment"],
            "public_key_hex": public_key_hex,
            "signature_b64": signature_b64,
        }
        require_live_browser_call(expires_at_ms)
    except (ValueError, OSError) as exc:
        return {
            "ok": False,
            "error_code": "contract_call_detached_signing_failed",
            "error": str(exc),
            "preparation": preparation_payload,
        }

    try:
        submission_payload = execute_upstream_request(
            environment=environment,
            signer=signer,
            torii_url=torii_url,
            mode="call-submit",
            path="/v1/contracts/call",
            request_payload=submission_request,
            timeout=timeout,
        )
    except (ConnectionError, TimeoutError, OSError) as exc:
        return {"ok": False, "error_code": "contract_call_submission_failed",
                "error": str(exc), "attempted_tx_hash": expected_hash}
    if not submission_payload.get("ok"):
        submission_payload["preparation"] = preparation_payload
        submission_payload["attempted_tx_hash"] = expected_hash
        return submission_payload
    try:
        submitted = validate_contract_call_response(
            submission_payload.get("response_json"),
            expected_request=submission_request,
            submitted=True,
            expected_preparation=prepared,
        )
        if submitted["tx_hash_hex"] != expected_hash or submitted["entrypoint_hash_hex"] != expected_hash:
            raise ValueError("admission hashes differ from the locally verified transaction")
    except ValueError as exc:
        submission_payload["ok"] = False
        submission_payload["error_code"] = "invalid_contract_call_submission_response"
        submission_payload["error"] = str(exc)
        submission_payload["preparation"] = preparation_payload
        submission_payload["attempted_tx_hash"] = expected_hash
        return submission_payload

    submission_payload["tx_hash_hex"] = submitted["tx_hash_hex"]
    submission_payload["detached_signing"] = {
        "prepared": True,
        "locally_signed": True,
        "submitted": True,
        "creation_time_ms": prepared["creation_time_ms"],
        "transaction_ttl_ms": prepared["stable"]["transaction_ttl_ms"],
        "public_key_encoding": "raw_ed25519_hex",
        "private_key_forwarded": False,
    }
    return submission_payload


def parse_assignment(values: list[str] | None, label: str) -> dict[str, str]:
    result: dict[str, str] = {}
    for raw in values or []:
        if "=" not in raw:
            raise ValueError(f"{label} values must use ENV=VALUE form: {raw}")
        environment, value = raw.split("=", 1)
        environment = environment.strip()
        value = value.strip()
        if not environment or not value:
            raise ValueError(f"{label} values must use ENV=VALUE form: {raw}")
        result[environment] = value
    return result


def parse_tcp_port_arg(value: str) -> int:
    if not re.fullmatch(r"[1-9][0-9]*", value):
        raise argparse.ArgumentTypeError("must be a positive integer no greater than 65535")
    port = int(value)
    if port > 65535:
        raise argparse.ArgumentTypeError("must be a positive integer no greater than 65535")
    return port


def safe_read_json(path: Path) -> dict[str, Any] | list[Any] | None:
    if not path.exists():
        return None
    with path.open("rb") as handle:
        return json.load(handle)


def chain_identity(value: dict[str, Any] | None) -> tuple[str | None, str | None]:
    if not isinstance(value, dict):
        return None, None
    chain = value.get("chain")
    block_1_hash = value.get("block_1_hash")
    return (
        str(chain).strip() if isinstance(chain, str) and chain.strip() else None,
        str(block_1_hash).strip() if isinstance(block_1_hash, str) and block_1_hash.strip() else None,
    )


def chain_fingerprint_matches_chain(record: dict[str, Any], chain: dict[str, Any]) -> bool:
    record_chain, record_block_1_hash = chain_identity(record)
    chain_id, chain_block_1_hash = chain_identity(chain)
    record_torii_url = nonempty_string(record.get("torii_url"))
    chain_torii_url = nonempty_string(chain.get("torii_url"))
    return bool(
        record_torii_url
        and record_chain
        and record_block_1_hash
        and chain_torii_url
        and chain_id
        and chain_block_1_hash
        and record_torii_url == chain_torii_url
        and record_chain == chain_id
        and record_block_1_hash == chain_block_1_hash
    )


def nonempty_string(value: Any) -> str | None:
    return str(value).strip() if isinstance(value, str) and value.strip() else None


def has_generated_at(record: dict[str, Any]) -> bool:
    return bool(nonempty_string(record.get("generated_at")))


def generated_at_value(record: dict[str, Any]) -> str | None:
    return nonempty_string(record.get("generated_at"))


def positive_decimalish(value: Any) -> bool:
    if isinstance(value, bool):
        return False
    try:
        parsed = Decimal(str(value).strip())
    except (InvalidOperation, ValueError):
        return False
    return parsed.is_finite() and parsed > 0


def contract_address_from_evidence(record: dict[str, Any]) -> str | None:
    return nonempty_string(record.get("contract_address"))


def deploy_nonce_from_evidence(record: dict[str, Any]) -> Any:
    return record.get("deploy_nonce") if "deploy_nonce" in record else None


@lru_cache(maxsize=4096)
def iroha_literal_crc16(tag: str, body: str) -> int:
    crc = 0xFFFF
    for byte in f"{tag}:{body}".encode("ascii"):
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1021) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return crc


def canonical_hash_literal_hex(value: Any) -> str | None:
    match = CANONICAL_HASH_LITERAL_RE.fullmatch(value if isinstance(value, str) else "")
    if match is None:
        return None
    body, checksum = match.groups()
    if checksum != f"{iroha_literal_crc16('hash', body):04X}" or set(body) == {"0"}:
        return None
    return body.lower()


def hash_from_evidence(record: dict[str, Any], field: str) -> str | None:
    value = record.get(field)
    if (
        not isinstance(value, str)
        or LOWER_NONZERO_HASH_RE.fullmatch(value) is None
        or set(value) == {"0"}
    ):
        return None
    return value


def manifest_hash(manifest: dict[str, Any], field: str) -> str | None:
    return canonical_hash_literal_hex(manifest.get(field))


def current_contract_deploy_response_matches_record(
    response: Any,
    record: dict[str, Any],
) -> bool:
    def exact(value: Any, fields: set[str] | frozenset[str]) -> bool:
        return isinstance(value, dict) and set(value) == fields

    def uint(value: Any, minimum: int = 0) -> bool:
        return isinstance(value, int) and not isinstance(value, bool) and value >= minimum

    def contract_address(value: Any) -> bool:
        return isinstance(value, str) and re.fullmatch(r"irohac1[a-z0-9]+", value) is not None

    def applied(value: Any) -> bool:
        if not exact(value, {"hash", "terminal_kind", "block_height", "scope", "resolved_from", "charge"}):
            return False
        charge = value["charge"]
        return bool(
            hash_from_evidence(value, "hash") and value["terminal_kind"] == "Applied"
            and value["scope"] == "global" and value["resolved_from"] == "state"
            and uint(value["block_height"], 1)
            and (charge is None or (
                exact(charge, {"gas_used", "fee_asset", "fee_amount"})
                and uint(charge["gas_used"]) and nonempty_string(charge["fee_asset"])
                and isinstance(charge["fee_amount"], str)
                and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", charge["fee_amount"])
            ))
        )

    def fee_quote(value: Any, authority: str, dataspace: int) -> bool:
        if not exact(value, {"capacities", "components", "decision", "intent", "observation"}):
            return False
        try:
            gas = value["intent"]["value"]["gas_limit"]
            if not uint(gas, 1):
                return False
            validate_authority_fee_payment_intent(
                value["intent"], expected_gas_limit=gas, context="deployment quote",
                allow_quoted_charge_limits=True,
            )
        except (KeyError, TypeError, ValueError):
            return False
        observation = value["observation"]
        return bool(
            value["components"] == value["intent"]["value"]["charge_limits"]
            and value["capacities"] == []
            and exact(observation, {"ledger_time_ms", "next_block_height", "route_dataspace_id"})
            and uint(observation["ledger_time_ms"]) and uint(observation["next_block_height"], 1)
            and uint(observation["route_dataspace_id"]) and observation["route_dataspace_id"] == dataspace
            and value["decision"] == {"status": "accepted", "value": {
                "debit_source": {"kind": "account", "value": authority}, "program_revision": None}}
        )

    if not exact(response, CONTRACT_DEPLOY_RESPONSE_FIELDS) or not nonempty_string(response["journal"]):
        return False
    plan, receipt = response["preflight"], response["receipt"]
    if not exact(plan, CONTRACT_DEPLOY_PREFLIGHT_FIELDS) or not exact(receipt, CONTRACT_DEPLOY_RECEIPT_FIELDS):
        return False
    authorization = plan["authorization"]
    if not exact(authorization, {"account_exists", "manage_alias_permission"}):
        return False
    permission = authorization["manage_alias_permission"]
    return bool(
        all(receipt[field] == plan[field] for field in CONTRACT_DEPLOY_IDENTITY_FIELDS)
        and canonical_hash_literal_hex(plan["network_id"])
        and all(nonempty_string(plan[field]) for field in ("authority", "chain_id", "contract_alias"))
        and contract_address(plan["contract_address"])
        and uint(plan["chain_discriminant"], 1) and plan["chain_discriminant"] <= 65535
        and uint(plan["dataspace_id"]) and str(plan["dataspace_id"]) == record.get("dataspace_id")
        and plan["contract_address"] == record.get("contract_address")
        and plan["contract_alias"] == record.get("contract_alias")
        and plan["chain_id"] == record.get("chain_fingerprint", {}).get("chain")
        and canonical_hash_literal_hex(plan["code_hash"]) == hash_from_evidence(record, "code_hash_hex")
        and canonical_hash_literal_hex(plan["abi_hash"]) == hash_from_evidence(record, "abi_hash_hex")
        and canonical_hash_literal_hex(plan["code_hash"]) and canonical_hash_literal_hex(plan["abi_hash"])
        and uint(plan["deploy_nonce"]) and plan["deploy_nonce"] == record.get("deploy_nonce")
        and uint(record.get("deploy_nonce"))
        and (plan["previous_contract_address"] is None or contract_address(plan["previous_contract_address"]))
        and uint(plan["observed_block_height"], 1) and hash_from_evidence(plan, "observed_block_hash")
        and authorization["account_exists"] is True
        and exact(permission, {"name", "payload"}) and permission["name"] == "CanManageAccountAlias"
        and isinstance(permission["payload"], dict)
        and isinstance(plan["fee_quotes"], list) and plan["fee_quotes"]
        and all(fee_quote(q, plan["authority"], plan["dataspace_id"]) for q in plan["fee_quotes"])
        and isinstance(plan["transaction_hashes"], list)
        and len(plan["transaction_hashes"]) == len(plan["fee_quotes"])
        and uint(receipt["version"], 1) and receipt["version"] == 1
        and nonempty_string(receipt["contract_subject_account"])
        and applied(receipt["commit"])
        and isinstance(receipt["stages"], list) and receipt["stages"]
        and all(applied(stage) for stage in receipt["stages"])
        and receipt["stages"][-1] == receipt["commit"]
        and [stage["hash"] for stage in receipt["stages"]] == plan["transaction_hashes"]
        and uint(receipt["readback_block_height"], 1)
        and receipt["readback_block_height"] >= receipt["commit"]["block_height"]
        and hash_from_evidence(receipt, "readback_block_hash")
        and receipt["stored_artifact_matches"] is True
    )


def current_deployment_record_shape(record: Any) -> bool:
    if not isinstance(record, dict) or set(record) != DEPLOYMENT_RECORD_FIELDS:
        return False
    return bool(
        has_generated_at(record)
        and nonempty_string(record.get("contract_key"))
        and nonempty_string(record.get("environment"))
        and nonempty_string(record.get("contract_source"))
        and nonempty_string(record.get("contract_alias"))
        and record.get("contract_alias").endswith(
            (
                f".{DEPLOYMENT_DATASPACE_ALIAS}",
                f"::{DEPLOYMENT_DATASPACE_ALIAS}",
            )
        )
        and record.get("dataspace_alias") == DEPLOYMENT_DATASPACE_ALIAS
        and record.get("dataspace_id") == DEPLOYMENT_DATASPACE_ID
        and contract_address_from_evidence(record)
        and hash_from_evidence(record, "code_hash_hex")
        and hash_from_evidence(record, "abi_hash_hex")
        and record.get("deploy_strategy") == CURRENT_DEPLOY_STRATEGY
        and current_chain_fingerprint_shape(record.get("chain_fingerprint"))
        and current_contract_deploy_response_matches_record(record.get("response"), record)
    )


def current_chain_fingerprint_shape(value: Any) -> bool:
    return bool(
        isinstance(value, dict)
        and set(value) == CHAIN_FINGERPRINT_FIELDS
        and all(nonempty_string(value.get(field)) for field in CHAIN_FINGERPRINT_FIELDS)
    )


def contains_local_diagnostic_path(value: Any) -> bool:
    if isinstance(value, str):
        return LOCAL_DIAGNOSTIC_PATH_RE.search(value) is not None
    if isinstance(value, dict):
        for key, nested in value.items():
            if contains_local_diagnostic_path(key) or contains_local_diagnostic_path(nested):
                return True
        return False
    if isinstance(value, list):
        return any(contains_local_diagnostic_path(item) for item in value)
    return False


def contract_evidence_records(contracts_latest: dict[str, Any]) -> dict[str, dict[str, Any]]:
    records: dict[str, dict[str, Any]] = {}
    items = contracts_latest.get("contracts")
    if not isinstance(items, list):
        return records
    for item in items:
        if not isinstance(item, dict):
            continue
        contract_key = nonempty_string(item.get("contract_key"))
        if contract_key:
            records[contract_key] = item
    return records


def contract_evidence_duplicate_keys(contracts_latest: dict[str, Any] | list[Any] | None) -> list[str]:
    if not isinstance(contracts_latest, dict):
        return []
    items = contracts_latest.get("contracts")
    if not isinstance(items, list):
        return []

    seen: set[str] = set()
    duplicates: set[str] = set()
    for item in items:
        if not isinstance(item, dict):
            continue
        contract_key = nonempty_string(item.get("contract_key"))
        if not contract_key:
            continue
        if contract_key in seen:
            duplicates.add(contract_key)
        seen.add(contract_key)
    return sorted(duplicates)


def deployment_manifest_matches_environment(
    manifest: dict[str, Any] | list[Any] | None,
    environment: str,
    contract_key: str,
) -> bool:
    return bool(
        isinstance(manifest, dict)
        and has_generated_at(manifest)
        and manifest.get("environment") == environment
        and nonempty_string(manifest.get("contract_key")) == contract_key
        and manifest_hash(manifest, "code_hash")
        and manifest_hash(manifest, "abi_hash")
    )


def deployment_manifest_hashes_match_evidence(
    manifest: dict[str, Any] | list[Any] | None,
    record: dict[str, Any],
) -> bool:
    if not isinstance(manifest, dict):
        return False
    expected_code_hash = hash_from_evidence(record, "code_hash_hex")
    expected_abi_hash = hash_from_evidence(record, "abi_hash_hex")
    return bool(
        expected_code_hash
        and expected_abi_hash
        and manifest_hash(manifest, "code_hash") == expected_code_hash
        and manifest_hash(manifest, "abi_hash") == expected_abi_hash
    )


def record_matches_catalog_chain(record: dict[str, Any], chain_fingerprint: dict[str, Any] | None) -> bool:
    record_chain = record.get("chain_fingerprint")
    return bool(
        chain_fingerprint is not None
        and isinstance(record_chain, dict)
        and chain_fingerprint_matches_chain(record_chain, chain_fingerprint)
    )


def deployment_record_matches_catalog_evidence(
    record: dict[str, Any],
    manifest: dict[str, Any] | list[Any] | None,
    environment: str,
    contract_key: str,
    chain_fingerprint: dict[str, Any] | None,
) -> bool:
    return bool(
        current_deployment_record_shape(record)
        and record.get("environment") == environment
        and nonempty_string(record.get("contract_key")) == contract_key
        and record.get("deploy_strategy") == CURRENT_DEPLOY_STRATEGY
        and record_matches_catalog_chain(record, chain_fingerprint)
        and deployment_manifest_matches_environment(manifest, environment, contract_key)
        and deployment_manifest_hashes_match_evidence(manifest, record)
    )


def required_contract_keys_from_repo(repo_root: Path) -> list[str]:
    contracts_root = repo_root / "contracts"
    if not contracts_root.is_dir():
        return []

    keys: list[str] = []
    for source in sorted(contracts_root.rglob("*.ko")):
        relative = source.relative_to(contracts_root).with_suffix("")
        keys.append(".".join(relative.parts))
    return keys


def catalog_display_path(path: Path | None, repo_root: Path) -> str | None:
    if path is None or not path.exists():
        return None
    try:
        return path.relative_to(repo_root).as_posix()
    except ValueError:
        return path.name


def catalog_display_record_path(value: Any, repo_root: Path) -> Any:
    if not isinstance(value, str) or not value:
        return value
    path = Path(value).expanduser()
    if not path.is_absolute():
        return value
    try:
        return path.relative_to(repo_root).as_posix()
    except ValueError:
        return path.name


def safe_read_toml(path: Path) -> dict[str, Any] | None:
    if not path.exists():
        return None
    with path.open("rb") as handle:
        return tomllib.load(handle)


def account_config_string(config: dict[str, Any], key: str) -> str | None:
    account = config.get("account")
    if not isinstance(account, dict):
        return None
    return nonempty_string(account.get(key))


def looks_like_placeholder(value: str | None) -> bool:
    if value is None:
        return True
    normalized = value.strip().lower()
    if not normalized:
        return True
    if normalized in PLACEHOLDER_EXACT_VALUES:
        return True
    if normalized.startswith("<") and normalized.endswith(">"):
        return True
    return bool(PLACEHOLDER_TOKEN_RE.search(normalized))


def looks_like_reserved_public_endpoint(value: str | None) -> bool:
    normalized = normalize_torii_url(value)
    if not normalized:
        return True
    if looks_like_placeholder(normalized):
        return True
    parsed = urllib.parse.urlparse(normalized)
    host = (parsed.hostname or "").strip().lower().rstrip(".")
    if not host:
        return True
    if host in RESERVED_PUBLIC_HOSTS:
        return True
    if host.endswith(RESERVED_PUBLIC_HOST_SUFFIXES):
        return True
    return host.endswith(RESERVED_PUBLIC_HOST_TRAILING_SUFFIXES)


def candidate_default_signer_configs(repo_root: Path) -> dict[str, Path]:
    configured_localnet_dir = Path(
        os.environ.get("SORASWAP_LOCALNET_DIR", str(repo_root / "tmp" / "iroha-localnet"))
    ).expanduser()
    if not configured_localnet_dir.is_absolute():
        configured_localnet_dir = (Path.cwd() / configured_localnet_dir).resolve()
    return {
        "local": configured_localnet_dir / "client.toml",
        "testnet": repo_root / "config" / "testnet" / "taira.client.toml",
        "production": repo_root / "config" / "production" / "production.client.toml",
    }


def config_supports_autodiscovery(path: Path, environment: str, repo_root: Path) -> bool:
    try:
        parsed = read_signer_config_secure(path, environment, repo_root)
        resolve_network_id(parsed, path)
    except (OSError, ValueError, ConfigError):
        return False
    if environment in PUBLIC_MUTATION_ENVIRONMENTS and looks_like_reserved_public_endpoint(parsed.get("torii_url")):
        return False
    public_key = account_config_string(parsed, "public_key")
    private_key = account_config_string(parsed, "private_key")
    return bool(
        isinstance(public_key, str)
        and not looks_like_placeholder(public_key)
        and isinstance(private_key, str)
        and not looks_like_placeholder(private_key)
    )


def entrypoint_kind(entrypoint: dict[str, Any]) -> str:
    return str(((entrypoint.get("kind") or {}).get("kind")) or "Unknown")


def sanitize_manifest_entrypoints(manifest: dict[str, Any] | None) -> list[dict[str, Any]]:
    if not manifest:
        return []

    sanitized: list[dict[str, Any]] = []
    for entrypoint in manifest.get("entrypoints") or []:
        params: list[dict[str, Any]] = []
        for param in entrypoint.get("params") or []:
            params.append(
                {
                    "name": param.get("name"),
                    "type_name": param.get("type_name"),
                }
            )

        sanitized.append(
            {
                "name": entrypoint.get("name"),
                "kind": entrypoint_kind(entrypoint),
                "return_type": entrypoint.get("return_type"),
                "permission": entrypoint.get("permission"),
                "params": params,
            }
        )
    return sanitized


def validate_manifest_numeric_arguments(
    environment_record: dict[str, Any],
    *,
    contract_address: str,
    entrypoint_name: str,
    payload: Any,
    context: str = "payload",
) -> None:
    if payload is None:
        return
    if not isinstance(payload, dict):
        raise ValueError(f"{context} must be a JSON object")

    contract = next(
        (
            item
            for item in environment_record.get("contracts") or []
            if item.get("contract_address") == contract_address
        ),
        None,
    )
    if not isinstance(contract, dict):
        return
    entrypoint = next(
        (
            item
            for item in contract.get("entrypoints") or []
            if item.get("name") == entrypoint_name
        ),
        None,
    )
    if not isinstance(entrypoint, dict):
        return

    for parameter in entrypoint.get("params") or []:
        name = parameter.get("name")
        type_name = parameter.get("type_name")
        if not isinstance(name, str) or type_name not in MANIFEST_NUMERIC_TYPES or name not in payload:
            continue
        try:
            canonical_numeric_text(payload[name], type_name.capitalize(), f"{context}.{name}")
        except ContractViewNormalizationError as error:
            raise ValueError(
                f"{context}.{name} for manifest type {type_name} must be an exact canonical JSON string ({error})"
            ) from error


def infer_network_prefix(environment: str | None, configured_discriminant: int | None = None) -> str:
    normalized_environment = (environment or "").strip().lower()
    if configured_discriminant is not None:
        if isinstance(configured_discriminant, bool) or not 0 <= configured_discriminant <= 65_535:
            raise ValueError("configured chain discriminant must fit u16")
        if normalized_environment == "production" and configured_discriminant == TAIRA_NETWORK_PREFIX:
            raise ValueError("production must not use the Taira chain discriminant")
        return str(configured_discriminant)
    if normalized_environment == "testnet":
        return TESTNET_NETWORK_PREFIX
    if normalized_environment == "production":
        raw = os.environ.get("SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT", "")
        if not re.fullmatch(r"0|[1-9][0-9]*", raw):
            raise ValueError("production chain discriminant is required and must be canonical decimal")
        value = int(raw)
        if value > 65_535 or value == TAIRA_NETWORK_PREFIX:
            raise ValueError("production chain discriminant must fit u16 and must not be Taira")
        return raw
    return os.environ.get("SORASWAP_ADDRESS_NETWORK_PREFIX", DEFAULT_NETWORK_PREFIX)


def warning_path_name(value: str) -> str:
    """Keep a filename, but hide a username when the match ends at the home directory."""
    path = Path(value)
    if path.parent in (Path("/Users"), Path("/home")):
        return "[user]"
    return path.name


def redact_local_warning_paths(message: str) -> str:
    redacted = message
    replacements = [
        (REPO_ROOT.parent / "iroha", "../iroha"),
        (REPO_ROOT, REPO_ROOT.name),
        (REPO_ROOT.parent, ".."),
    ]
    for path, replacement in replacements:
        redacted = redacted.replace(str(path), replacement)
    redacted = LOCAL_RUNTIME_PATH_RE.sub(
        lambda match: f"[runtime-path]/{warning_path_name(match.group('path'))}",
        redacted,
    )
    redacted = LOCAL_USER_PATH_RE.sub(
        lambda match: f"[local-path]/{warning_path_name(match.group('path'))}",
        redacted,
    )
    return redacted


def derive_authority_from_public_key(
    public_key: str, environment: str | None, configured_discriminant: int | None = None
) -> tuple[str | None, str | None]:
    if not public_key or not public_key_role_ok(public_key, None):
        return None, "invalid authority public key"
    explicit_cli = os.environ.get("SORASWAP_IROHA_CLI_BIN", "").strip()
    if explicit_cli:
        iroha_cli = Path(explicit_cli).expanduser().absolute()
    else:
        try:
            iroha_root = selected_iroha_root(REPO_ROOT)
        except ValueError:
            return None, "unable to locate the Iroha workspace; set SORASWAP_IROHA_ROOT"
        debug_cli = iroha_root / "target" / "debug" / "iroha"
        release_cli = iroha_root / "target" / "release" / "iroha"
        iroha_cli = debug_cli if debug_cli.exists() else release_cli
    if not iroha_cli.is_file() or not os.access(iroha_cli, os.X_OK):
        return None, "missing executable iroha CLI; check SORASWAP_IROHA_CLI_BIN"

    try:
        network_prefix = infer_network_prefix(environment, configured_discriminant)
    except ValueError:
        return None, "invalid authority network prefix; check the chain discriminant"
    command = [
        str(iroha_cli),
        "--output-format",
        "text",
        "tools",
        "address",
        "convert",
        "--network-prefix",
        network_prefix,
        public_key,
    ]
    # Warnings reach the catalog and startup logs. Never include raw
    # converter output in a failure diagnostic.
    try:
        completed = subprocess.run(
            command,
            env={},
            close_fds=True,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            check=False,
            timeout=20,
        )
    except Exception:
        return None, "failed to derive authority with sibling iroha CLI"

    if completed.returncode != 0:
        return None, "failed to derive authority with sibling iroha CLI"

    lines = [line.strip() for line in completed.stdout.splitlines() if line.strip()]
    if not lines:
        return None, "failed to derive authority: empty iroha CLI output"
    if not authority_matches(public_key, network_prefix, lines[-1]):
        return None, "failed to derive authority with sibling iroha CLI"
    return lines[-1], None


@dataclass(repr=False, frozen=True)
class SignerBinding:
    environment: str
    config_path: Path | None
    authority: str | None
    torii_url: str | None
    network_id: str | None
    private_key: str | None
    public_key: str | None
    basic_auth: tuple[str, str] | None
    warnings: list[str]
    source: str = "none"
    chain_discriminant: int | None = None
    _other_keys: tuple[str, ...] = dataclasses.field(default=(), repr=False, compare=False)
    _other_logins: tuple[tuple[str, str], ...] = dataclasses.field(default=(), repr=False, compare=False)

    @property
    def configured(self) -> bool:
        return self.config_path is not None

    @property
    def can_call(self) -> bool:
        return (
            self.configured
            and bool(self.private_key)
            and bool(self.public_key)
            and bool(self.authority)
            and bool(self.network_id)
        )

    @property
    def can_authenticate_requests(self) -> bool:
        return bool(self.private_key and self.public_key and self.network_id)


def require_bound_request_signer(
    signer: SignerBinding,
    *,
    authority: str,
    environment: str,
) -> None:
    if not signer.can_call:
        raise ValueError(
            f"no signer config with network_id, authority, and an Ed25519 keypair is bound for "
            f"environment {environment}; start the service with --signer ENV=/path/to/client.toml"
        )
    if authority != signer.authority:
        raise ValueError("request authority does not match the bound canonical request signer")
    if environment != signer.environment:
        raise ValueError("request environment does not match the bound canonical request signer")


def with_profile_guards(signer: SignerBinding, profiles: dict[str, SignerBinding]) -> SignerBinding:
    """Attach scan inputs without changing the selected account or its authorization."""
    others = tuple(p for p in profiles.values() if p is not signer)
    if not others:
        return signer
    return dataclasses.replace(
        signer,
        _other_keys=tuple(p.private_key for p in others if p.private_key),
        _other_logins=tuple(p.basic_auth for p in others if p.basic_auth is not None),
    )


def protected_keys(signer: SignerBinding | None) -> tuple[str, ...]:
    if signer is None:
        return ()
    selected = (signer.private_key,) if signer.private_key else ()
    return tuple(dict.fromkeys(selected + signer._other_keys))


def protected_logins(
    signer: SignerBinding | None, supplied: tuple[str, str] | None = None,
) -> tuple[tuple[str, str], ...]:
    pairs = (supplied,) if supplied is not None else ()
    if signer is not None:
        if signer.basic_auth is not None:
            pairs += (signer.basic_auth,)
        pairs += signer._other_logins
    return tuple(dict.fromkeys(pairs))


def require_seed_free(signer: SignerBinding | None, raw: bytes) -> None:
    """Check a wire field against every configured signing key."""
    keys = protected_keys(signer)
    if not keys:
        return
    try:
        if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:
            raise ConfigError("signer scan limit exceeded")
        for key in keys:
            assert_output_has_no_credentials(
                raw,
                {"account": {"private_key": key}},
                secret_files=[],
                protect_prefixes=True,
            )
    except (ConfigError, ValueError):
        raise ValueError("signing key material is not allowed on the Torii wire") from None


def require_json_seed_free(signer: SignerBinding | None, raw: bytes) -> None:
    """Check the wire spelling and the strings exposed by JSON decoding."""
    require_seed_free(signer, raw)
    if protected_keys(signer) and b"\\" in raw:
        require_seed_free(signer, _decode_output_escapes(raw))


def require_bound_payload_signer(
    signer: SignerBinding,
    environment: str | None,
    payload: dict[str, Any] | None,
) -> None:
    """Check the actual outbound account immediately before using a signing key."""
    if not environment or not isinstance(payload, dict):
        raise ValueError("signed contract requests require an environment and a JSON object")
    require_bound_request_signer(signer, authority=payload.get("authority"), environment=environment)
    encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    require_json_seed_free(signer, encoded)
    for login in protected_logins(signer):
        require_basic_request_free(login, encoded_payload=encoded)


def canonical_account_request_headers(
    signer: SignerBinding,
    *,
    method: str,
    request_url: str,
    body: bytes,
    timestamp_ms: int | None = None,
    nonce: str | None = None,
) -> dict[str, str]:
    if not signer.can_authenticate_requests:
        raise ValueError(
            "canonical account request authentication requires signer network_id and an Ed25519 keypair"
        )
    assert signer.network_id is not None
    assert signer.private_key is not None
    assert signer.public_key is not None
    # Recheck the immutable bytes that will actually be signed and sent.
    require_json_seed_free(signer, body)
    return build_account_request_headers(
        network_id=signer.network_id,
        private_key=signer.private_key,
        public_key=signer.public_key,
        method=method,
        request_url=request_url,
        body=body,
        timestamp_ms=timestamp_ms,
        nonce=nonce,
    )


def load_signer_binding(
    environment: str,
    config_path: str | None,
    authority_override: str | None,
    *,
    source: str,
    repo_root: Path,
) -> SignerBinding:
    warnings: list[str] = []
    if config_path is None:
        return SignerBinding(
            environment=environment,
            config_path=None,
            authority=authority_override,
            torii_url=None,
            network_id=None,
            private_key=None,
            public_key=None,
            basic_auth=None,
            warnings=warnings,
            source=source,
        )

    resolved_path = Path(config_path).expanduser()
    if not resolved_path.is_absolute():
        resolved_path = Path.cwd() / resolved_path
    resolved_path = resolved_path.absolute()
    config_label = resolved_path.name

    config = read_signer_config_secure(resolved_path, environment, repo_root)

    try:
        network_id = resolve_network_id(config, resolved_path)
    except ConfigError as exc:
        raise ValueError(str(exc)) from exc

    account = config.get("account")
    if not isinstance(account, dict):
        raise ValueError(f"account in {config_label} must be a table")
    public_key = nonempty_string(account.get("public_key"))
    private_key = nonempty_string(account.get("private_key"))
    if not public_key or not private_key:
        raise ValueError(
            f"account in {config_label} requires non-empty public_key and private_key"
        )
    if not public_key_role_ok(public_key, private_key):
        raise ValueError("invalid signer account.public_key")
    raw_torii_url = config.get("torii_url")
    if raw_torii_url is None and environment != "production" and config.get("basic_auth") is None:
        torii_url = None
    else:
        if not isinstance(raw_torii_url, str):
            raise ValueError(f"torii_url in {config_label} must be a string")
        require_https = environment == "production" or config.get("basic_auth") is not None
        url_origin(raw_torii_url, require_https=require_https, require_root=environment == "production")
        torii_url = normalize_torii_url(raw_torii_url)
    basic_auth_cfg = config.get("basic_auth")
    basic_auth: tuple[str, str] | None = None
    if basic_auth_cfg is not None:
        if not isinstance(basic_auth_cfg, dict) or set(basic_auth_cfg) != {"web_login", "password"}:
            raise ValueError(f"basic_auth in {config_label} requires only web_login and password")
        login = basic_auth_cfg.get("web_login")
        password = basic_auth_cfg.get("password")
        if not isinstance(login, str) or not login or not isinstance(password, str) or not password:
            raise ValueError(f"basic_auth in {config_label} requires non-empty string values")
        if ":" in login or any(ord(char) < 0x20 or ord(char) == 0x7F for char in login + password):
            raise ValueError(f"basic_auth in {config_label} contains an invalid value")
        basic_auth = (login, password)

    chain_discriminant = resolve_account_discriminant(account)
    if environment == "production":
        chain = config.get("chain")
        assert isinstance(raw_torii_url, str)
        host = (urllib.parse.urlsplit(raw_torii_url).hostname or "").lower().rstrip(".")
        if not isinstance(chain, str) or not chain:
            raise ValueError(f"chain in {config_label} must be a non-empty string")
        if chain == TAIRA_CHAIN_ID:
            raise ValueError("production signer config must not select the canonical Taira chain")
        if network_id == TAIRA_NETWORK_ID:
            raise ValueError("production signer config must not select the canonical Taira network")
        if host == "taira.sora.org" or host.endswith(".taira.sora.org"):
            raise ValueError("production signer config must not use a Taira Torii origin")
        if str(account.get("profile") or "").strip().lower() == "taira":
            raise ValueError("production signer config must not use the Taira account profile")
        if account.get("chain_discriminant") is None:
            raise ValueError("production signer config requires account.chain_discriminant")
        if chain_discriminant == TAIRA_NETWORK_PREFIX:
            raise ValueError("production signer config must not use the Taira chain discriminant")

    if not public_key_role_ok(torii_url, private_key) or not public_key_role_ok(network_id, private_key):
        raise ValueError("invalid public signer endpoint or network")
    if isinstance(public_key, str) and looks_like_placeholder(public_key):
        warnings.append(f"public key in {config_label} still uses placeholder content")
        public_key = None
    if isinstance(private_key, str) and looks_like_placeholder(private_key):
        warnings.append(f"private key in {config_label} still uses placeholder content")
        private_key = None
    if environment in PUBLIC_MUTATION_ENVIRONMENTS and torii_url and looks_like_reserved_public_endpoint(torii_url):
        warnings.append(f"torii_url in {config_label} still uses placeholder or local endpoint content")
        torii_url = None

    authority = authority_override
    if public_key:
        if chain_discriminant is None:
            derived_authority, warning = derive_authority_from_public_key(
                str(public_key), environment
            )
        else:
            derived_authority, warning = derive_authority_from_public_key(
                str(public_key), environment, chain_discriminant
            )
        if warning:
            warnings.append(warning)
        if authority_override is not None:
            if derived_authority is None:
                raise ValueError(
                    "authority override cannot be verified against the configured signer public key"
                )
            if authority_override != derived_authority:
                raise ValueError("authority override does not match the configured signer public key")
        authority = derived_authority

    if authority is None:
        warnings.append(
            "no authority configured; provide --authority ENV=I105... or use a signer config that can be derived"
        )

    return SignerBinding(
        environment=environment,
        config_path=resolved_path,
        authority=authority,
        torii_url=torii_url,
        network_id=str(network_id),
        private_key=str(private_key) if private_key else None,
        public_key=str(public_key) if public_key else None,
        basic_auth=basic_auth,
        warnings=warnings,
        source=source,
        chain_discriminant=chain_discriminant,
    )


def build_signer_bindings(
    repo_root: Path,
    signer_assignments: dict[str, str],
    authority_assignments: dict[str, str],
    *,
    auto_discover: bool,
) -> dict[str, SignerBinding]:
    discovered_configs: dict[str, Path] = {}
    if auto_discover:
        for environment, candidate in candidate_default_signer_configs(repo_root).items():
            if environment in signer_assignments:
                continue
            if config_supports_autodiscovery(candidate, environment, repo_root):
                discovered_configs[environment] = candidate

    environments = set(discovered_configs) | set(signer_assignments) | set(authority_assignments)
    signers: dict[str, SignerBinding] = {}
    for environment in sorted(environments):
        explicit_path = signer_assignments.get(environment)
        config_path = explicit_path or (
            str(discovered_configs[environment]) if environment in discovered_configs else None
        )
        if explicit_path:
            source = "explicit"
        elif config_path is not None:
            source = "auto"
        else:
            source = "authority"
        signers[environment] = load_signer_binding(
            environment=environment,
            config_path=config_path,
            authority_override=authority_assignments.get(environment),
            source=source,
            repo_root=repo_root,
        )
    return signers


class ContractConsoleState:
    def __init__(self, repo_root: Path, signers: dict[str, SignerBinding]) -> None:
        self.repo_root = repo_root
        self.deployments_root = repo_root / "deployments"
        self.ui_root = repo_root / "ui" / "contract_console"
        self.signers = signers

    def list_environments(self) -> list[str]:
        if not self.deployments_root.exists():
            return []
        return sorted(
            entry.name
            for entry in self.deployments_root.iterdir()
            if entry.is_dir() and not entry.name.startswith(".")
        )

    def load_environment(self, environment: str) -> dict[str, Any]:
        env_root = self.deployments_root / environment
        if not env_root.is_dir():
            raise KeyError(f"unknown deployment environment: {environment}")

        chain_latest = safe_read_json(env_root / "chain.latest.json")
        chain_fingerprint: dict[str, Any] | None = None
        if isinstance(chain_latest, dict):
            chain_fingerprint = dict(chain_latest)

        record_map: dict[str, dict[str, Any]] = {}
        record_sources: dict[str, dict[str, Any]] = {}
        required_contract_keys = set(required_contract_keys_from_repo(self.repo_root))
        for path in sorted(env_root.glob("*.deploy.json")):
            parsed = safe_read_json(path)
            if not isinstance(parsed, dict):
                continue
            record_key = nonempty_string(parsed.get("contract_key"))
            if not record_key:
                continue
            if path.name != f"{record_key}.deploy.json":
                continue
            if required_contract_keys and record_key not in required_contract_keys:
                continue
            manifest_path = env_root / f"{record_key}.manifest.json"
            manifest = safe_read_json(manifest_path)
            if not deployment_record_matches_catalog_evidence(
                parsed,
                manifest,
                environment,
                record_key,
                chain_fingerprint,
            ):
                continue
            record_map[record_key] = parsed
            record_sources[record_key] = {"source": "deploy_record", "deployment_path": path}

        records = sorted(
            record_map.values(),
            key=lambda item: item["contract_key"],
        )

        contracts: list[dict[str, Any]] = []
        for record in records:
            contract_key = record["contract_key"]
            manifest_path = env_root / f"{contract_key}.manifest.json"
            source = record_sources.get(contract_key) or {}
            deployment_path = source.get("deployment_path")
            manifest = safe_read_json(manifest_path) if manifest_path else None
            entrypoints = sanitize_manifest_entrypoints(manifest if isinstance(manifest, dict) else None)
            contracts.append(
                {
                    "contract_key": contract_key,
                    "evidence_source": source.get("source"),
                    "contract_source": catalog_display_record_path(record.get("contract_source"), self.repo_root),
                    "contract_alias": record["contract_alias"],
                    "contract_address": record["contract_address"],
                    "dataspace_alias": record["dataspace_alias"],
                    "dataspace_id": record["dataspace_id"],
                    "deploy_nonce": record.get("deploy_nonce"),
                    "deploy_strategy": record.get("deploy_strategy"),
                    "code_hash_hex": record["code_hash_hex"],
                    "abi_hash_hex": record["abi_hash_hex"],
                    "commit_deployment_tx_hash": record["response"]["receipt"]["commit"]["hash"],
                    "deployment_path": catalog_display_path(
                        deployment_path if isinstance(deployment_path, Path) else None,
                        self.repo_root,
                    ),
                    "manifest_path": catalog_display_path(manifest_path, self.repo_root),
                    "entrypoints": entrypoints,
                }
            )

        signer = self.signers.get(environment) or SignerBinding(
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
        deployment_torii_url = normalize_torii_url(chain_fingerprint.get("torii_url") if chain_fingerprint else None)
        effective_torii_url = deployment_torii_url or signer.torii_url
        torii_url_source = "deployment" if deployment_torii_url else ("signer" if signer.torii_url else "none")
        mutation_policy = mutation_policy_for_environment(environment)
        warnings = [redact_local_warning_paths(warning) for warning in signer.warnings]
        torii_binding_valid = True
        if deployment_torii_url:
            try:
                if environment == "production" and isinstance(chain_fingerprint, dict) \
                    and chain_fingerprint.get("chain") == TAIRA_CHAIN_ID:
                    raise ValueError("production deployment evidence identifies the canonical Taira chain")
                deployment_origin = url_origin(
                    deployment_torii_url,
                    require_https=environment == "production",
                    require_root=environment == "production",
                )
                deployment_host = (
                    urllib.parse.urlsplit(deployment_torii_url).hostname or ""
                ).lower().rstrip(".")
                if environment == "production" and (
                    deployment_host == "taira.sora.org"
                    or deployment_host.endswith(".taira.sora.org")
                ):
                    raise ValueError("production deployment evidence identifies Taira")
            except ValueError as exc:
                torii_binding_valid = False
                effective_torii_url = None
                warnings.append(f"deployment Torii URL is unsafe: {exc}")
                deployment_origin = ""
        else:
            deployment_origin = ""
        if deployment_torii_url and signer.torii_url:
            try:
                signer_origin = url_origin(
                    signer.torii_url,
                    require_https=environment == "production" or signer.basic_auth is not None,
                    require_root=environment == "production",
                )
            except ValueError as exc:
                signer_origin = ""
                torii_binding_valid = False
                effective_torii_url = None
                warnings.append(f"signer Torii URL is unsafe: {exc}")
            if deployment_origin != signer_origin:
                torii_binding_valid = False
                effective_torii_url = None
                warnings.append("signer config Torii origin differs from deployment; refusing proxy requests")
        # A placeholder endpoint can be discarded after loading the credentials.
        # Deployment metadata alone cannot authorize a recipient for them.
        if signer.basic_auth is not None and not signer.torii_url:
            torii_binding_valid = False
            effective_torii_url = None
            warnings.append("Basic Auth requires a configured signer Torii origin; refusing proxy requests")

        return {
            "name": environment,
            "torii_url": effective_torii_url,
            "torii_url_source": torii_url_source,
            "torii_binding_valid": torii_binding_valid,
            "mutation_policy": mutation_policy,
            "chain_fingerprint": chain_fingerprint,
            "contracts": contracts,
            "signer": {
                **signer_snapshot(signer),
                "warnings": warnings,
            },
        }

    def load_catalog(self) -> dict[str, Any]:
        environments = [self.load_environment(name) for name in self.list_environments()]
        return {
            "generated_at": utc_timestamp(),
            "repo_name": self.repo_root.name,
            "repo_root": self.repo_root.name,
            "environments": environments,
        }

    def resolve_environment(self, environment: str) -> tuple[dict[str, Any], SignerBinding]:
        loaded = self.load_environment(environment)
        signer = self.signers.get(environment) or SignerBinding(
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
        return loaded, with_profile_guards(signer, self.signers)

    def resolve_contract(self, environment: str, contract_key: str) -> tuple[dict[str, Any], dict[str, Any], SignerBinding]:
        env_record, signer = self.resolve_environment(environment)
        for contract in env_record.get("contracts") or []:
            if contract.get("contract_key") == contract_key:
                return env_record, contract, signer
        raise KeyError(f"contract {contract_key} is not deployed in environment {environment}")


def _unique_request_fields(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("request JSON contains a duplicate field")
        result[key] = value
    return result


def parse_request_body(handler: BaseHTTPRequestHandler) -> dict[str, Any]:
    content_length_header = handler.headers.get("Content-Length") or "0"
    try:
        content_length = int(content_length_header)
    except ValueError as exc:
        raise ValueError("invalid Content-Length header") from exc
    if content_length < 0:
        raise ValueError("invalid Content-Length header")
    if content_length > MAX_REQUEST_BODY_BYTES:
        raise ValueError(f"request body exceeds {MAX_REQUEST_BODY_BYTES} byte limit")
    if content_length and not json_request_content_type_allowed(handler.headers.get("Content-Type")):
        raise ValueError("Content-Type must be application/json or application/*+json")
    raw = handler.rfile.read(content_length) if content_length else b"{}"
    try:
        decoded = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"invalid UTF-8 request body: {exc}") from exc
    try:
        parsed = json.loads(decoded, object_pairs_hook=_unique_request_fields)
    except json.JSONDecodeError as exc:
        raise ValueError(f"invalid JSON body: {exc}") from exc
    except RecursionError as exc:
        raise ValueError("invalid JSON body: nesting is too deep") from exc
    if not isinstance(parsed, dict):
        raise ValueError("request body must be a JSON object")
    for field in ("environment", "authority"):
        if field in parsed:
            selector = parsed[field]
            if not isinstance(selector, str) or not selector or selector != selector.strip():
                raise ValueError(f"request {field} must be a non-empty string without surrounding whitespace")
    if json_depth_exceeds(parsed, MAX_BROWSER_JSON_DEPTH):
        raise ValueError(f"request body nesting exceeds {MAX_BROWSER_JSON_DEPTH} levels")
    return parsed


def json_request_content_type_allowed(content_type: str | None) -> bool:
    if not content_type:
        return False
    media_type = content_type.split(";", 1)[0].strip().lower()
    return media_type == "application/json" or (
        media_type.startswith("application/") and media_type.endswith("+json")
    )


def json_depth_exceeds(value: Any, max_depth: int) -> bool:
    stack: list[tuple[Any, int]] = [(value, 1)]
    while stack:
        current, depth = stack.pop()
        if depth > max_depth:
            return True
        if isinstance(current, dict):
            stack.extend((entry, depth + 1) for entry in current.values())
        elif isinstance(current, list):
            stack.extend((entry, depth + 1) for entry in current)
    return False


def read_limited_text(response: Any, max_bytes: int = MAX_UPSTREAM_RESPONSE_BYTES) -> str:
    body = response.read(max_bytes + 1)
    if len(body) > max_bytes:
        raise OSError(f"upstream response exceeds {max_bytes} byte limit")
    return body.decode("utf-8", errors="replace")


def _response_credential_tokens(
    basic_auth: tuple[str, str] | None,
    request_payload: dict[str, Any] | None,
    canonical_headers: dict[str, str] | None = None,
) -> set[str]:
    """Return exact secret encodings that an upstream response must never echo."""

    tokens: set[str] = set()
    if basic_auth is not None:
        login, password = basic_auth
        joined = f"{login}:{password}"
        encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
        tokens.update({password, joined, encoded, f"Basic {encoded}"})
    if canonical_headers is not None:
        for header in ("X-Iroha-Signature", "X-Iroha-Nonce"):
            value = canonical_headers.get(header)
            if value:
                tokens.add(value)
    # Detached submissions carry signing material in the outer envelope.
    # A preparation can legitimately return a new transaction payload.
    if request_payload is not None:
        for key, value in request_payload.items():
            if _normalized_request_key(key) in LARGE_SIGNING_REQUEST_KEYS and isinstance(value, str) and value:
                tokens.add(value)

    def visit(value: Any, *, sensitive: bool = False) -> None:
        if isinstance(value, dict):
            for key, entry in value.items():
                visit(entry, sensitive=sensitive or sensitive_request_key(str(key)))
        elif isinstance(value, list):
            for entry in value:
                visit(entry, sensitive=sensitive)
        elif sensitive and isinstance(value, str) and value:
            tokens.add(value)

    visit(request_payload)
    encoded_tokens = set(tokens)
    for token in tokens:
        encoded_tokens.add(json.dumps(token, ensure_ascii=True)[1:-1])
        encoded_tokens.add(urllib.parse.quote(token, safe=""))
        encoded_tokens.add(base64.b64encode(token.encode("utf-8")).decode("ascii"))
    return {token for token in encoded_tokens if token}


def _credential_scan_tree(response_text: str) -> Any:
    """Keep every decoded object key and value, including overwritten entries."""
    try:
        return json.loads(
            response_text,
            object_pairs_hook=lambda pairs: [item for pair in pairs for item in pair],
        )
    except json.JSONDecodeError:
        # Non-JSON replies still go through the raw-text checks.
        return None
    except (RecursionError, ValueError):
        raise OSError("upstream JSON exceeds credential scan limits") from None


def _decoded_credential_echo(decoded: Any, tokens: set[str]) -> bool:
    pending = [decoded]
    while pending:
        current = pending.pop()
        if isinstance(current, dict):
            for key, value in current.items():
                pending.append(value)
                pending.append(key)
        elif isinstance(current, list):
            pending.extend(current)
        elif isinstance(current, str) and any(token in current for token in tokens):
            return True
    return False


def require_basic_free(basic_auth: tuple[str, str], raw: bytes) -> None:
    """Reject Basic credentials visible in any contiguous fragment of a field."""
    if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:
        raise OSError("upstream response could not be scanned")
    login, password = basic_auth
    try:
        assert_output_has_no_credentials(
            raw,
            {"account": {}, "basic_auth": {"web_login": login, "password": password}},
            secret_files=[],
            protect_prefixes=True,
        )
    except (ConfigError, ValueError):
        raise OSError("upstream response contained credential material and was suppressed") from None


def require_json_basic_free(basic_auth: tuple[str, str], encoded_payload: bytes) -> None:
    """Check Basic credentials in serialized JSON and the strings exposed by decoding."""
    require_basic_free(basic_auth, encoded_payload)
    if b"\\" in encoded_payload:
        require_basic_free(basic_auth, _decode_output_escapes(encoded_payload))


def require_basic_request_free(
    basic_auth: tuple[str, str],
    request_url: str = "",
    accept: str = "",
    encoded_payload: bytes | None = None,
) -> None:
    """Keep Basic credentials confined to the Authorization header."""
    try:
        if request_url:
            require_basic_free(basic_auth, request_url.encode("utf-8"))
            require_basic_free(basic_auth, urllib.parse.unquote_to_bytes(request_url))
            require_basic_free(basic_auth, urllib.parse.unquote_to_bytes(request_url.replace("+", " ")))
        if accept:
            require_basic_free(basic_auth, accept.encode("utf-8"))
        if encoded_payload is not None:
            require_json_basic_free(basic_auth, encoded_payload)
    except (OSError, UnicodeEncodeError):
        raise ValueError("Basic credentials are not allowed in Torii request fields") from None


def reject_upstream_credential_echo(
    response_text: str,
    *,
    basic_auth: tuple[str, str] | None,
    request_payload: dict[str, Any] | None,
    canonical_headers: dict[str, str] | None = None,
    content_type: str | None = None,
    signer: SignerBinding | None = None,
) -> None:
    try:
        require_json_seed_free(signer, response_text.encode("utf-8"))
        require_seed_free(signer, (content_type or "").encode("utf-8"))
    except UnicodeEncodeError:
        raise OSError("upstream response could not be scanned") from None
    tokens = _response_credential_tokens(basic_auth, request_payload, canonical_headers)
    logins = protected_logins(signer, basic_auth)
    for login in logins:
        if login != basic_auth:
            tokens.update(_response_credential_tokens(login, None))
    for token in tokens:
        if token in response_text or token in (content_type or ""):
            raise OSError("upstream response contained credential material and was suppressed")
    # JSON escapes can conceal a token until build_proxy_result decodes the text.
    if tokens and _decoded_credential_echo(_credential_scan_tree(response_text), tokens):
        raise OSError("upstream response contained credential material and was suppressed")
    # Check diagnostics, incomplete JSON and MIME parameters as separate
    # byte strings. Do not join independent response fields.
    if tokens:
        for text in (response_text, content_type or ""):
            try:
                decoded = _decode_output_escapes(text.encode("utf-8"))
                if any(token.encode("utf-8") in decoded for token in tokens):
                    raise OSError("upstream response contained credential material and was suppressed")
            except UnicodeEncodeError:
                raise OSError("upstream response could not be scanned") from None
    for login in logins:
        require_json_basic_free(login, response_text.encode("utf-8"))
        require_basic_free(login, (content_type or "").encode("utf-8"))


class NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Return upstream redirects to the console without issuing a second request."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):  # type: ignore[no-untyped-def]
        return None


INCOMPLETE_FANOUT_HEADERS = (
    "x-iroha-fanout-routes-failed",
    "x-iroha-fanout-routes-denied",
    "x-iroha-fanout-routes-unavailable",
    "x-iroha-fanout-routes-not-found",
)


def reject_incomplete_fanout_response(status: int, headers: object) -> None:
    """Reject a successful Torii response whose routed read is incomplete."""

    if not 200 <= status < 300:
        return
    get_all = getattr(headers, "get_all", None)
    get_one = getattr(headers, "get", None)
    incomplete: list[str] = []
    for name in INCOMPLETE_FANOUT_HEADERS:
        if callable(get_all):
            values = get_all(name) or []
        elif callable(get_one):
            value = get_one(name)
            values = [] if value is None else [value]
        else:
            values = []
        for raw_value in values:
            value = str(raw_value).strip()
            if re.fullmatch(r"0|[1-9][0-9]*", value) is None:
                incomplete.append(f"{name}=invalid")
            elif value != "0":
                incomplete.append(f"{name}=nonzero")
    if incomplete:
        raise OSError("incomplete Torii routed response: " + ", ".join(incomplete))


def proxy_torii_request(
    torii_url: str,
    path: str,
    *,
    method: str,
    payload: dict[str, Any] | None,
    query: dict[str, Any] | None,
    basic_auth: tuple[str, str] | None,
    timeout: int,
    accept: str = "application/json",
    canonical_signer: SignerBinding | None = None,
    environment: str | None = None,
) -> tuple[int, str, str | None]:
    configured_origin = url_origin(
        torii_url,
        require_https=basic_auth is not None,
        require_root=True,
    )
    parsed_path = urllib.parse.urlsplit(path)
    if (
        not path.startswith("/")
        or path.startswith("//")
        or parsed_path.scheme
        or parsed_path.netloc
        or parsed_path.query
        or parsed_path.fragment
        or "\\" in path
    ):
        raise ValueError("upstream Torii path must be a root-relative path without query or fragment")
    request_url = f"{torii_url.rstrip('/')}{path}"
    if url_origin(request_url, require_https=basic_auth is not None) != configured_origin:
        raise ValueError("upstream request escaped the configured Torii origin")
    query_string = encoded_query(query)
    if query_string:
        request_url = f"{request_url}?{query_string}"

    encoded_payload = (
        json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
        if payload is not None
        else None
    )
    require_seed_free(canonical_signer, request_url.encode("utf-8"))
    require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(request_url))
    require_seed_free(canonical_signer, urllib.parse.unquote_to_bytes(request_url.replace("+", " ")))
    require_seed_free(canonical_signer, accept.encode("utf-8"))
    if basic_auth:
        require_seed_free(canonical_signer, f"{basic_auth[0]}:{basic_auth[1]}".encode("utf-8"))
    for login in protected_logins(canonical_signer, basic_auth):
        require_basic_request_free(login, request_url, accept, encoded_payload)
    headers = {
        "Accept": accept,
    }
    if payload is not None:
        headers["Content-Type"] = "application/json"
    canonical_headers: dict[str, str] = {}
    if path in CANONICAL_ACCOUNT_AUTH_PATHS:
        if method.upper() != "POST" or encoded_payload is None:
            raise ValueError("canonical account-authenticated Torii routes require a JSON POST body")
        if query_string:
            raise ValueError("canonical account-authenticated Torii routes do not accept query parameters")
        if canonical_signer is None:
            raise ValueError(
                f"canonical account request authentication is required for upstream route {path}"
            )
        require_bound_payload_signer(canonical_signer, environment, payload)
        canonical_headers = canonical_account_request_headers(
            canonical_signer,
            method=method,
            request_url=request_url,
            body=encoded_payload,
        )
        headers.update(canonical_headers)
    elif encoded_payload is not None:
        require_json_seed_free(canonical_signer, encoded_payload)
    request = urllib.request.Request(
        url=request_url,
        data=encoded_payload,
        method=method,
        headers=headers,
    )
    if basic_auth:
        token = base64.b64encode(f"{basic_auth[0]}:{basic_auth[1]}".encode("utf-8")).decode("ascii")
        request.add_header("Authorization", f"Basic {token}")

    opener = urllib.request.build_opener(NoRedirectHandler())
    try:
        with opener.open(request, timeout=timeout) as response:
            reject_incomplete_fanout_response(response.status, response.headers)
            body = read_limited_text(response)
            content_type = response.headers.get("Content-Type")
            reject_upstream_credential_echo(
                body,
                basic_auth=basic_auth,
                request_payload=payload,
                canonical_headers=canonical_headers,
                content_type=content_type,
                signer=canonical_signer,
            )
            return response.status, body, content_type
    except urllib.error.HTTPError as exc:
        try:
            body = read_limited_text(exc)
            content_type = exc.headers.get("Content-Type")
            reject_upstream_credential_echo(
                body,
                basic_auth=basic_auth,
                request_payload=payload,
                canonical_headers=canonical_headers,
                content_type=content_type,
                signer=canonical_signer,
            )
            return exc.code, body, content_type
        finally:
            exc.close()


def decode_json_maybe(response_text: str) -> Any:
    if not response_text:
        return None
    try:
        parsed = json.loads(response_text)
    except (json.JSONDecodeError, RecursionError):
        return None
    if json_depth_exceeds(parsed, MAX_BROWSER_JSON_DEPTH):
        return None
    return parsed


def query_dict_from_pairs(pairs: dict[str, list[str]]) -> dict[str, str | list[str]]:
    normalized: dict[str, str | list[str]] = {}
    for key, values in pairs.items():
        filtered = [value for value in values if value != ""]
        if not filtered:
            continue
        normalized[key] = filtered if len(filtered) > 1 else filtered[0]
    return normalized


def parse_bounded_query(raw_query: str) -> dict[str, list[str]]:
    if len(raw_query) > MAX_BROWSER_QUERY_STRING_CHARS:
        raise ValueError(f"query string exceeds {MAX_BROWSER_QUERY_STRING_CHARS} character limit")
    try:
        return urllib.parse.parse_qs(
            raw_query,
            keep_blank_values=False,
            max_num_fields=MAX_BROWSER_QUERY_FIELDS,
        )
    except ValueError as exc:
        raise ValueError(f"query string has too many fields (max {MAX_BROWSER_QUERY_FIELDS})") from exc


def first_query_value(values: list[str] | None) -> str | None:
    if not values:
        return None
    for value in values:
        if value != "":
            return value
    return None


def bounded_int_query_value(
    pairs: dict[str, list[str]],
    key: str,
    *,
    default: int,
    cap: int,
    minimum: int,
) -> str:
    raw_value = first_query_value(pairs.get(key))
    try:
        value = int(str(raw_value).strip()) if raw_value is not None else default
    except ValueError:
        value = default
    if value < minimum:
        value = default
    return str(min(value, cap))


def normalize_browser_gas_limit(value: Any) -> int:
    if value in (None, ""):
        return DEFAULT_GAS_LIMIT
    if isinstance(value, bool):
        raise ValueError("gas_limit must be an integer")
    if isinstance(value, int):
        gas_limit = value
    elif isinstance(value, str):
        normalized = value.strip()
        if not re.fullmatch(r"[+-]?\d+", normalized):
            raise ValueError("gas_limit must be an integer")
        gas_limit = int(normalized)
    else:
        raise ValueError("gas_limit must be an integer")
    if gas_limit < 1 or gas_limit > MAX_BROWSER_GAS_LIMIT:
        raise ValueError(f"gas_limit must be between 1 and {MAX_BROWSER_GAS_LIMIT}")
    return gas_limit


def bounded_read_proxy_query(
    upstream_path: str,
    pairs: dict[str, list[str]],
) -> dict[str, str | list[str]]:
    allowed_keys = READ_PROXY_ALLOWED_QUERY_KEYS.get(upstream_path)
    if allowed_keys is None and (
        upstream_path.startswith("/v1/sccp/messages/")
        or upstream_path.startswith("/v1/assets/definitions/")
    ):
        allowed_keys = set()
    query_pairs = {
        key: list(values)
        for key, values in pairs.items()
        if allowed_keys is None or key in allowed_keys
    }
    limit_config = READ_PROXY_LIMITS.get(upstream_path)
    if limit_config is None:
        return query_dict_from_pairs(query_pairs)

    query_pairs["limit"] = [
        bounded_int_query_value(
            query_pairs,
            "limit",
            default=int(limit_config["default"]),
            cap=int(limit_config["cap"]),
            minimum=1,
        )
    ]
    # Forward native continuation tokens verbatim. Torii validates their contents.
    for field in ("before", "cursor"):
        if field in query_pairs:
            values = query_pairs[field]
            if len(values) != 1 or not re.fullmatch(r"[!-~]{1,4096}", values[0]):
                raise ValueError(f"{field} must be a single non-empty ASCII cursor")
    if "direction" in query_pairs and query_pairs["direction"] not in (["outbound"], ["inbound"]):
        raise ValueError("direction must be outbound or inbound")
    if "network" in query_pairs:
        values = query_pairs["network"]
        if len(values) != 1 or values[0] not in {
            "ethereum-mainnet", "bsc-mainnet", "ton-mainnet", "ton-testnet",
        }:
            raise ValueError("network must be a canonical SCCP network name")
    return query_dict_from_pairs(query_pairs)


def bounded_status_proxy_query(pairs: dict[str, list[str]]) -> tuple[dict[str, str], str | None]:
    tx_hash_hex = urllib.parse.unquote(str(first_query_value(pairs.get("hash")) or "").strip())
    if not tx_hash_hex:
        return {}, "hash is required"
    if LOWER_NONZERO_HASH_RE.fullmatch(tx_hash_hex) is None or set(tx_hash_hex) == {"0"}:
        return {}, "hash must be a nonzero lowercase 32-byte hexadecimal transaction hash"
    scope = urllib.parse.unquote(str(first_query_value(pairs.get("scope")) or "global").strip())
    if scope not in PIPELINE_STATUS_SCOPES:
        return {}, "scope must be local or global"
    return {"hash": tx_hash_hex, "scope": scope}, None


def normalize_sccp_message_id(raw_message_id: str) -> tuple[str | None, str | None]:
    message_id = urllib.parse.unquote(str(raw_message_id or "").strip())
    if not message_id:
        return None, "message_id is required"
    if LOWER_NONZERO_HASH_RE.fullmatch(message_id) is None or set(message_id) == {"0"}:
        return None, "message_id must be a nonzero lowercase 32-byte hexadecimal SCCP message id"
    return message_id, None


def normalize_asset_definition_selector(raw_selector: str) -> tuple[str | None, str | None]:
    try:
        selector = urllib.parse.unquote(str(raw_selector or ""), errors="strict")
    except UnicodeDecodeError:
        return None, "asset definition selector must be valid UTF-8"
    if not selector or selector != selector.strip():
        return None, "asset definition selector is required"
    if len(selector) > MAX_ASSET_DEFINITION_SELECTOR_CHARS:
        return None, (
            "asset definition selector must be at most "
            f"{MAX_ASSET_DEFINITION_SELECTOR_CHARS} characters"
        )
    if any(ord(char) < 0x20 or ord(char) == 0x7F for char in selector):
        return None, "asset definition selector must not contain control characters"
    if "/" in selector or "\\" in selector:
        return None, "asset definition selector must be one path segment"
    return selector, None


def encoded_query(query: dict[str, Any] | None) -> str:
    if not query:
        return ""
    items: list[tuple[str, str]] = []
    for key, raw_value in query.items():
        values = raw_value if isinstance(raw_value, (list, tuple)) else [raw_value]
        for value in values:
            if value in (None, ""):
                continue
            items.append((key, str(value)))
    return urllib.parse.urlencode(items, doseq=True)


def signer_snapshot(signer: SignerBinding) -> dict[str, Any]:
    return {
        "configured": signer.configured,
        "config_path": signer.config_path.name if signer.config_path else None,
        "authority": signer.authority,
        "torii_url": signer.torii_url,
        "network_id": signer.network_id,
        "chain_discriminant": signer.chain_discriminant,
        "call_enabled": signer.can_call,
        "basic_auth_configured": signer.basic_auth is not None,
        "source": signer_source_label(signer.source),
        "warnings": [redact_local_warning_paths(warning) for warning in signer.warnings],
    }


def signer_source_label(source: str) -> str:
    value = str(source or "none")
    if ":" not in value:
        return catalog_display_record_path(value, REPO_ROOT)
    prefix, detail = value.split(":", 1)
    if not detail:
        return prefix
    return f"{prefix}:{catalog_display_record_path(detail, REPO_ROOT)}"


def mutation_policy_for_environment(environment: str) -> dict[str, Any]:
    normalized_environment = environment.strip().lower()

    if normalized_environment == "local":
        return {
            "name": "local",
            "allowed": True,
            "requires_flag": False,
            "flag": None,
            "reason": "local environments permit signed mutations by default",
        }

    if normalized_environment in {"testnet", "production"}:
        flag = (
            "SORASWAP_ALLOW_PRODUCTION_MUTATIONS"
            if normalized_environment == "production"
            else "SORASWAP_ALLOW_TESTNET_MUTATIONS"
        )
        enabled = os.environ.get(flag) == "1"
        return {
            "name": normalized_environment or "testnet",
            "allowed": enabled,
            "requires_flag": True,
            "flag": flag,
            "reason": (
                "signed public-environment mutations are disabled until "
                f"{flag}=1 is exported before starting the console"
            ),
        }

    return {
        "name": "custom",
        "allowed": True,
        "requires_flag": False,
        "flag": None,
        "reason": "custom non-public environments may permit signed mutations",
    }


def migration_register_issues(repo_root: Path) -> list[str]:
    register_path = repo_root / "docs" / "parity" / "migration_register.md"
    rel_path = "docs/parity/migration_register.md"
    if not register_path.is_file() or register_path.stat().st_size == 0:
        return [f"{rel_path} is missing or empty"]

    ported_count = 0
    non_ported_rows: list[str] = []
    for line_number, line in enumerate(register_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.startswith("|"):
            continue
        if "| Status |" in line or "| --- |" in line:
            continue

        columns = [column.strip() for column in line.split("|")]
        row_status = columns[3] if len(columns) > 3 else ""
        if row_status == "ported":
            ported_count += 1
        elif row_status == "reference-only":
            continue
        else:
            non_ported_rows.append(f"line {line_number}: {line}")

    issues: list[str] = []
    if non_ported_rows:
        issues.append(
            f"{rel_path} still contains non-ported production rows: "
            + "; ".join(non_ported_rows)
        )
    if ported_count == 0:
        issues.append(f"{rel_path} must contain at least one ported production row")
    return issues


PUBLIC_DEPLOY_REQUIRED_PHASES = (
    "preflight",
    "compile",
    "nested_call_probe",
    "deploy",
    "bootstrap_contract_state",
    "deployment_records_snapshot",
)


def deploy_latest_phase_issues(deploy_latest: dict[str, Any]) -> list[str]:
    phases = deploy_latest.get("phases")
    missing_or_incomplete: list[str] = []
    for phase in PUBLIC_DEPLOY_REQUIRED_PHASES:
        phase_record = phases.get(phase) if isinstance(phases, dict) else None
        if not isinstance(phase_record, dict) or phase_record.get("status") != "completed":
            missing_or_incomplete.append(phase)

    issues: list[str] = []
    if missing_or_incomplete:
        issues.append(
            "deploy.latest.json has incomplete phases: "
            + ", ".join(missing_or_incomplete)
        )

    preflight = phases.get("preflight") if isinstance(phases, dict) else None
    preflight_detail = preflight.get("detail") if isinstance(preflight, dict) else None
    signer_ready_check = (
        preflight_detail.get("signer_ready_check") if isinstance(preflight_detail, dict) else None
    )
    if (
        not isinstance(signer_ready_check, dict)
        or signer_ready_check.get("status") != "completed"
        or signer_ready_check.get("debug_bypass_env") is not None
    ):
        issues.append("deploy.latest.json preflight did not prove signer readiness without debug bypass")
    return issues


def artifact_diagnostic_issues(label: str, evidence: Any) -> list[str]:
    issues: list[str] = []
    if contains_local_diagnostic_path(evidence):
        issues.append(f"{label} contains raw local path diagnostics")
    if contains_sensitive_diagnostic_value(evidence):
        issues.append(f"{label} contains unredacted sensitive diagnostics")
    return issues


def public_preflight_health_diagnostic_issues(preflight_endpoint: Any) -> list[str]:
    issues: list[str] = []

    if not isinstance(preflight_endpoint, dict):
        issues.append("preflight.latest.json status endpoint health snapshot is not JSON-ready")
        issues.append("preflight.latest.json sumeragi endpoint health snapshot is not JSON-ready")
        return issues

    health_issues = preflight_endpoint.get("health_issues")
    if isinstance(health_issues, list):
        for health_issue in health_issues:
            if health_issue in (None, ""):
                continue
            issues.append(
                "preflight.latest.json health issue: "
                + redact_diagnostic_text(str(health_issue))
            )
    elif health_issues is not None:
        issues.append("preflight.latest.json health_issues must be an array")

    health = preflight_endpoint.get("health")
    if not isinstance(health, dict):
        issues.append("preflight.latest.json status endpoint health snapshot is not JSON-ready")
        issues.append("preflight.latest.json sumeragi endpoint health snapshot is not JSON-ready")
        return issues

    status_health = health.get("status")
    if not (
        isinstance(status_health, dict)
        and str(status_health.get("http_status")) == "200"
        and status_health.get("json_available") is True
    ):
        issues.append("preflight.latest.json status endpoint health snapshot is not JSON-ready")

    sumeragi_health = health.get("sumeragi")
    if not (
        isinstance(sumeragi_health, dict)
        and str(sumeragi_health.get("http_status")) == "200"
        and sumeragi_health.get("json_available") is True
    ):
        issues.append("preflight.latest.json sumeragi endpoint health snapshot is not JSON-ready")

    return issues


def public_preflight_mcp_ready(endpoint: Any) -> bool:
    if not isinstance(endpoint, dict) or str(endpoint.get("mcp_http_status")) != "200":
        return False
    mcp = endpoint.get("mcp")
    if not isinstance(mcp, dict):
        return False
    tool_count = mcp.get("tool_count")
    return bool(
        mcp.get("enabled") is True
        and mcp.get("metadata_valid") is True
        and mcp.get("protocol_version") == "2026-07-28"
        and nonempty_string(mcp.get("server_name"))
        and nonempty_string(mcp.get("server_version"))
        and isinstance(tool_count, int)
        and not isinstance(tool_count, bool)
        and tool_count > 0
        and nonempty_string(mcp.get("toolset_version"))
    )


def public_preflight_and_probe_issues(
    env_root: Path,
    environment: str,
    chain_latest: dict[str, Any],
) -> list[str]:
    issues: list[str] = []
    repo_root = env_root.parent.parent
    preflight = safe_read_json(env_root / "preflight.latest.json")
    probe = safe_read_json(env_root / "nested_call_probe.latest.json")

    if not isinstance(preflight, dict):
        issues.append(f"{environment}: missing deployments/{environment}/preflight.latest.json")
    else:
        preflight_label = str((env_root / "preflight.latest.json").relative_to(repo_root))
        for issue in artifact_diagnostic_issues(preflight_label, preflight):
            issues.append(f"{environment}: {issue}")
        if not has_generated_at(preflight):
            issues.append(f"{environment}: preflight.latest.json is missing generated_at")
        if preflight.get("target_environment") != environment:
            issues.append(
                f"{environment}: preflight.latest.json must record target_environment {environment}"
            )
        preflight_chain = preflight.get("chain")
        preflight_fingerprint = (
            preflight_chain.get("fingerprint") if isinstance(preflight_chain, dict) else None
        )
        preflight_probe = preflight.get("nested_call_probe")
        signer = preflight.get("signer")
        preflight_environment = preflight.get("environment")
        preflight_endpoint = preflight.get("endpoint")
        readiness_ok = bool(
            preflight.get("status") == "ready"
            and preflight.get("blockers") == []
            and preflight.get("warnings") == []
            and isinstance(preflight_environment, dict)
            and preflight_environment.get("mutations_allowed") is True
            and preflight_environment.get("oracle_client_config_present") is True
            and preflight_environment.get("oracle_client_config_valid") is True
            and preflight_environment.get("oracle_account_derivable") is True
            and preflight_environment.get("oracle_account_distinct") is True
            and nonempty_string(preflight_environment.get("oracle_client_config_source"))
            and isinstance(preflight_endpoint, dict)
            and public_preflight_mcp_ready(preflight_endpoint)
            and preflight_endpoint.get("health_issues") == []
            and isinstance(preflight_endpoint.get("health"), dict)
            and isinstance(preflight_endpoint["health"].get("status"), dict)
            and str(preflight_endpoint["health"]["status"].get("http_status")) == "200"
            and preflight_endpoint["health"]["status"].get("json_available") is True
            and isinstance(preflight_endpoint["health"].get("sumeragi"), dict)
            and str(preflight_endpoint["health"]["sumeragi"].get("http_status")) == "200"
            and preflight_endpoint["health"]["sumeragi"].get("json_available") is True
            and isinstance(preflight_chain, dict)
            and preflight_chain.get("fingerprint_available") is True
            and preflight_chain.get("saved_snapshot_exists") is True
            and preflight_chain.get("saved_snapshot_matches") is True
            and preflight_chain.get("saved_snapshot_environment") == environment
            and isinstance(preflight_fingerprint, dict)
            and chain_fingerprint_matches_chain(preflight_fingerprint, chain_latest)
            and isinstance(preflight_probe, dict)
            and preflight_probe.get("latest_exists") is True
            and preflight_probe.get("matches_current_chain") is True
            and preflight_probe.get("supported") is True
            and isinstance(signer, dict)
            and signer.get("authority_derivable") is True
            and signer.get("account_exists") is True
            and signer.get("assets_query_available") is True
            and positive_decimalish(signer.get("fee_balance"))
        )
        if not readiness_ok:
            issues.append(f"{environment}: preflight.latest.json is not ready for the current chain")
        if preflight.get("status") == "ready" or isinstance(preflight_endpoint, dict):
            for health_issue in public_preflight_health_diagnostic_issues(preflight_endpoint):
                issues.append(f"{environment}: {health_issue}")

    if not isinstance(probe, dict):
        issues.append(f"{environment}: missing deployments/{environment}/nested_call_probe.latest.json")
    else:
        probe_label = str((env_root / "nested_call_probe.latest.json").relative_to(repo_root))
        for issue in artifact_diagnostic_issues(probe_label, probe):
            issues.append(f"{environment}: {issue}")
        if not has_generated_at(probe):
            issues.append(f"{environment}: nested_call_probe.latest.json is missing generated_at")
        if probe.get("environment") != environment:
            issues.append(
                f"{environment}: nested_call_probe.latest.json does not identify selected environment {environment}"
            )
        probe_chain = probe.get("chain_fingerprint")
        if not isinstance(probe_chain, dict) or not chain_fingerprint_matches_chain(probe_chain, chain_latest):
            issues.append(f"{environment}: nested_call_probe.latest.json does not match chain.latest.json")
        if probe.get("supported") is not True:
            summary = nonempty_string(probe.get("summary"))
            suffix = f": {summary}" if summary else ""
            issues.append(f"{environment}: nested_call_probe.latest.json is not supported{suffix}")

    if isinstance(preflight, dict) and isinstance(probe, dict):
        preflight_generated_at = generated_at_value(preflight)
        probe_generated_at = generated_at_value(probe)
        if preflight_generated_at and probe_generated_at and preflight_generated_at < probe_generated_at:
            issues.append(
                f"{environment}: preflight.latest.json is older than nested_call_probe.latest.json"
            )

    return issues


def public_deployment_evidence_issues(repo_root: Path, environment: str) -> list[str]:
    env_root = repo_root / "deployments" / environment
    issues: list[str] = []
    issues.extend(migration_register_issues(repo_root))
    required_contract_keys = required_contract_keys_from_repo(repo_root)
    if not required_contract_keys:
        issues.append(f"{environment}: no Kotodama contracts found under contracts/")

    chain_latest = safe_read_json(env_root / "chain.latest.json")
    if not isinstance(chain_latest, dict):
        issues.append(f"{environment}: missing deployments/{environment}/chain.latest.json")
        return issues
    for issue in artifact_diagnostic_issues(
        str((env_root / "chain.latest.json").relative_to(repo_root)),
        chain_latest,
    ):
        issues.append(f"{environment}: {issue}")

    chain_id, block_1_hash = chain_identity(chain_latest)
    missing_chain_fields = []
    if not nonempty_string(chain_latest.get("torii_url")):
        missing_chain_fields.append("torii_url")
    if not chain_id:
        missing_chain_fields.append("chain")
    if not block_1_hash:
        missing_chain_fields.append("block_1_hash")
    if missing_chain_fields:
        issues.append(
            f"{environment}: chain.latest.json must include {', '.join(missing_chain_fields)}"
        )
    if chain_latest.get("environment") != environment:
        issues.append(f"{environment}: chain.latest.json does not identify selected environment {environment}")
    if not has_generated_at(chain_latest):
        issues.append(f"{environment}: chain.latest.json is missing generated_at")
    issues.extend(public_preflight_and_probe_issues(env_root, environment, chain_latest))

    contracts_latest = safe_read_json(env_root / "contracts.latest.json")
    checked_deploy_record_paths: set[Path] = set()
    checked_manifest_paths: set[Path] = set()
    if not isinstance(contracts_latest, dict):
        issues.append(f"{environment}: missing deployments/{environment}/contracts.latest.json")
    else:
        if set(contracts_latest) != CONTRACTS_SNAPSHOT_FIELDS:
            issues.append(f"{environment}: contracts.latest.json does not match the current snapshot schema")
        if not current_chain_fingerprint_shape(contracts_latest.get("chain_fingerprint")):
            issues.append(
                f"{environment}: contracts.latest.json chain_fingerprint does not match the current schema"
            )
        for issue in artifact_diagnostic_issues(
            str((env_root / "contracts.latest.json").relative_to(repo_root)),
            contracts_latest,
        ):
            issues.append(f"{environment}: {issue}")
        if not has_generated_at(contracts_latest):
            issues.append(f"{environment}: contracts.latest.json is missing generated_at")
        if contracts_latest.get("status") != "completed":
            issues.append(f"{environment}: contracts.latest.json is not completed")
        if contracts_latest.get("environment") != environment:
            issues.append(f"{environment}: contracts.latest.json does not identify selected environment {environment}")
        contracts_chain = contracts_latest.get("chain_fingerprint")
        if not isinstance(contracts_chain, dict) or not chain_fingerprint_matches_chain(contracts_chain, chain_latest):
            issues.append(f"{environment}: contracts.latest.json does not match chain.latest.json")
        duplicate_contract_keys = contract_evidence_duplicate_keys(contracts_latest)
        if duplicate_contract_keys:
            issues.append(
                f"{environment}: contracts.latest.json contains duplicate contract snapshots: "
                f"{', '.join(duplicate_contract_keys)}"
            )
        contract_records = contract_evidence_records(contracts_latest)
        malformed_contract_keys = sorted(
            nonempty_string(item.get("contract_key")) or "<missing-contract-key>"
            for item in contracts_latest.get("contracts", [])
            if not current_deployment_record_shape(item)
        ) if isinstance(contracts_latest.get("contracts"), list) else ["<invalid-contracts-array>"]
        if malformed_contract_keys:
            issues.append(
                f"{environment}: contracts.latest.json contains records outside the current deployment schema: "
                f"{', '.join(malformed_contract_keys)}"
            )
        wrong_environment_contract_keys = sorted(
            key for key, record in contract_records.items() if record.get("environment") != environment
        )
        if wrong_environment_contract_keys:
            issues.append(
                f"{environment}: contracts.latest.json contains contract snapshots for the wrong environment: "
                f"{', '.join(wrong_environment_contract_keys)}"
            )
        missing_contract_keys = sorted(key for key in required_contract_keys if key not in contract_records)
        if missing_contract_keys:
            issues.append(
                f"{environment}: contracts.latest.json is missing required contract snapshots: "
                f"{', '.join(missing_contract_keys)}"
            )
        stale_contract_keys = sorted(key for key in contract_records if key not in required_contract_keys)
        if stale_contract_keys:
            issues.append(
                f"{environment}: contracts.latest.json contains stale or unknown contract snapshots: "
                f"{', '.join(stale_contract_keys)}"
            )
        for contract_key, expected_record in sorted(contract_records.items()):
            deploy_record_path = env_root / f"{contract_key}.deploy.json"
            manifest_path = env_root / f"{contract_key}.manifest.json"
            checked_deploy_record_paths.add(deploy_record_path)
            checked_manifest_paths.add(manifest_path)
            rel_path = deploy_record_path.relative_to(repo_root)
            manifest_rel_path = manifest_path.relative_to(repo_root)
            parsed = safe_read_json(deploy_record_path)
            if not isinstance(parsed, dict):
                issues.append(f"{environment}: missing {rel_path}")
                continue
            manifest = safe_read_json(manifest_path)
            if not isinstance(manifest, dict):
                issues.append(f"{environment}: missing {manifest_rel_path}")
                continue
            for issue in artifact_diagnostic_issues(str(rel_path), parsed):
                issues.append(f"{environment}: {issue}")
            for issue in artifact_diagnostic_issues(str(manifest_rel_path), manifest):
                issues.append(f"{environment}: {issue}")

            if not has_generated_at(manifest):
                issues.append(f"{environment}: {manifest_rel_path} is missing generated_at")

            if manifest.get("environment") != environment:
                issues.append(
                    f"{environment}: {manifest_rel_path} does not identify selected environment {environment}"
                )

            if nonempty_string(manifest.get("contract_key")) != contract_key:
                issues.append(f"{environment}: {manifest_rel_path} manifest contract_key does not match filename")

            if not has_generated_at(parsed):
                issues.append(f"{environment}: {rel_path} is missing generated_at")

            if not current_deployment_record_shape(parsed):
                issues.append(f"{environment}: {rel_path} does not match the current deployment record schema")

            if parsed.get("environment") != environment:
                issues.append(f"{environment}: {rel_path} does not identify selected environment {environment}")

            record_chain = parsed.get("chain_fingerprint")
            if not isinstance(record_chain, dict) or not chain_fingerprint_matches_chain(record_chain, chain_latest):
                issues.append(f"{environment}: {rel_path} does not match chain.latest.json")

            actual_key = nonempty_string(parsed.get("contract_key"))
            if actual_key != contract_key:
                issues.append(f"{environment}: {rel_path} does not identify contract_key {contract_key}")

            expected_address = contract_address_from_evidence(expected_record)
            actual_address = contract_address_from_evidence(parsed)
            if not expected_address or not actual_address:
                issues.append(
                    f"{environment}: {rel_path} contract address is missing from contracts.latest.json "
                    "or the deployment record"
                )
            elif expected_address != actual_address:
                issues.append(f"{environment}: {rel_path} address does not match contracts.latest.json")

            expected_nonce = deploy_nonce_from_evidence(expected_record)
            actual_nonce = deploy_nonce_from_evidence(parsed)
            if expected_nonce is None or actual_nonce is None:
                issues.append(
                    f"{environment}: {rel_path} deploy nonce is missing from contracts.latest.json "
                    "or the deployment record"
                )
            elif str(expected_nonce) != str(actual_nonce):
                issues.append(f"{environment}: {rel_path} deploy nonce does not match contracts.latest.json")

            expected_code_hash = hash_from_evidence(expected_record, "code_hash_hex")
            expected_abi_hash = hash_from_evidence(expected_record, "abi_hash_hex")
            if not expected_code_hash or not expected_abi_hash:
                issues.append(
                    f"{environment}: contracts.latest.json is missing code_hash_hex or abi_hash_hex for {contract_key}"
                )
            else:
                if manifest_hash(manifest, "code_hash") != expected_code_hash or manifest_hash(manifest, "abi_hash") != expected_abi_hash:
                    issues.append(f"{environment}: {manifest_rel_path} hashes do not match contracts.latest.json")
                actual_code_hash = hash_from_evidence(parsed, "code_hash_hex")
                actual_abi_hash = hash_from_evidence(parsed, "abi_hash_hex")
                if actual_code_hash != expected_code_hash or actual_abi_hash != expected_abi_hash:
                    issues.append(f"{environment}: {rel_path} code or ABI hash does not match contracts.latest.json")

                response = parsed.get("response")
                if (
                    not current_contract_deploy_response_matches_record(response, parsed)
                    or response["receipt"]["contract_address"] != expected_address
                    or response["preflight"]["deploy_nonce"] != expected_nonce
                    or canonical_hash_literal_hex(response["receipt"]["code_hash"]) != expected_code_hash
                ):
                    issues.append(f"{environment}: {rel_path} does not include successful deploy response evidence")

                if parsed.get("deploy_strategy") != CURRENT_DEPLOY_STRATEGY:
                    issues.append(f"{environment}: {rel_path} does not use a current deploy strategy")

    deploy_latest = safe_read_json(env_root / "deploy.latest.json")
    if not isinstance(deploy_latest, dict):
        issues.append(f"{environment}: missing deployments/{environment}/deploy.latest.json")
    else:
        for issue in artifact_diagnostic_issues(
            str((env_root / "deploy.latest.json").relative_to(repo_root)),
            deploy_latest,
        ):
            issues.append(f"{environment}: {issue}")
        if not has_generated_at(deploy_latest):
            issues.append(f"{environment}: deploy.latest.json is missing generated_at")
        if deploy_latest.get("environment") != environment:
            issues.append(f"{environment}: deploy.latest.json does not identify selected environment {environment}")
        if deploy_latest.get("status") != "completed":
            issues.append(f"{environment}: deploy.latest.json is not completed")
        for issue in deploy_latest_phase_issues(deploy_latest):
            issues.append(f"{environment}: {issue}")
        deploy_chain = deploy_latest.get("chain_fingerprint")
        if not isinstance(deploy_chain, dict) or not chain_fingerprint_matches_chain(deploy_chain, chain_latest):
            issues.append(f"{environment}: deploy.latest.json does not match chain.latest.json")

    for deploy_record_path in sorted(env_root.glob("*.deploy.json")):
        if deploy_record_path in checked_deploy_record_paths:
            continue
        parsed = safe_read_json(deploy_record_path)
        rel_path = deploy_record_path.relative_to(repo_root)
        if not isinstance(parsed, dict):
            issues.append(f"{environment}: {rel_path} is not valid JSON object evidence")
            continue
        for issue in artifact_diagnostic_issues(str(rel_path), parsed):
            issues.append(f"{environment}: {issue}")
        if not has_generated_at(parsed):
            issues.append(f"{environment}: {rel_path} is missing generated_at")
            continue
        if parsed.get("environment") != environment:
            issues.append(f"{environment}: {rel_path} does not identify selected environment {environment}")
            continue
        actual_key = nonempty_string(parsed.get("contract_key"))
        if not actual_key:
            issues.append(f"{environment}: {rel_path} does not identify a current contract_key")
            continue
        if deploy_record_path.name != f"{actual_key}.deploy.json":
            issues.append(f"{environment}: {rel_path} contract_key does not match filename")
            continue
        if actual_key not in required_contract_keys:
            issues.append(f"{environment}: {rel_path} is stale or unknown for current contracts/")
            continue
        if isinstance(contracts_latest, dict) and actual_key not in contract_evidence_records(contracts_latest):
            issues.append(f"{environment}: {rel_path} is not referenced by contracts.latest.json")
            continue
        record_chain = parsed.get("chain_fingerprint")
        if not isinstance(record_chain, dict) or not chain_fingerprint_matches_chain(record_chain, chain_latest):
            issues.append(f"{environment}: {rel_path} does not match chain.latest.json")

    for manifest_path in sorted(env_root.glob("*.manifest.json")):
        if manifest_path in checked_manifest_paths:
            continue
        rel_path = manifest_path.relative_to(repo_root)
        manifest_key = manifest_path.name.removesuffix(".manifest.json")
        if not manifest_key:
            issues.append(f"{environment}: {rel_path} does not identify a current contract_key")
            continue
        if manifest_key not in required_contract_keys:
            issues.append(f"{environment}: {rel_path} is stale or unknown for current contracts/")
            continue
        if isinstance(contracts_latest, dict) and manifest_key not in contract_evidence_records(contracts_latest):
            issues.append(f"{environment}: {rel_path} is not referenced by contracts.latest.json")
            continue
        parsed = safe_read_json(manifest_path)
        if not isinstance(parsed, dict):
            issues.append(f"{environment}: {rel_path} is not valid JSON object evidence")
            continue
        for issue in artifact_diagnostic_issues(str(rel_path), parsed):
            issues.append(f"{environment}: {issue}")
        if not has_generated_at(parsed):
            issues.append(f"{environment}: {rel_path} is missing generated_at")
            continue
        if parsed.get("environment") != environment:
            issues.append(f"{environment}: {rel_path} does not identify selected environment {environment}")
            continue
        if nonempty_string(parsed.get("contract_key")) != manifest_key:
            issues.append(f"{environment}: {rel_path} manifest contract_key does not match filename")

    return issues


def mutation_enabled_public_deployment_evidence_issues(state: ContractConsoleState) -> list[str]:
    issues: list[str] = []
    for environment in state.list_environments():
        if environment not in PUBLIC_MUTATION_ENVIRONMENTS:
            continue
        policy = mutation_policy_for_environment(environment)
        if not bool(policy.get("allowed")):
            continue
        issues.extend(public_deployment_evidence_issues(state.repo_root, environment))
    return issues


SENSITIVE_REQUEST_KEYS = {
    "privatekey",
    "secret",
    "mnemonic",
    "token",
    "accesstoken",
    "refreshtoken",
    "apitoken",
    "apikey",
    "authorization",
    "bearertoken",
    "clientsecret",
    "password",
    "passphrase",
}
LARGE_SIGNING_REQUEST_KEYS = {
    "destinationproofb64",
    "nativeproofb64",
    "transactionpayloadb64",
    "signatureb64",
}
EXPLICIT_SENSITIVE_KEY_ERROR = (
    "browser JSON must not include private keys, secrets, mnemonics, tokens, authorization, "
    "passwords, or passphrases; "
    "bind a signer config instead"
)
SENSITIVE_KEY_ASSIGNMENT_RE = re.compile(
    (
        r"""(?<![?&#A-Za-z0-9_-])"""
        r"""(?:"([^"]{1,64})"|'([^']{1,64})'|([A-Za-z][A-Za-z0-9_-]{0,64}))\s*[:=]"""
    ),
    re.IGNORECASE,
)
SENSITIVE_FREEFORM_KEY_RE = re.compile(
    (
        r"""(?<![?&#A-Za-z0-9_-])"""
        r"""(private\s+key|api\s+token|access\s+token|refresh\s+token|api\s+key|bearer\s+token|client\s+secret)\s*[:=]"""
    ),
    re.IGNORECASE,
)
SENSITIVE_CLI_FLAG_RE = re.compile(r"""(?<![A-Za-z0-9_-])--?([A-Za-z][A-Za-z0-9_-]{0,64})(?:=|\s+)""")
# A quoted value includes escaped pairs and newlines. The alternatives have
# disjoint first characters and possessive runs never revisit a prefix.
# A missing terminator (even after a dangling escape) consumes the remainder.
SENSITIVE_DIAGNOSTIC_QUOTED_VALUE = (
    r'''"(?:[^"\\]++|\\[\s\S])*+(?:"|\\?\Z)'''
    r"""|'(?:[^'\\]++|\\[\s\S])*+(?:'|\\?\Z)"""
)
SENSITIVE_DIAGNOSTIC_ASSIGNMENT_RE = re.compile(
    (
        r"""(?<![A-Za-z0-9_-])"""
        r"""(?P<key>(?P<quote>["'])?(?:private[_ -]?key|secret|mnemonic|api[_ -]?token|access[_ -]?token|"""
        r"""refresh[_ -]?token|api[_ -]?key|authorization|bearer[_ -]?token|client[_ -]?secret|"""
        r"""token|password|passphrase)(?(quote)(?P=quote)(?=\s*+[:=])))"""
        r"""(?P<sep>\s*+[:=]\s*+|\s++)"""
        rf"""(?P<value>{SENSITIVE_DIAGNOSTIC_QUOTED_VALUE}|[^\s,;)\x7d\]]++)"""
    ),
    re.IGNORECASE,
)
# Do not let a public flag consume a following sensitive flag in its text.
# The original flag spelling and length guard still apply. Under IGNORECASE,
# dotless i and long s also match [A-Za-z] but disappear in key normalization.
SENSITIVE_DIAGNOSTIC_FLAG_KEYS = (
    "privatekey", "secret", "mnemonic", "token", "accesstoken", "refreshtoken",
    "apitoken", "apikey", "authorization", "bearertoken", "clientsecret", "password", "passphrase",
)
SENSITIVE_DIAGNOSTIC_FLAG_SKIP = r"(?-i:[_\u0131\u017f-]*+)"
SENSITIVE_DIAGNOSTIC_FLAG_PATTERN = "|".join(
    SENSITIVE_DIAGNOSTIC_FLAG_SKIP.join(key) for key in SENSITIVE_DIAGNOSTIC_FLAG_KEYS
)
SENSITIVE_DIAGNOSTIC_CLI_FLAG_VALUE_RE = re.compile(
    r"""(?<![A-Za-z0-9_-])(?P<flag>--?(?=[A-Za-z][A-Za-z0-9_-]{0,64}(?:=|\s))"""
    rf"""{SENSITIVE_DIAGNOSTIC_FLAG_SKIP}(?:{SENSITIVE_DIAGNOSTIC_FLAG_PATTERN}){SENSITIVE_DIAGNOSTIC_FLAG_SKIP})"""
    r"""(?P<sep>=\s*+|\s++)"""
    rf"""(?P<value>{SENSITIVE_DIAGNOSTIC_QUOTED_VALUE}|[^\s,;)\x7d\]]++)""",
    re.IGNORECASE,
)
SENSITIVE_DIAGNOSTIC_QUERY_VALUE_RE = re.compile(
    (
        r"""(?P<prefix>[?&#](?:access_token|refresh_token|client_secret|api_key|api-token|"""
        r"""authorization|bearer_token|bearer-token|token|password)=)"""
        r"""(?P<value>[^&#\s]+)"""
    ),
    re.IGNORECASE,
)
SENSITIVE_DIAGNOSTIC_AUTH_VALUE_RE = re.compile(
    # Basic also occurs in ordinary prose. Require an authorization field
    # (including Proxy-Authorization) and a credential on the same line.
    r"""(?P<prefix>\b(?:(?:authorization\s*+(?:[:=]\s*+)?)?Bearer\s++"""
    r"""|authorization(?:["']?[ \t]*+[:=][ \t]*+|[ \t]++)"""
    r"""(?P<opening>["'])?Basic[ \t]++(?!(?P=opening))))"""
    # Preserve surrounding quotes for subsequent passes. Consume escaped
    # quotes as a unit so removing a backslash cannot expose a false end.
    rf"""(?P<value>{SENSITIVE_DIAGNOSTIC_QUOTED_VALUE}|(?:\\["'\\]|[^\s,;)\x7d\]"'])++)""",
    re.IGNORECASE,
)


def _normalized_request_key(key: object) -> str:
    # Match both UIs and the structured evidence redactor. Only classify
    # field names here. Do not rewrite the original keys or their values.
    return re.sub(r"[^a-z0-9]", "", str(key).lower())


def sensitive_request_key(key: object) -> bool:
    return _normalized_request_key(key) in SENSITIVE_REQUEST_KEYS


def string_contains_sensitive_key(raw_value: str) -> bool:
    decoded = urllib.parse.unquote_plus(raw_value)
    if not decoded:
        return False
    if url_value_contains_credentials(decoded):
        return True
    for match in SENSITIVE_KEY_ASSIGNMENT_RE.finditer(decoded):
        key = next((group for group in match.groups() if group is not None), "")
        if sensitive_request_key(key):
            return True
    for match in SENSITIVE_FREEFORM_KEY_RE.finditer(decoded):
        if sensitive_request_key(match.group(1)):
            return True
    for match in SENSITIVE_CLI_FLAG_RE.finditer(decoded):
        if sensitive_request_key(match.group(1)):
            return True
    return False


def query_value_contains_sensitive_key(raw_value: str) -> bool:
    return string_contains_sensitive_key(raw_value)


def url_value_contains_credentials(raw_value: str) -> bool:
    for match in re.finditer(r"\b[a-z][a-z0-9+.-]*://[^\s\"']+", raw_value, re.IGNORECASE):
        try:
            parsed = urllib.parse.urlsplit(match.group(0))
        except ValueError:
            continue
        if parsed.username or parsed.password:
            return True
    return False


def contains_sensitive_diagnostic_value(value: Any, policies: set[int] | None = None) -> bool:
    if policies is None:
        policies = manifest_policies(value)
    if isinstance(value, str):
        return string_contains_sensitive_key(value)
    if isinstance(value, dict):
        for key, entry in value.items():
            native_authorization = is_public_authorization(key, entry, policies)
            if sensitive_request_key(key) and not native_authorization and entry not in (None, ""):
                return True
            if isinstance(key, str) and query_value_contains_sensitive_key(key):
                return True
            if contains_sensitive_diagnostic_value(entry, policies):
                return True
    if isinstance(value, list):
        return any(contains_sensitive_diagnostic_value(entry, policies) for entry in value)
    return False


def redact_diagnostic_text(message: str) -> str:
    redacted = redact_local_warning_paths(str(message))
    redacted = re.sub(
        r"\b([a-z][a-z0-9+.-]*://)[^/\s:@?#]+(?::[^/\s@?#]*)?@",
        r"\1[redacted]@",
        redacted,
        flags=re.IGNORECASE,
    )
    redacted = SENSITIVE_DIAGNOSTIC_AUTH_VALUE_RE.sub(
        lambda match: f"{match.group('prefix')}[redacted]",
        redacted,
    )

    def replace_assignment(match: re.Match[str]) -> str:
        key = match.group("key")
        separator = match.group("sep")
        value = match.group("value").strip("\"'")
        normalized_key = _normalized_request_key(key)
        separator_is_assignment = ":" in separator or "=" in separator
        if normalized_key == "authorization" and not match.group("quote"):
            if value.lower() == "bearer" or match.group("value").lower() == "basic":
                return match.group(0)
        if normalized_key in {"secret", "mnemonic", "token", "password", "passphrase", "authorization"}:
            if not separator_is_assignment:
                return match.group(0)
        if sensitive_request_key(key):
            return f"{key}{separator}[redacted]"
        return match.group(0)

    redacted = SENSITIVE_DIAGNOSTIC_ASSIGNMENT_RE.sub(replace_assignment, redacted)

    def replace_cli_flag(match: re.Match[str]) -> str:
        flag = match.group("flag")
        flag_key = flag.lstrip("-")
        if sensitive_request_key(flag_key):
            return f"{flag}{match.group('sep')}[redacted]"
        return match.group(0)

    redacted = SENSITIVE_DIAGNOSTIC_CLI_FLAG_VALUE_RE.sub(replace_cli_flag, redacted)
    redacted = SENSITIVE_DIAGNOSTIC_QUERY_VALUE_RE.sub(
        lambda match: f"{match.group('prefix')}[redacted]",
        redacted,
    )
    return redacted


def console_line_safe(signers: dict[str, SignerBinding], line: str) -> bool:
    """Screen a complete formatted record, including its terminating newline."""
    try:
        raw = line.encode("utf-8")
        if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:
            return False
        views = (raw, urllib.parse.unquote_to_bytes(raw),
                 urllib.parse.unquote_to_bytes(raw.replace(b"+", b" ")))
        for signer in signers.values():
            config = {"account": {"private_key": signer.private_key}}
            if signer.basic_auth is not None:
                login, password = signer.basic_auth
                config["basic_auth"] = {"web_login": login, "password": password}
            for view in dict.fromkeys(views):
                assert_output_has_no_credentials(view, config, secret_files=[], protect_prefixes=True)
    except (ConfigError, ValueError):
        return False
    return True


def emit_access_log(signers: dict[str, SignerBinding], line: str) -> None:
    if console_line_safe(signers, line):
        sys.stderr.write(line)


def print_startup(signers: dict[str, SignerBinding], message: str, *, error: bool = False) -> None:
    line = message + "\n"
    if console_line_safe(signers, line):
        if error:
            sys.stderr.write(line)
        else:
            sys.stdout.write(line)


def redact_access_log_message(message: str) -> str:
    message = re.sub(
        r"\b([a-z][a-z0-9+.-]*://)[^/\s:@?#]+(?::[^/\s@?#]*)?@",
        r"\1[redacted]@",
        message,
        flags=re.IGNORECASE,
    )

    def replace_query_value(match: re.Match[str]) -> str:
        separator, raw_key, raw_value = match.groups()
        decoded_key = urllib.parse.unquote_plus(raw_key)
        if sensitive_request_key(decoded_key) or query_value_contains_sensitive_key(raw_value):
            return f"{separator}{raw_key}=[redacted]"
        if len(raw_value) > ACCESS_LOG_QUERY_VALUE_CHARS:
            return f"{separator}{raw_key}=[truncated:{len(raw_value)}]"
        return match.group(0)

    return re.sub(r"([?&])([^=&\s\"]+)=([^&\s\"]*)", replace_query_value, message)


def contains_sensitive_request_value(value: Any) -> bool:
    if isinstance(value, dict):
        for key, entry in value.items():
            if sensitive_request_key(key) and entry not in (None, ""):
                return True
            if contains_sensitive_request_value(entry):
                return True
    if isinstance(value, list):
        return any(contains_sensitive_request_value(entry) for entry in value)
    return False


def explicit_sensitive_key_error(body: dict[str, Any]) -> str | None:
    if contains_sensitive_request_value(body):
        return EXPLICIT_SENSITIVE_KEY_ERROR
    return None


def redact_sensitive_request_value(value: Any) -> Any:
    if isinstance(value, dict):
        redacted: dict[str, Any] = {}
        for key, entry in value.items():
            normalized = _normalized_request_key(key)
            if normalized in SENSITIVE_REQUEST_KEYS:
                redacted[key] = "[redacted]"
            elif normalized in LARGE_SIGNING_REQUEST_KEYS and isinstance(entry, str):
                redacted[key] = f"[omitted-base64:{len(entry)}]"
            else:
                redacted[key] = redact_sensitive_request_value(entry)
        return redacted
    if isinstance(value, list):
        return [redact_sensitive_request_value(entry) for entry in value]
    return value


def redact_request_payload(payload: dict[str, Any] | None) -> dict[str, Any] | None:
    if payload is None:
        return None
    redacted = redact_sensitive_request_value(payload)
    return redacted if isinstance(redacted, dict) else None


def extract_error_code(response_json: Any, response_text: str) -> str | None:
    if isinstance(response_json, dict):
        for key in ("code", "error_code"):
            value = response_json.get(key)
            if isinstance(value, str) and value.strip():
                return value.strip()
        error_value = response_json.get("error")
        if isinstance(error_value, dict):
            for key in ("code", "error_code"):
                value = error_value.get(key)
                if isinstance(value, str) and value.strip():
                    return value.strip()

    match = re.search(r"\b[a-z0-9]+(?:_[a-z0-9]+)+\b", response_text)
    if match:
        return match.group(0)
    return None


def extract_tx_hash_hex(response_json: Any) -> str | None:
    if not isinstance(response_json, dict):
        return None
    tx_hash_hex = response_json.get("tx_hash_hex")
    if isinstance(tx_hash_hex, str) and tx_hash_hex.strip():
        return tx_hash_hex.strip()
    return None


def extract_submitted_flag(response_json: Any) -> bool | None:
    if not isinstance(response_json, dict):
        return None
    submitted = response_json.get("submitted")
    if isinstance(submitted, bool):
        return submitted
    return None


def extract_status_kind(response_json: Any) -> str | None:
    if not isinstance(response_json, dict):
        return None
    status = response_json.get("status")
    if isinstance(status, dict):
        kind = status.get("kind")
        if isinstance(kind, str) and kind.strip():
            return kind.strip()
    return None


def validate_pipeline_status_response(
    response_json: Any,
    *,
    expected_hash: str,
    expected_scope: str,
) -> dict[str, Any]:
    if not isinstance(response_json, dict):
        raise ValueError("pipeline transaction status response must be a JSON object")
    if set(response_json) != {"hash", "status", "scope", "resolved_from"}:
        raise ValueError("pipeline transaction status response fields do not match the current status-only DTO")
    if response_json.get("hash") != expected_hash:
        raise ValueError("pipeline transaction status response hash does not match the request")
    scope = response_json.get("scope")
    if scope not in PIPELINE_STATUS_SCOPES or scope != expected_scope:
        raise ValueError("pipeline transaction status response scope does not match the request")
    if response_json.get("resolved_from") not in PIPELINE_STATUS_SOURCES:
        raise ValueError("pipeline transaction status response has an invalid resolved_from value")
    status = response_json.get("status")
    if not isinstance(status, dict) or status.get("kind") not in PIPELINE_STATUS_KINDS:
        raise ValueError("pipeline transaction status response has an unknown typed status kind")
    if set(status) not in ({"kind"}, {"kind", "block_height"}):
        raise ValueError("pipeline transaction status fields do not match the current status-only DTO")
    kind = str(status["kind"])
    block_height = status.get("block_height")
    if block_height is not None and (
        isinstance(block_height, bool) or not isinstance(block_height, int) or block_height <= 0
    ):
        raise ValueError("pipeline transaction status block_height must be a positive integer")
    return {
        "kind": kind,
        "scope": scope,
        "resolved_from": response_json["resolved_from"],
        "block_height": block_height,
    }


def build_proxy_result(
    *,
    environment: str,
    torii_url: str,
    signer: SignerBinding,
    mode: str,
    path: str,
    query: dict[str, Any] | None,
    request_payload: dict[str, Any] | None,
    upstream_status: int,
    upstream_content_type: str | None,
    response_text: str,
) -> dict[str, Any]:
    response_json = decode_json_maybe(response_text)
    result: dict[str, Any] = {
        "ok": 200 <= upstream_status < 300,
        "environment": environment,
        "torii_url": torii_url,
        "mode": mode,
        "path": path,
        "query": query,
        "request": redact_request_payload(request_payload),
        "upstream_status": upstream_status,
        "upstream_content_type": upstream_content_type,
        "response_json": response_json,
        "response_text": response_text,
        "signer": signer_snapshot(signer),
    }
    if protected_keys(signer) or protected_logins(signer):
        # Queries may include fields omitted from the forwarded URL. Use
        # the browser's JSON escaping for the visible request fields.
        try:
            echo = json.dumps(
                (environment, mode, torii_url, path, query, result["request"]),
                indent=2, sort_keys=False,
            ).encode("utf-8")
            require_json_seed_free(signer, echo)
            for login in protected_logins(signer):
                require_basic_request_free(
                    login, f"{torii_url.rstrip('/')}{path}", encoded_payload=echo)
        except (TypeError, ValueError, RecursionError):
            raise ConnectionError("Torii request failed.") from None
    error_code = extract_error_code(response_json, response_text)
    if error_code:
        result["error_code"] = error_code
    tx_hash_hex = extract_tx_hash_hex(response_json)
    if tx_hash_hex:
        result["tx_hash_hex"] = tx_hash_hex
    submitted = extract_submitted_flag(response_json)
    if submitted is not None:
        result["submitted"] = submitted
    status_kind = extract_status_kind(response_json)
    if status_kind:
        result["status_kind"] = status_kind
    return result


class ContractConsoleHandler(BaseHTTPRequestHandler):
    server_version = "SoraSwapContractConsole/0.1"

    def parse_request(self) -> bool:
        if not super().parse_request():
            return False
        if not local_request_allowed(self):
            send_browser_error(self, HTTPStatus.FORBIDDEN)
            return False
        return True

    def send_error(self, code: int, message: str | None = None, explain: str | None = None) -> None:
        send_browser_error(self, code)

    @property
    def state(self) -> ContractConsoleState:
        return self.server.state  # type: ignore[attr-defined]

    def resolve_proxy_environment(self, environment: str) -> tuple[dict[str, Any], SignerBinding, str]:
        if not environment:
            raise ValueError("environment is required")
        env_record, signer = self.state.resolve_environment(environment)
        torii_url = normalize_torii_url(env_record.get("torii_url"))
        if not torii_url:
            raise ValueError(f"no Torii URL is known for environment {environment}")
        return env_record, signer, torii_url

    def require_mutations_allowed(self, env_record: dict[str, Any]) -> None:
        policy = env_record.get("mutation_policy") or {}
        if bool(policy.get("allowed")):
            return

        reason = str(policy.get("reason") or "").strip()
        if not reason:
            reason = f"signed mutations are disabled for environment {env_record.get('name') or 'unknown'}"
        raise PermissionError(reason)

    def reject_explicit_sensitive_key(self, body: dict[str, Any]) -> str | None:
        return explicit_sensitive_key_error(body)

    def execute_upstream_request(
        self,
        *,
        environment: str,
        signer: SignerBinding,
        torii_url: str,
        mode: str,
        path: str,
        query: dict[str, Any] | None = None,
        request_payload: dict[str, Any] | None = None,
        timeout: int = DEFAULT_UPSTREAM_TIMEOUT_SECONDS,
    ) -> dict[str, Any]:
        try:
            upstream_status, response_text, upstream_content_type = proxy_torii_request(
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

        return build_proxy_result(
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
            query_params = parse_bounded_query(parsed.query)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            request_query = bounded_read_proxy_query(upstream_path, query_params)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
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
            json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        json_response(self, HTTPStatus.OK, payload)

    def handle_pipeline_transaction_status(self, parsed: urllib.parse.ParseResult) -> None:
        try:
            query_params = parse_bounded_query(parsed.query)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()
        request_query, query_error = bounded_status_proxy_query(query_params)
        if query_error:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": query_error})
            return

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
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
            json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        if payload["upstream_status"] == 404 and "status_kind" not in payload:
            payload["status_kind"] = "NotFound"
            payload["status_scope"] = request_query["scope"]
        elif payload["upstream_status"] == 200:
            try:
                typed_status = validate_pipeline_status_response(
                    payload.get("response_json"),
                    expected_hash=request_query["hash"],
                    expected_scope=request_query["scope"],
                )
            except ValueError as exc:
                payload["ok"] = False
                payload["error_code"] = "invalid_upstream_status_payload"
                payload["error"] = str(exc)
                json_response(self, HTTPStatus.BAD_GATEWAY, payload)
                return
            payload["status_kind"] = typed_status["kind"]
            payload["status_scope"] = typed_status["scope"]
            payload["status_resolved_from"] = typed_status["resolved_from"]
            if typed_status["block_height"] is not None:
                payload["status_block_height"] = typed_status["block_height"]
        json_response(self, HTTPStatus.OK, payload)

    def handle_transactions_history(self, parsed: urllib.parse.ParseResult) -> None:
        try:
            query_params = parse_bounded_query(parsed.query)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        environment = str((query_params.pop("environment", [""])[0]) or "").strip()

        try:
            _, signer, torii_url = self.resolve_proxy_environment(environment)
        except KeyError as exc:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            request_query = bounded_read_proxy_query("/v1/explorer/transactions", query_params)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        try:
            payload = self.execute_upstream_request(
                environment=environment,
                signer=signer,
                torii_url=torii_url,
                mode="history",
                path="/v1/explorer/transactions",
                query=request_query,
                request_payload=None,
            )
        except ConnectionError as exc:
            json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        available = bool(payload["ok"])
        payload["available"] = available
        payload["supported"] = available
        if not available:
            payload["unsupported_reason"] = payload.get("error_code") or "upstream_unavailable"
        json_response(self, HTTPStatus.OK, payload)

    def do_GET(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/api/catalog":
            json_response(self, HTTPStatus.OK, self.state.load_catalog())
            return
        if parsed.path == "/api/sccp/capabilities":
            self.handle_torii_read_proxy(parsed, "/v1/sccp/capabilities")
            return
        if parsed.path == "/api/sccp/registry":
            self.handle_torii_read_proxy(parsed, "/v1/sccp/registry")
            return
        if parsed.path == "/api/sccp/messages/recent":
            self.handle_torii_read_proxy(parsed, "/v1/sccp/messages/recent")
            return
        if parsed.path.startswith("/api/assets/definitions/"):
            selector, selector_error = normalize_asset_definition_selector(
                parsed.path.removeprefix("/api/assets/definitions/")
            )
            if selector_error:
                json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": selector_error})
                return
            encoded_selector = urllib.parse.quote(selector or "", safe="")
            self.handle_torii_read_proxy(
                parsed,
                f"/v1/assets/definitions/{encoded_selector}",
            )
            return
        if parsed.path.startswith("/api/sccp/messages/"):
            selector = parsed.path.removeprefix("/api/sccp/messages/")
            proof = selector.endswith("/proof")
            message_id, error = normalize_sccp_message_id(selector.removesuffix("/proof"))
            if error:
                json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": error})
                return
            suffix = "/proof" if proof else ""
            self.handle_torii_read_proxy(parsed, f"/v1/sccp/messages/{message_id}{suffix}")
            return
        if parsed.path == "/api/pipeline/transactions/status":
            self.handle_pipeline_transaction_status(parsed)
            return
        if parsed.path == "/api/transactions/history":
            self.handle_transactions_history(parsed)
            return

        self.serve_static(parsed.path)

    def do_POST(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/api/bridge/inspect":
            self.handle_bridge_inspect()
            return

        if parsed.path not in {"/api/view", "/api/call"}:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "unknown API path"})
            return

        try:
            body = parse_request_body(self)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        sensitive_key_error = self.reject_explicit_sensitive_key(body)
        if sensitive_key_error:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": sensitive_key_error})
            return

        environment = body.get("environment", "")
        contract_address = str(body.get("contract_address") or "").strip()
        entrypoint = str(body.get("entrypoint") or "").strip()
        if not environment or not contract_address or not entrypoint:
            json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {
                    "ok": False,
                    "error": "environment, contract_address, and entrypoint are required",
                },
            )
            return

        try:
            env_record, signer = self.state.resolve_environment(environment)
        except KeyError as exc:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return

        torii_url = normalize_torii_url(env_record.get("torii_url"))
        if not torii_url:
            json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": f"no Torii URL is known for environment {environment}"},
            )
            return

        authority = body.get("authority", signer.authority)
        if not authority:
            json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {
                    "ok": False,
                    "error": (
                        "no authority available for this request; pass one in the UI or start the console with "
                        "--authority ENV=I105..."
                    ),
                },
            )
            return
        try:
            require_bound_request_signer(
                signer,
                authority=authority,
                environment=environment,
            )
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        estimate_gas = parsed.path == "/api/call" and body.get("gas_limit") == "auto"
        try:
            gas_limit = DEFAULT_GAS_LIMIT if estimate_gas else normalize_browser_gas_limit(body.get("gas_limit"))
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            validate_manifest_numeric_arguments(
                env_record,
                contract_address=contract_address,
                entrypoint_name=entrypoint,
                payload=body.get("payload"),
            )
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        upstream_request: dict[str, Any] = {
            "authority": authority,
            "contract_address": contract_address,
            "entrypoint": entrypoint,
        }
        if "payload" in body and body["payload"] is not None:
            upstream_request["payload"] = body["payload"]

        timeout = DEFAULT_UPSTREAM_TIMEOUT_SECONDS
        if parsed.path == "/api/call":
            try:
                self.require_mutations_allowed(env_record)
            except PermissionError as exc:
                json_response(self, HTTPStatus.FORBIDDEN, {"ok": False, "error": str(exc)})
                return
            upstream_request["fee_payment"] = authority_fee_payment_intent(gas_limit)
            try:
                payload = execute_detached_contract_call(
                    self.execute_upstream_request,
                    repo_root=self.state.repo_root,
                    estimate_gas=estimate_gas,
                    environment=environment,
                    signer=signer,
                    torii_url=torii_url,
                    request_payload=upstream_request,
                    timeout=timeout,
                )
            except ConnectionError as exc:
                json_response(self, HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
                return
            json_response(self, HTTPStatus.OK if payload.get("ok") else HTTPStatus.BAD_GATEWAY, payload)
            return

        upstream_request["gas_limit"] = gas_limit

        try:
            payload = self.execute_upstream_request(
                environment=environment,
                signer=signer,
                torii_url=torii_url,
                mode="view",
                path="/v1/contracts/view",
                request_payload=upstream_request,
                timeout=timeout,
            )
        except ConnectionError as exc:
            json_response(
                self,
                HTTPStatus.BAD_GATEWAY,
                {
                    "ok": False,
                    "error": str(exc),
                },
            )
            return
        json_response(self, HTTPStatus.OK, payload)

    def handle_bridge_inspect(self) -> None:
        try:
            body = parse_request_body(self)
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        sensitive_key_error = self.reject_explicit_sensitive_key(body)
        if sensitive_key_error:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": sensitive_key_error})
            return

        environment = body.get("environment", "")
        if not environment:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": "environment is required"})
            return

        try:
            env_record, bridge_contract, signer = self.state.resolve_contract(environment, BRIDGE_CONTRACT_KEY)
        except KeyError as exc:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            return

        torii_url = normalize_torii_url(env_record.get("torii_url"))
        if not torii_url:
            json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": f"no Torii URL is known for environment {environment}"},
            )
            return

        authority = body.get("authority", signer.authority)
        if not authority:
            json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {
                    "ok": False,
                    "error": (
                        "no authority available for bridge inspection; pass one in the UI or start the console with "
                        "--authority ENV=I105..."
                    ),
                },
            )
            return
        try:
            require_bound_request_signer(
                signer,
                authority=authority,
                environment=environment,
            )
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        try:
            gas_limit = normalize_browser_gas_limit(body.get("gas_limit"))
        except ValueError as exc:
            json_response(self, HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return

        contract_address = str(bridge_contract.get("contract_address") or "").strip()
        if not contract_address:
            json_response(
                self,
                HTTPStatus.BAD_REQUEST,
                {"ok": False, "error": f"bridge contract has no contract_address in environment {environment}"},
            )
            return

        requested_keys = {
            "asset_key": str(body.get("asset_key") or "").strip(),
            "route": str(body.get("route") or "").strip(),
            "transfer": str(body.get("transfer") or "").strip(),
            "message_id": str(body.get("message_id") or "").strip(),
        }

        inspections: list[tuple[str, dict[str, Any] | None]] = [("listing_config", None)]
        if requested_keys["asset_key"]:
            inspections.extend(
                [
                    ("mirror_asset", {"asset_key": requested_keys["asset_key"]}),
                    ("asset_config", {"asset_key": requested_keys["asset_key"]}),
                    ("asset_vault_bound", {"asset_key": requested_keys["asset_key"]}),
                    ("asset_vault_account", {"asset_key": requested_keys["asset_key"]}),
                ]
            )
        if requested_keys["route"]:
            inspections.extend(
                [
                    ("mirror_route", {"route": requested_keys["route"]}),
                    ("route_config", {"route": requested_keys["route"]}),
                    ("route_provenance", {"route": requested_keys["route"]}),
                ]
            )
        if requested_keys["transfer"]:
            inspections.extend(
                [
                    ("mirror_outbound", {"transfer": requested_keys["transfer"]}),
                    ("outbound_config", {"transfer": requested_keys["transfer"]}),
                ]
            )
        if requested_keys["message_id"]:
            inspections.append(("inbound_consumed", {"message_id": requested_keys["message_id"]}))

        responses: list[dict[str, Any]] = []
        overall_ok = True
        for entrypoint, payload in inspections:
            upstream_request: dict[str, Any] = {
                "authority": authority,
                "contract_address": contract_address,
                "entrypoint": entrypoint,
                "gas_limit": gas_limit,
            }
            if payload is not None:
                upstream_request["payload"] = payload

            try:
                result = self.execute_upstream_request(
                    environment=environment,
                    signer=signer,
                    torii_url=torii_url,
                    mode="bridge-inspect",
                    path="/v1/contracts/view",
                    request_payload=upstream_request,
                )
            except ConnectionError as exc:
                json_response(
                    self,
                    HTTPStatus.BAD_GATEWAY,
                    {
                        "ok": False,
                        "error": str(exc),
                    },
                )
                return

            entry_ok = bool(result["ok"])
            overall_ok = overall_ok and entry_ok
            responses.append(
                {
                    "entrypoint": entrypoint,
                    "payload": payload,
                    "ok": entry_ok,
                    "upstream_status": result["upstream_status"],
                    "upstream_content_type": result["upstream_content_type"],
                    "response_json": result["response_json"],
                    "response_text": result["response_text"],
                }
            )

        json_response(
            self,
            HTTPStatus.OK,
            {
                "ok": overall_ok,
                "environment": environment,
                "torii_url": torii_url,
                "authority": authority,
                "gas_limit": gas_limit,
                "contract": {
                    "contract_key": bridge_contract.get("contract_key"),
                    "contract_address": contract_address,
                    "contract_source": bridge_contract.get("contract_source"),
                    "deploy_nonce": bridge_contract.get("deploy_nonce"),
                    "verification": bridge_contract.get("verification"),
                },
                "requested_keys": requested_keys,
                "views": responses,
                "signer": signer_snapshot(signer),
            },
        )

    def serve_static(self, request_path: str) -> None:
        candidate = request_path or "/"
        if candidate == "/":
            candidate = "/index.html"

        relative_path = candidate.lstrip("/")
        resolved = (self.state.ui_root / relative_path).resolve()
        try:
            resolved.relative_to(self.state.ui_root.resolve())
        except ValueError:
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "file not found"})
            return

        if not resolved.exists() or not resolved.is_file():
            json_response(self, HTTPStatus.NOT_FOUND, {"ok": False, "error": "file not found"})
            return

        content = resolved.read_bytes()
        content_type, _ = mimetypes.guess_type(str(resolved))
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", f"{content_type or 'application/octet-stream'}")
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", "no-store")
        send_browser_security_headers(self)
        self.end_headers()
        self.wfile.write(content)

    def log_message(self, fmt: str, *args: Any) -> None:
        line = f"[contract-console] {self.address_string()} - {redact_access_log_message(fmt % args)}\n"
        emit_access_log(self.state.signers, line)


def build_argument_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Serve a browser console for deployed SoraSwap contracts.",
    )
    parser.add_argument("--host", default="127.0.0.1", help="Bind host. Default: 127.0.0.1")
    parser.add_argument("--port", type=parse_tcp_port_arg, default=4173, help="Bind port. Default: 4173")
    parser.add_argument(
        "--signer",
        action="append",
        default=[],
        metavar="ENV=PATH",
        help="Bind a signer config to an environment for signed contract calls.",
    )
    parser.add_argument(
        "--authority",
        action="append",
        default=[],
        metavar="ENV=I105...",
        help="Set a default authority for an environment. Useful for view-only sessions.",
    )
    parser.add_argument(
        "--no-auto-signers",
        action="store_true",
        help="Disable automatic discovery of standard local/testnet/production signer configs.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_argument_parser()
    args = parser.parse_args(argv)

    try:
        signer_assignments = parse_assignment(args.signer, "--signer")
        authority_assignments = parse_assignment(args.authority, "--authority")
    except ValueError as exc:
        parser.error(str(exc))
        return 2

    signers = build_signer_bindings(
        REPO_ROOT,
        signer_assignments,
        authority_assignments,
        auto_discover=not args.no_auto_signers,
    )

    state = ContractConsoleState(REPO_ROOT, signers)
    evidence_issues = mutation_enabled_public_deployment_evidence_issues(state)
    if evidence_issues:
        print(
            "refusing to start mutation-enabled public contract console with stale deployment evidence:",
            file=sys.stderr,
        )
        for issue in evidence_issues:
            print_startup(signers, f"  - {issue}", error=True)
        print(
            "Unset the public mutation consent flag for read-only use, or refresh the public evidence.",
            file=sys.stderr,
        )
        return 1

    server = ThreadingHTTPServer((args.host, args.port), ContractConsoleHandler)
    server.state = state  # type: ignore[attr-defined]

    print_startup(signers, f"SoraSwap contract console listening on http://{args.host}:{args.port}")
    for environment in state.list_environments():
        env_record = state.load_environment(environment)
        signer = env_record["signer"]
        print_startup(
            signers,
            f"  - {environment}: {len(env_record['contracts'])} contract(s), "
            f"torii={env_record.get('torii_url') or 'unconfigured'}, "
            f"signer={'yes' if signer.get('configured') else 'no'}"
            f" ({signer.get('source', 'none')}), "
            f"call-enabled={'yes' if signer.get('call_enabled') else 'no'}"
        )
        for warning in signer.get("warnings") or []:
            print_startup(signers, f"      warning: {warning}")

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nstopping contract console")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
