#!/usr/bin/env python3
"""Securely inspect and materialize Iroha client configuration.

This helper deliberately owns the complete read/parse/render generation.  Secret
configuration is never passed in argv, and generated files carry their original
device/inode identity in the filename so cleanup can refuse replacements.
"""

from __future__ import annotations

import argparse
import binascii
import base64
import ctypes
import errno
import hmac
import json
import os
import re
import stat
import sys
import tempfile
import tomllib
import urllib.parse
from pathlib import Path
from typing import Any, BinaryIO


MAX_CONFIG_BYTES = 1_048_576
MAX_SECRET_BYTES = 1_048_576
MAX_DIAGNOSTIC_BYTES = 10_485_760
OWNED_SUFFIX_RE = re.compile(r"\.d([0-9]+)\.i([0-9]+)\Z")
NETWORK_ID_RE = re.compile(r"hash:[0-9A-F]{64}#[0-9A-F]{4}")


class ConfigError(RuntimeError):
    """A client configuration failed a security or schema invariant."""


def identity(metadata: os.stat_result) -> tuple[int, ...]:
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


def _open_regular_nofollow(path: str, *, repo_root: str | None) -> tuple[int, os.stat_result]:
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    cloexec = getattr(os, "O_CLOEXEC", 0)
    # Opening a FIFO for reading can block before we get a chance to reject its
    # file type.  O_NONBLOCK is harmless for regular files and makes both a
    # direct FIFO and a regular-to-FIFO replacement fail closed.
    read_flags = os.O_RDONLY | cloexec | nofollow | getattr(os, "O_NONBLOCK", 0)
    dir_flags = os.O_RDONLY | cloexec | nofollow | getattr(os, "O_DIRECTORY", 0)

    try:
        if repo_root is not None:
            root_input = os.path.abspath(repo_root)
            root = os.path.realpath(root_input)
            absolute = os.path.abspath(path)
            try:
                if os.path.commonpath([root_input, absolute]) == root_input:
                    relative = os.path.relpath(absolute, root_input)
                    contained = True
                elif os.path.commonpath([root, absolute]) == root:
                    relative = os.path.relpath(absolute, root)
                    contained = True
                else:
                    relative = ""
                    contained = False
            except ValueError:
                contained = False
            if not contained:
                raise ConfigError("production client config must be contained by the real repository root")
            components = relative.split(os.sep)
            if not components or any(component in {"", ".", ".."} for component in components):
                raise ConfigError("production client config path is invalid")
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
            before = os.lstat(path)
            fd = os.open(path, read_flags)
    except ConfigError:
        raise
    except OSError as exc:
        raise ConfigError("client config could not be opened securely") from exc

    if stat.S_ISLNK(before.st_mode) or not stat.S_ISREG(before.st_mode):
        os.close(fd)
        raise ConfigError("client config must be a non-symlink regular file")
    opened = os.fstat(fd)
    if not stat.S_ISREG(opened.st_mode) or identity(before) != identity(opened):
        os.close(fd)
        raise ConfigError("client config changed while it was being opened")
    return fd, opened


def _read_complete(fd: int, *, maximum: int) -> bytes:
    chunks: list[bytes] = []
    remaining = maximum + 1
    while remaining > 0:
        chunk = os.read(fd, min(65_536, remaining))
        if not chunk:
            break
        chunks.append(chunk)
        remaining -= len(chunk)
    content = b"".join(chunks)
    if len(content) > maximum:
        raise ConfigError(f"client config exceeds {maximum} bytes")
    return content


def _nonempty_string(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value:
        raise ConfigError(f"{label} must be a non-empty string")
    if any(ord(char) < 0x20 or ord(char) == 0x7F for char in value):
        raise ConfigError(f"{label} must not contain control characters")
    return value


def _ed25519_seed_token(text: str) -> str | None:
    """Select the seed for redaction only. No key derivation or signing here."""
    body = text.removeprefix("ed25519:")
    if re.fullmatch(r"802620[0-9A-Fa-f]{64}", body):
        return body
    if re.fullmatch(r"802640[0-9A-Fa-f]{128}", body):
        return "802620" + body[6:70]
    return None


def public_key_role_ok(public_key: Any, private_key: Any) -> bool:
    """Keep private key material out of public fields without choosing an account scheme."""
    if public_key is None:
        return True
    if not isinstance(public_key, str) or any(ord(c) < 0x20 or ord(c) == 0x7F for c in public_key):
        return False
    if re.search(r"802620[0-9A-Fa-f]{64}|802640[0-9A-Fa-f]{128}", public_key):
        return False
    secret = private_key.strip() if isinstance(private_key, str) else ""
    if not secret:
        return True
    if public_key.strip() == secret:
        return False
    token = _ed25519_seed_token(secret)
    if token is not None:
        # Compare the seed separately in case the tag was removed or replaced.
        fold = str.maketrans("ABCDEF", "abcdef")
        if token[6:].translate(fold) in public_key.translate(fold):
            return False
        try:
            raw = public_key.encode("utf-8")
            assert_output_has_no_credentials(
                raw, {"account": {"private_key": token}}, secret_files=[], protect_prefixes=True,
            )
            decoded = _decode_output_escapes(raw)
            if decoded != raw:
                assert_output_has_no_credentials(
                    decoded, {"account": {"private_key": token}}, secret_files=[], protect_prefixes=True,
                )
        except (UnicodeEncodeError, ConfigError, ValueError):
            return False
    return True


def _canonical_origin(parsed: urllib.parse.SplitResult) -> str:
    assert parsed.hostname is not None
    host = parsed.hostname.lower().rstrip(".")
    host_literal = f"[{host}]" if ":" in host else host
    default_port = 443 if parsed.scheme.lower() == "https" else 80
    origin = f"{parsed.scheme.lower()}://{host_literal}"
    if parsed.port is not None and parsed.port != default_port:
        origin += f":{parsed.port}"
    return origin


def _parse_http_url(value: Any, label: str) -> tuple[str, urllib.parse.SplitResult, str]:
    url = _nonempty_string(value, label)
    if any(char.isspace() for char in url) or "\\" in url:
        raise ConfigError(f"{label} is invalid")
    try:
        parsed = urllib.parse.urlsplit(url)
        _ = parsed.port
    except ValueError as exc:
        raise ConfigError(f"{label} is invalid") from exc
    if parsed.scheme.lower() not in {"http", "https"} or not parsed.hostname:
        raise ConfigError(f"{label} must be an absolute HTTP(S) URL")
    if parsed.username is not None or parsed.password is not None:
        raise ConfigError(f"{label} must not contain userinfo")
    if parsed.query or parsed.fragment:
        raise ConfigError(f"{label} must not contain a query or fragment")
    return url, parsed, _canonical_origin(parsed)


def _canonical_decimal_override(raw: str, label: str) -> int:
    if not re.fullmatch(r"0|[1-9][0-9]*", raw):
        raise ConfigError(f"{label} must be canonical unsigned decimal")
    value = int(raw)
    if value > 65_535:
        raise ConfigError(f"{label} must fit u16")
    return value


def resolve_account_discriminant(account: dict[str, Any]) -> int | None:
    explicit = account.get("chain_discriminant")
    if explicit is not None and (type(explicit) is not int or not 1 <= explicit <= 65_535):
        raise ValueError("account.chain_discriminant must be a nonzero TOML u16 integer")
    profile = account.get("profile", "")
    if not isinstance(profile, str):
        raise ValueError("account.profile must be a string")
    name = profile.strip().lower()
    if not name:
        return explicit
    expected = {"taira": 369, "minamoto": 753}.get(name)
    if expected is None:
        raise ValueError("unknown account.profile")
    if explicit is not None and explicit != expected:
        raise ValueError("account profile and discriminant disagree")
    return expected


def _canonical_network_id(value: Any, label: str) -> str:
    network_id = _nonempty_string(value, label)
    if NETWORK_ID_RE.fullmatch(network_id) is None:
        raise ConfigError(
            f"{label} must be canonical hash:<64 uppercase hex>#<4 uppercase hex>"
        )
    literal, checksum = network_id.split("#")
    if binascii.crc_hqx(literal.encode("ascii"), 0xFFFF) != int(checksum, 16) or int(literal[-1], 16) & 1 == 0:
        raise ConfigError(f"{label} is not a canonical Iroha hash")
    return network_id


def resolve_network_id(data: dict[str, Any], config_path: Path) -> str:
    """Read Iroha's inline identity or one LF-terminated public identity file."""
    if "network_id_file" not in data:
        if "network_id" not in data:
            raise ConfigError("client config requires network_id or network_id_file")
        return _canonical_network_id(data["network_id"], "client config network_id")
    if "network_id" in data:
        raise ConfigError("network_id and network_id_file are mutually exclusive")
    name = _nonempty_string(data["network_id_file"], "network_id_file")
    file_path = config_path.parent / name
    try:
        fd, before = _open_regular_nofollow(str(file_path), repo_root=None)
        try:
            content = _read_complete(fd, maximum=512)
            if identity(before) != identity(os.fstat(fd)):
                raise ConfigError("network_id_file changed while being read")
        finally:
            os.close(fd)
        encoded = content.decode("ascii")
    except (OSError, UnicodeError) as exc:
        raise ConfigError("unable to read network_id_file as ASCII") from exc
    if not encoded.endswith("\n"):
        raise ConfigError("network_id_file requires one LF-terminated network identity")
    return _canonical_network_id(encoded[:-1], "network_id_file")


def _validate_auth(data: dict[str, Any], *, scheme: str) -> dict[str, str] | None:
    auth = data.get("basic_auth")
    if auth is None:
        return None
    if not isinstance(auth, dict):
        raise ConfigError("client config basic_auth must be a table")
    if set(auth) != {"web_login", "password"}:
        raise ConfigError("client config basic_auth requires only web_login and password")
    login = _nonempty_string(auth.get("web_login"), "client config basic_auth.web_login")
    password = _nonempty_string(auth.get("password"), "client config basic_auth.password")
    if ":" in login:
        raise ConfigError("client config basic_auth.web_login must not contain ':'")
    if scheme != "https":
        raise ConfigError("client config basic_auth requires an HTTPS Torii URL")
    return {"web_login": login, "password": password}


def _validate_production_identity(
    *,
    chain: str,
    network_id: str,
    parsed: urllib.parse.SplitResult,
    account: dict[str, Any],
    discriminant: int,
    taira_chain_id: str,
    taira_network_id: str,
    taira_discriminant: int,
) -> None:
    host = (parsed.hostname or "").lower().rstrip(".")
    profile = str(account.get("profile") or "").strip().lower()
    if chain == taira_chain_id:
        raise ConfigError("production client config must not select the canonical Taira chain")
    if network_id == taira_network_id:
        raise ConfigError("production client config must not select the canonical Taira network")
    if host == "taira.sora.org" or host.endswith(".taira.sora.org"):
        raise ConfigError("production client config must not use a Taira Torii origin")
    if profile == "taira":
        raise ConfigError("production client config must not use the Taira account profile")
    if discriminant == taira_discriminant:
        raise ConfigError("production client config must not use the Taira chain discriminant")


def load_config(
    path: str,
    *,
    production: bool,
    repo_root: str,
    taira_chain_id: str,
    taira_network_id: str,
    taira_discriminant: int,
) -> tuple[dict[str, Any], os.stat_result, dict[str, Any]]:
    fd, opened = _open_regular_nofollow(path, repo_root=repo_root if production else None)
    try:
        if production and (
            stat.S_IMODE(opened.st_mode) != 0o600
            or opened.st_nlink != 1
            or opened.st_uid != os.geteuid()
        ):
            raise ConfigError(
                "production client config must have mode 0600, exactly one hard link, and be owned by the effective user"
            )
        raw = _read_complete(fd, maximum=MAX_CONFIG_BYTES)
        after = os.fstat(fd)
        if identity(opened) != identity(after):
            raise ConfigError("client config changed while it was being read")
    finally:
        os.close(fd)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ConfigError("client config must be UTF-8") from exc
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError as exc:
        raise ConfigError("client config is not valid TOML") from exc
    if not isinstance(data, dict):
        raise ConfigError("client config root must be a TOML table")

    torii_url, parsed, origin = _parse_http_url(data.get("torii_url"), "client config torii_url")
    auth = _validate_auth(data, scheme=parsed.scheme.lower())
    chain = _nonempty_string(data.get("chain"), "client config chain")
    network_id = resolve_network_id(data, Path(path).absolute())
    account = data.get("account")
    if not isinstance(account, dict):
        raise ConfigError("client config account must be a table")
    try:
        discriminant = resolve_account_discriminant(account)
    except ValueError as exc:
        raise ConfigError(str(exc)) from exc
    if production:
        if parsed.scheme.lower() != "https":
            raise ConfigError("production client config torii_url must use https")
        if parsed.path not in {"", "/"}:
            raise ConfigError("production client config torii_url must be a Torii root URL")
        if account.get("chain_discriminant") is None:
            raise ConfigError("production account.chain_discriminant is required")
        for key in ("public_key", "private_key"):
            _nonempty_string(account.get(key), f"production client config account.{key}")
        _validate_production_identity(
            chain=chain,
            network_id=network_id,
            parsed=parsed,
            account=account,
            discriminant=discriminant,
            taira_chain_id=taira_chain_id,
            taira_network_id=taira_network_id,
            taira_discriminant=taira_discriminant,
        )

    if not public_key_role_ok(account.get("public_key"), account.get("private_key")):
        raise ConfigError("invalid client config account.public_key")
    metadata = {
        "torii_url": torii_url,
        "torii_origin": origin,
        "chain": chain,
        "network_id": network_id,
        "chain_discriminant": discriminant,
        "account_public_key": account.get("public_key"),
        "account_profile": account.get("profile"),
        "basic_auth_configured": auth is not None,
        "mode": stat.S_IMODE(opened.st_mode),
        "nlink": opened.st_nlink,
        "identity": {
            "device": after.st_dev,
            "inode": after.st_ino,
            "type": stat.S_IFMT(after.st_mode),
            "mode": stat.S_IMODE(after.st_mode),
            "nlink": after.st_nlink,
            "size": after.st_size,
            "mtime_ns": after.st_mtime_ns,
            "ctime_ns": after.st_ctime_ns,
        },
    }
    return data, opened, metadata


def _toml_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def _validate_taira_identity(
    account: dict[str, Any],
    metadata: dict[str, Any],
    taira_chain_id: str,
    taira_network_id: str,
    taira_discriminant: int,
) -> None:
    retired_overrides = [
        name
        for name in ("SORASWAP_TESTNET_CHAIN_ID", "SORASWAP_TESTNET_CHAIN_DISCRIMINANT")
        if name in os.environ
    ]
    if retired_overrides:
        raise ConfigError(
            f"unsupported Taira identity override(s): {', '.join(retired_overrides)}; use the canonical current Taira profile"
        )
    chain = metadata["chain"]
    if chain != taira_chain_id:
        label = chain if re.fullmatch(r"[A-Za-z0-9_-]{1,64}", chain) else "<invalid>"
        raise ConfigError(f"Taira client config chain {label} does not match the canonical Taira chain {taira_chain_id}")
    if metadata["network_id"] != taira_network_id:
        raise ConfigError("testnet client config must select the canonical Taira network")
    if metadata["chain_discriminant"] is None:
        if str(account.get("profile") or "").strip().lower() != "taira":
            raise ConfigError(
                'testnet client config must use account.profile = "taira" or the canonical Taira chain discriminant'
            )
    elif metadata["chain_discriminant"] != taira_discriminant:
        raise ConfigError("testnet account chain discriminant must match canonical Taira")


def _render_config(
    data: dict[str, Any],
    metadata: dict[str, Any],
    *,
    public_env: str,
    taira_chain_id: str,
    taira_network_id: str,
    taira_discriminant: int,
    public_key_override: str | None,
    private_key_override: str | None,
) -> bytes:
    account = data.get("account")
    if not isinstance(account, dict):
        raise ConfigError("client config account must be a table")
    chain = metadata["chain"]
    network_id = metadata["network_id"]
    torii_url = metadata["torii_url"]
    configured_origin = metadata["torii_origin"]
    auth = data.get("basic_auth")

    torii_override = os.environ.get("SORASWAP_TORII_URL", "")
    if torii_override:
        torii_url, override_parts, override_origin = _parse_http_url(torii_override, "Torii override")
        if auth is not None and override_origin != configured_origin:
            raise ConfigError("authenticated Torii override must use the configured origin")
        if public_env == "production":
            if override_parts.scheme.lower() != "https" or override_parts.path not in {"", "/"}:
                raise ConfigError("production Torii override must be an HTTPS root")
            if override_origin != configured_origin:
                raise ConfigError("production Torii override must use the configured origin")

    configured_discriminant = metadata["chain_discriminant"]
    if public_env == "testnet":
        _validate_taira_identity(account, metadata, taira_chain_id, taira_network_id, taira_discriminant)
        discriminant = taira_discriminant
    elif public_env == "production":
        chain = os.environ.get("SORASWAP_PRODUCTION_CHAIN_ID") or chain
        raw_discriminant = os.environ.get("SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT", "")
        discriminant = (
            _canonical_decimal_override(raw_discriminant, "SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT")
            if raw_discriminant
            else configured_discriminant
        )
        if chain == taira_chain_id:
            raise ConfigError("production chain override must not select canonical Taira")
        if discriminant == taira_discriminant:
            raise ConfigError("production chain override must not use the Taira discriminant")
    else:
        chain = os.environ.get("CHAIN") or chain
        raw_discriminant = (
            os.environ.get("SORASWAP_ADDRESS_NETWORK_PREFIX")
            or os.environ.get("SORASWAP_CHAIN_DISCRIMINANT")
            or str(configured_discriminant or 753)
        )
        discriminant = _canonical_decimal_override(raw_discriminant, "local account chain discriminant")

    if not isinstance(discriminant, int) or isinstance(discriminant, bool) or not 1 <= discriminant <= 65_535:
        raise ConfigError("account chain discriminant must fit u16")
    chain = _nonempty_string(chain, "rendered client config chain")
    public_key = public_key_override or account.get("public_key")
    private_key = private_key_override or account.get("private_key")
    public_key = _nonempty_string(public_key, "client config account.public_key")
    private_key = _nonempty_string(private_key, "client config account.private_key")
    if not public_key_role_ok(public_key, private_key) or not public_key_role_ok(
            public_key, account.get("private_key")):
        raise ConfigError("invalid rendered account.public_key")

    transaction = data.get("transaction") or {}
    if not isinstance(transaction, dict):
        raise ConfigError("client config transaction must be a table")
    ttl_ms = transaction.get("time_to_live_ms", 120_000)
    status_timeout_ms = transaction.get("status_timeout_ms", 120_000)
    nonce = transaction.get("nonce", False)
    request_timeout_ms = data.get("torii_request_timeout_ms")
    raw_request_timeout_override = os.environ.get(
        "SORASWAP_MATERIALIZE_TORII_REQUEST_TIMEOUT_MS", ""
    )
    if raw_request_timeout_override:
        if not re.fullmatch(r"0|[1-9][0-9]*", raw_request_timeout_override):
            raise ConfigError(
                "SORASWAP_MATERIALIZE_TORII_REQUEST_TIMEOUT_MS must be canonical unsigned decimal"
            )
        request_timeout_ms = int(raw_request_timeout_override)
    for label, value in (("time_to_live_ms", ttl_ms), ("status_timeout_ms", status_timeout_ms)):
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise ConfigError(f"transaction.{label} must be a non-negative TOML integer")
    if not isinstance(nonce, bool):
        raise ConfigError("transaction.nonce must be a TOML boolean")
    if request_timeout_ms is not None and (
        isinstance(request_timeout_ms, bool)
        or not isinstance(request_timeout_ms, int)
        or request_timeout_ms < 0
    ):
        raise ConfigError("torii_request_timeout_ms must be a non-negative TOML integer")

    lines = [
        f"chain = {_toml_string(chain)}",
        f"network_id = {_toml_string(network_id)}",
        f"torii_url = {_toml_string(torii_url)}",
    ]
    if "http_transport_policy" in data:
        policy = data["http_transport_policy"]
        if policy not in ("ordinary", "direct_loopback"):
            raise ConfigError("http_transport_policy must be ordinary or direct_loopback")
        lines.append(f"http_transport_policy = {_toml_string(policy)}")
    if request_timeout_ms is not None:
        lines.append(f"torii_request_timeout_ms = {request_timeout_ms}")
    lines += [
        "",
        "[account]",
        f"public_key = {_toml_string(public_key)}",
        f"private_key = {_toml_string(private_key)}",
        f"chain_discriminant = {discriminant}",
        "",
        "[transaction]",
        f"time_to_live_ms = {ttl_ms}",
        f"status_timeout_ms = {status_timeout_ms}",
        "nonce = " + ("true" if nonce else "false"),
    ]
    if auth is not None:
        lines += [
            "",
            "[basic_auth]",
            f"web_login = {_toml_string(auth['web_login'])}",
            f"password = {_toml_string(auth['password'])}",
        ]
    return ("\n".join(lines) + "\n").encode("utf-8")


def _owned_path_for(path: str, metadata: os.stat_result) -> str:
    return f"{path}.d{metadata.st_dev}.i{metadata.st_ino}"


def _rename_noreplace(source: str, destination: str) -> None:
    """Atomically rename a private file or directory without replacing another path."""

    libc = ctypes.CDLL(None, use_errno=True)
    source_raw = os.fsencode(source)
    destination_raw = os.fsencode(destination)
    if sys.platform == "darwin":
        try:
            renamex_np = libc.renamex_np
        except AttributeError as exc:
            raise ConfigError("atomic no-replace rename is unavailable") from exc
        renamex_np.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint]
        renamex_np.restype = ctypes.c_int
        result = renamex_np(source_raw, destination_raw, 0x00000004)  # RENAME_EXCL
    elif sys.platform.startswith("linux"):
        try:
            renameat2 = libc.renameat2
        except AttributeError as exc:
            raise ConfigError("atomic no-replace rename is unavailable") from exc
        renameat2.argtypes = [
            ctypes.c_int,
            ctypes.c_char_p,
            ctypes.c_int,
            ctypes.c_char_p,
            ctypes.c_uint,
        ]
        renameat2.restype = ctypes.c_int
        result = renameat2(-100, source_raw, -100, destination_raw, 1)  # AT_FDCWD, RENAME_NOREPLACE
    else:
        raise ConfigError("atomic no-replace rename is unsupported on this platform")
    if result != 0:
        error_number = ctypes.get_errno()
        if error_number in {errno.EEXIST, errno.ENOTEMPTY}:
            raise ConfigError("generated secret destination already exists")
        raise ConfigError("generated secret could not be renamed atomically")


def _check_owned_output(fd: int, opened: os.stat_result, owned_path: str, expected_size: int) -> None:
    """Check the descriptor and published name at a secret output boundary."""
    final = os.fstat(fd)
    if (
        final.st_dev != opened.st_dev
        or final.st_ino != opened.st_ino
        or not stat.S_ISREG(final.st_mode)
        or stat.S_IMODE(final.st_mode) != 0o600
        or final.st_nlink != 1
        or final.st_size != expected_size
        or final.st_uid != os.geteuid()
    ):
        raise ConfigError("generated secret file identity changed")
    path_stat = os.lstat(owned_path)
    if identity(final) != identity(path_stat):
        raise ConfigError("generated secret path no longer names its opened file")


def create_owned_file(content: bytes, *, family: str, directory: str | None = None) -> str:
    safe_family = re.sub(r"[^A-Za-z0-9_.-]", "-", family) or "secret"
    target_dir = os.path.realpath(
        os.path.abspath(directory or os.environ.get("TMPDIR") or tempfile.gettempdir())
    )
    fd = -1
    initial_path = ""
    owned_path = ""
    try:
        fd, initial_path = tempfile.mkstemp(prefix=f"soraswap-{safe_family}.", dir=target_dir)
        os.fchmod(fd, 0o600)
        opened = os.fstat(fd)
        if not stat.S_ISREG(opened.st_mode) or opened.st_nlink != 1:
            raise ConfigError("generated secret file is not a single-link regular file")
        owned_path = _owned_path_for(initial_path, opened)
        # Link-then-unlink provides no-replace semantics. A plain rename could
        # silently replace a path raced into existence after the inode suffix
        # was chosen.
        os.link(initial_path, owned_path, follow_symlinks=False)
        os.unlink(initial_path)
        initial_path = ""
        view = memoryview(content)
        while view:
            # Publication changes the link count. Check the resulting file and
            # path before releasing any bytes, also after each short write.
            _check_owned_output(fd, opened, owned_path, len(content) - len(view))
            written = os.write(fd, view)
            if written <= 0:
                raise ConfigError("could not write generated secret file")
            view = view[written:]
        os.fsync(fd)
        _check_owned_output(fd, opened, owned_path, len(content))
        # A delayed close error still belongs to the producer. Do not retry
        # that descriptor number, which the OS may already have recycled.
        writer, fd = fd, -1
        os.close(writer)
        return owned_path
    except (OSError, ConfigError):
        # Cleanup is identity-bound too.  Never unlink a path merely because
        # it has the random name we selected: it may have been replaced after
        # publication.  Removing the initial link first also reduces a
        # successfully published inode back to one link before the standard
        # owned-file verifier handles it.
        if initial_path and fd >= 0:
            try:
                current = os.lstat(initial_path)
                opened_now = os.fstat(fd)
                if (current.st_dev, current.st_ino) == (opened_now.st_dev, opened_now.st_ino):
                    os.unlink(initial_path)
            except OSError:
                pass
        if owned_path:
            _discard_unreported_file(owned_path)
        raise
    finally:
        if fd >= 0:
            os.close(fd)


def _discard_unreported_file(owned_path: str) -> None:
    # No caller has a usable name yet. Repeat the full identity check on
    # retry and preserve the operation's original failure in either case.
    for _ in range(2):
        try:
            unlink_owned_file(owned_path)
            return
        except (OSError, ConfigError):
            continue


def _report_owned_file(owned_path: str) -> None:
    # One unbuffered write detects a broken pipe here, while we can still
    # remove the file. Never retry a partial pathname at interpreter exit.
    complete = False
    try:
        line = os.fsencode(owned_path) + b"\n"
        complete = os.write(1, line) == len(line)
    except (OSError, ValueError):
        pass
    finally:
        if not complete:
            _discard_unreported_file(owned_path)
    if not complete:
        raise ConfigError("could not report generated secret file")


def unlink_owned_file(path: str) -> None:
    match = OWNED_SUFFIX_RE.search(path)
    if not match:
        raise ConfigError("refusing to unlink a file without an owned identity suffix")
    expected = (int(match.group(1)), int(match.group(2)))
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    try:
        before = os.lstat(path)
        fd = os.open(
            path,
            os.O_RDONLY
            | nofollow
            | getattr(os, "O_CLOEXEC", 0)
            | getattr(os, "O_NONBLOCK", 0),
        )
    except FileNotFoundError:
        return
    except OSError as exc:
        raise ConfigError("owned file could not be opened for cleanup") from exc
    try:
        opened = os.fstat(fd)
        if (
            (opened.st_dev, opened.st_ino) != expected
            or not stat.S_ISREG(opened.st_mode)
            or stat.S_IMODE(opened.st_mode) != 0o600
            or opened.st_nlink != 1
            or opened.st_uid != os.geteuid()
            or identity(before) != identity(opened)
        ):
            raise ConfigError("refusing to unlink a replaced or multiply-linked owned file")
        after = os.lstat(path)
        if identity(opened) != identity(after):
            raise ConfigError("refusing to unlink an owned file whose path identity changed")
        os.unlink(path)
    finally:
        os.close(fd)


def create_owned_directory(*, family: str) -> str:
    safe_family = re.sub(r"[^A-Za-z0-9_.-]", "-", family) or "secrets"
    target_dir = os.path.realpath(
        os.path.abspath(os.environ.get("TMPDIR") or tempfile.gettempdir())
    )
    initial_path = tempfile.mkdtemp(prefix=f"soraswap-{safe_family}.", dir=target_dir)
    owned_path = ""
    opened: os.stat_result | None = None
    try:
        os.chmod(initial_path, 0o700)
        opened = os.lstat(initial_path)
        if (
            not stat.S_ISDIR(opened.st_mode)
            or stat.S_IMODE(opened.st_mode) != 0o700
            or opened.st_uid != os.geteuid()
        ):
            raise ConfigError("generated secret directory is not private")
        owned_path = _owned_path_for(initial_path, opened)
        _rename_noreplace(initial_path, owned_path)
        initial_path = ""
        final = os.lstat(owned_path)
        if (
            final.st_dev != opened.st_dev
            or final.st_ino != opened.st_ino
            or not stat.S_ISDIR(final.st_mode)
            or stat.S_IMODE(final.st_mode) != 0o700
            or final.st_uid != os.geteuid()
        ):
            raise ConfigError("generated secret directory identity changed")
        return owned_path
    except (OSError, ConfigError):
        if initial_path and opened is not None:
            try:
                current = os.lstat(initial_path)
                if (current.st_dev, current.st_ino) == (opened.st_dev, opened.st_ino):
                    os.rmdir(initial_path)
            except OSError:
                pass
        if owned_path:
            try:
                cleanup_owned_directory(owned_path)
            except (OSError, ConfigError):
                pass
        raise


def cleanup_owned_directory(path: str) -> None:
    match = OWNED_SUFFIX_RE.search(path)
    if not match:
        raise ConfigError("refusing to clean a directory without an owned identity suffix")
    expected = (int(match.group(1)), int(match.group(2)))
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    dir_flags = os.O_RDONLY | nofollow | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_DIRECTORY", 0)
    try:
        before = os.lstat(path)
        directory_fd = os.open(path, dir_flags)
    except FileNotFoundError:
        return
    except OSError as exc:
        raise ConfigError("owned secret directory could not be opened for cleanup") from exc
    try:
        opened = os.fstat(directory_fd)
        if (
            (opened.st_dev, opened.st_ino) != expected
            or not stat.S_ISDIR(opened.st_mode)
            or stat.S_IMODE(opened.st_mode) != 0o700
            or opened.st_uid != os.geteuid()
            or identity(before) != identity(opened)
        ):
            raise ConfigError("refusing to clean a replaced owned secret directory")
        entries = os.listdir(directory_fd)
        validated: list[str] = []
        for entry in entries:
            entry_match = OWNED_SUFFIX_RE.search(entry)
            if not entry_match:
                raise ConfigError("owned secret directory contains an unowned entry")
            entry_expected = (int(entry_match.group(1)), int(entry_match.group(2)))
            entry_before = os.stat(entry, dir_fd=directory_fd, follow_symlinks=False)
            entry_fd = os.open(
                entry,
                os.O_RDONLY
                | nofollow
                | getattr(os, "O_CLOEXEC", 0)
                | getattr(os, "O_NONBLOCK", 0),
                dir_fd=directory_fd,
            )
            try:
                entry_opened = os.fstat(entry_fd)
                if (
                    (entry_opened.st_dev, entry_opened.st_ino) != entry_expected
                    or not stat.S_ISREG(entry_opened.st_mode)
                    or stat.S_IMODE(entry_opened.st_mode) != 0o600
                    or entry_opened.st_nlink != 1
                    or entry_opened.st_uid != os.geteuid()
                    or identity(entry_before) != identity(entry_opened)
                ):
                    raise ConfigError("owned secret directory contains a replaced entry")
            finally:
                os.close(entry_fd)
            validated.append(entry)
        for entry in validated:
            current = os.stat(entry, dir_fd=directory_fd, follow_symlinks=False)
            entry_match = OWNED_SUFFIX_RE.search(entry)
            assert entry_match is not None
            if (current.st_dev, current.st_ino) != (
                int(entry_match.group(1)),
                int(entry_match.group(2)),
            ) or (
                not stat.S_ISREG(current.st_mode)
                or stat.S_IMODE(current.st_mode) != 0o600
                or current.st_nlink != 1
                or current.st_uid != os.geteuid()
            ):
                raise ConfigError("owned secret entry changed before cleanup")
            os.unlink(entry, dir_fd=directory_fd)
        after = os.lstat(path)
        if (
            (
                opened.st_dev,
                opened.st_ino,
                opened.st_uid,
                opened.st_gid,
                stat.S_IFMT(opened.st_mode),
                stat.S_IMODE(opened.st_mode),
            )
            != (
                after.st_dev,
                after.st_ino,
                after.st_uid,
                after.st_gid,
                stat.S_IFMT(after.st_mode),
                stat.S_IMODE(after.st_mode),
            )
        ):
            raise ConfigError("owned secret directory changed before removal")
    finally:
        os.close(directory_fd)
    os.rmdir(path)


def parse_secret_overrides() -> tuple[str | None, str | None]:
    raw = sys.stdin.buffer.read(MAX_SECRET_BYTES + 1)
    if len(raw) > MAX_SECRET_BYTES:
        raise ConfigError("secret override payload is too large")
    if not raw:
        return None, None
    try:
        value = json.loads(raw)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError("secret override payload is invalid JSON") from exc
    if not isinstance(value, dict) or set(value) - {"public_key", "private_key"}:
        raise ConfigError("secret override payload has unexpected fields")
    public_key = value.get("public_key")
    private_key = value.get("private_key")
    if public_key is not None:
        public_key = _nonempty_string(public_key, "public key override")
    if private_key is not None:
        private_key = _nonempty_string(private_key, "private key override")
    return public_key, private_key


def read_secret_token_file(path: str) -> str:
    fd, opened = _open_regular_nofollow(path, repo_root=None)
    try:
        if (
            stat.S_IMODE(opened.st_mode) != 0o600
            or opened.st_nlink != 1
            or opened.st_uid != os.geteuid()
        ):
            raise ConfigError(
                "secret file must have mode 0600, exactly one hard link, and be owned by the effective user"
            )
        raw = _read_complete(fd, maximum=65_536)
        after = os.fstat(fd)
        if identity(opened) != identity(after):
            raise ConfigError("secret file changed while it was being read")
    finally:
        os.close(fd)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ConfigError("secret file must be UTF-8") from exc
    lines = text.splitlines()
    if len(lines) != 1 or not lines[0] or lines[0].strip() != lines[0]:
        raise ConfigError("secret file must contain exactly one non-empty token line")
    return lines[0]


_OUTPUT_ESCAPE = re.compile(
    rb'\\(?:["\\/bfnrt]'
    rb'|u[dD][89aAbB][0-9a-fA-F]{2}\\u[dD][c-fC-F][0-9a-fA-F]{2}'
    rb'|u[0-9a-fA-F]{4})'
)


def _decode_output_escapes(
    raw: bytes, *, cuts: tuple[tuple[bytes, bytes], ...] = (),
) -> bytes:
    """Decode one layer of JSON escapes in otherwise arbitrary diagnostic bytes."""
    short = {
        b'"': b'"', b"\\": b"\\", b"/": b"/", b"b": b"\b",
        b"f": b"\f", b"n": b"\n", b"r": b"\r", b"t": b"\t",
    }
    decoded = bytearray()
    view = memoryview(raw)
    cursor = 0
    for match in _OUTPUT_ESCAPE.finditer(raw):
        decoded.extend(view[cursor:match.start()])
        escape = match[0]
        # A fresh decoder copies an incomplete escape literally. Check for a
        # match spanning the decoded bytes and a proper prefix of this escape.
        if cuts:
            for left, right in cuts:
                if len(right) < len(escape) and escape.startswith(right) and decoded.endswith(left):
                    raise ConfigError("command output contained credential material and was suppressed")
        if len(escape) == 2:
            decoded.extend(short[escape[1:]])
        else:
            point = int(escape[2:6], 16)
            if len(escape) == 12:
                low = int(escape[8:12], 16)
                point = 0x10000 + ((point - 0xD800) << 10) + (low - 0xDC00)
            if 0xD800 <= point <= 0xDFFF:
                decoded.extend(escape)
            else:
                decoded.extend(chr(point).encode("utf-8"))
        cursor = match.end()
    if cursor == 0:
        return raw
    decoded.extend(view[cursor:])
    return bytes(decoded)


def _contains_signing_seed(token: str, raw: bytes, decoded: bytes) -> bool:
    """Detect an Ed25519 private multihash payload even when its tag was removed or changed."""
    if not re.fullmatch(r"802620[0-9A-Fa-f]{64}", token):
        return False
    seed = bytes.fromhex(token[6:])
    der = bytes.fromhex("302e020100300506032b657004220420") + seed
    # The standard Base64 spelling of 32 bytes has one trailing '='.
    encoded_seed = base64.b64encode(seed)[:-1]
    encoded_der = base64.b64encode(der)
    digits = seed.hex().encode("ascii")
    # A seed may be embedded at any of the three Base64 alignments.
    # First search for ten complete triples. On a hit, check every seed
    # bit, allowing only the adjoining bits of the surrounding bytes.
    blocks = tuple(base64.b64encode(seed[i:i + 30]) for i in range(3))
    table = bytes.maketrans(b"-_", b"+/")
    for stream in (raw, decoded):
        if seed in stream or encoded_seed in stream or encoded_der in stream or digits in stream.lower():
            return True
        compact = stream.translate(table, b" \t\n\v\f\r")
        if _seed_frame_match(seed, blocks, compact):
            return True
    return False


def _seed_frame_match(seed: bytes, blocks: tuple[bytes, ...], compact: bytes) -> bool:
    if not any(block in compact for block in blocks):
        return False
    # leading byte count, preceding residues, following residues,
    # step between following bytes, significant Base64 characters
    for offset, heads, tails, step, width in (
        (0, 1, 4, 64, 43), (1, 4, 1, 16, 43), (2, 16, 16, 16, 44),
    ):
        for head in range(heads):
            prefix = bytes([head]) * offset
            for tail in range(tails):
                encoded = base64.b64encode(prefix + seed + bytes([step * tail]))
                if encoded[offset:offset + width] in compact:
                    return True
    return False


def _check_output_fragments(
    raw: bytes, words: list[bytes], seeds: set[str | None],
    cuts: tuple[tuple[bytes, bytes], ...],
) -> None:
    """Check fresh starts inside escapes without rescanning the full suffix."""
    if b"\\" not in raw:
        return
    keys = [bytes.fromhex(s[6:]) for s in seeds if s is not None]
    literal = {word for word in words if word and len(word) <= len(raw)}
    if not literal:
        return
    digits = []
    frames = []
    for key in keys:
        literal.add(base64.b64encode(key)[:-1])
        literal.add(base64.b64encode(bytes.fromhex("302e020100300506032b657004220420") + key))
        digits.append(key.hex().encode("ascii"))
        frames.append((key, tuple(base64.b64encode(key[i:i + 30]) for i in range(3))))
    width = max(map(len, literal))
    table = bytes.maketrans(b"-_", b"+/")

    # Keep just the beginning of each already checked decoded suffix.
    # Compact before truncating so arbitrarily spaced Base64 stays visible.
    # A pending word is the exact missing left part of a match ending in
    # a proper prefix of a later escape.
    def prepend(piece, tail, escape=b""):
        if not piece:
            return tail
        plain, compact, pending = tail
        plain = piece + plain
        for word in literal:
            if word in plain:
                raise ConfigError("command output contained credential material and was suppressed")
        if frames:
            lower = plain.lower()
            compact = piece.translate(table, b" \t\n\v\f\r") + compact
            for word, (key, blocks) in zip(digits, frames, strict=True):
                if word in lower or _seed_frame_match(key, blocks, compact):
                    raise ConfigError("command output contained credential material and was suppressed")
        next_pending = set()
        for missing in pending:
            if piece.endswith(missing):
                raise ConfigError("command output contained credential material and was suppressed")
            if missing.endswith(piece):
                next_pending.add(missing[:-len(piece)])
        if escape:
            for left, right in cuts:
                if len(right) < len(escape) and escape.startswith(right):
                    next_pending.add(left)
        return plain[:width], compact[:44], frozenset(next_pending)

    _walk_output_escapes(raw, prepend, (b"", b"", frozenset()), width)


def event_restart_tails(raw: bytes) -> set[bytes]:
    """Keep the final 44 compact bytes from every restart after a backslash."""
    if b"\\" not in raw:
        return set()
    table = bytes.maketrans(b"-_", b"+/")
    tails = set()

    def prepend(piece, tail, escape=b""):
        if len(tail) == 44:
            return tail
        return (piece.translate(table, b" \t\n\v\f\r") + tail)[-44:]

    _walk_output_escapes(raw, prepend, b"", 44, tails)
    return tails


def _walk_output_escapes(raw, prepend, empty, width, restarts=None):
    # The next escape can consume the next backslash only as a quoted
    # backslash or as the second unit of a surrogate pair. Save both
    # continuations as well as the ordinary one, walking right to left.
    # Cache only within this scan. At most the next six bytes after the
    # gap affect decoding (a possible low surrogate). Repeated escapes
    # can have identical continuations even when far apart.
    cache = {}
    at = after = low = empty
    end = len(raw)
    while True:
        start = raw.rfind(b"\\", 0, end)
        if start < 0:
            prepend(raw[:end], at)
            return
        memo = None
        if end - start <= 64 and width <= 512:
            memo = (raw[start:end + 6], at, after, low)
            saved = cache.get(memo)
            if saved is not None:
                at, after, low = saved
                end = start
                continue
        gap = raw[start + 1:end]
        alternate = prepend(gap, at)
        if restarts is not None and alternate:
            # A cache hit has already contributed this same continuation.
            restarts.add(alternate)
            if len(restarts) > 1024:
                raise ValueError("too many event stream continuations")
        match = _OUTPUT_ESCAPE.match(raw, start)
        next_low = empty
        if match is None:
            here = prepend(b"\\", alternate)
        else:
            escape = match[0]
            if len(escape) == 12:
                following = low
            elif not gap:
                following = after
            else:
                following = prepend(gap[len(escape) - 1:], at)
                if len(escape) == 6:
                    next_low = following
            here = prepend(_decode_output_escapes(escape), following, escape)
        at, after, low = here, alternate, next_low
        if memo is not None:
            if len(cache) >= 128:
                cache.clear()
            cache[memo] = (at, after, low)
        end = start


def curl_auth_directive(data: dict[str, Any]) -> str:
    auth = data.get("basic_auth")
    if auth is None:
        return ""
    joined = f"{auth['web_login']}:{auth['password']}"
    encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
    return f'header = "Authorization: Basic {encoded}"'


def check_sent_auth(data: dict[str, Any]) -> None:
    # The first inspection and this validation are separate config reads.
    # Bind the scan to what was sent, including an explicit anonymous line.
    expected = (curl_auth_directive(data) + "\n").encode("ascii")
    try:
        with os.fdopen(3, "rb") as captured:
            sent = captured.read(len(expected) + 1)
    except OSError as exc:
        raise ConfigError("cannot read captured client authentication") from exc
    if not hmac.compare_digest(sent, expected):
        raise ConfigError("client authentication changed during the request")


def assert_output_has_no_credentials(
    raw: bytes,
    data: dict[str, Any],
    *,
    secret_files: list[str],
    protect_prefixes: bool = False,
) -> None:
    if len(raw) > MAX_DIAGNOSTIC_BYTES:
        raise ConfigError(f"command output exceeds {MAX_DIAGNOSTIC_BYTES} bytes")
    tokens: set[str] = set()
    account = data.get("account")
    if not isinstance(account, dict):
        raise ConfigError("client config account must be a table")
    private_key = account.get("private_key")
    if isinstance(private_key, str) and private_key:
        tokens.add(private_key)
        # The console strips surrounding whitespace before decoding a signer.
        # Keep the original token too, including its exact encoded forms.
        signing_key = private_key.strip()
        if _ed25519_seed_token(signing_key) is not None:
            tokens.add(signing_key)
    auth = data.get("basic_auth")
    if isinstance(auth, dict):
        login = auth.get("web_login")
        password = auth.get("password")
        if isinstance(login, str) and isinstance(password, str):
            joined = f"{login}:{password}"
            encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
            tokens.update({password, joined, encoded, f"Basic {encoded}"})
    for path in secret_files:
        tokens.add(read_secret_token_file(path))

    # Keep the exact tokens as well. Inline pairs carry the seed first.
    seeds = {_ed25519_seed_token(token) for token in tokens}
    tokens.update(seed for seed in seeds if seed is not None)
    expanded = set(tokens)
    for token in tokens:
        expanded.add(json.dumps(token, ensure_ascii=True)[1:-1])
        expanded.add(urllib.parse.quote(token, safe=""))
        expanded.add(base64.b64encode(token.encode("utf-8")).decode("ascii"))
    for token in expanded:
        if token and token.encode("utf-8") in raw:
            raise ConfigError("command output contained credential material and was suppressed")
    if protect_prefixes:
        # A proper prefix of a JSON escape has at most eleven bytes. Only
        # text and raw seeds can contain a backslash. Full-token matches
        # wholly in either half are already checked by the two normal scans.
        words = [token.encode("utf-8") for token in expanded]
        words.extend(bytes.fromhex(seed[6:]) for seed in seeds if seed is not None)
        cuts = tuple(
            (word[:i], word[i:]) for word in words
            for i in range(max(1, len(word) - 11), len(word)) if word[i] == 92
        )
        decoded = _decode_output_escapes(raw, cuts=cuts)
    else:
        decoded = _decode_output_escapes(raw)
    for token in expanded:
        if token and token.encode("utf-8") in decoded:
            raise ConfigError("command output contained credential material and was suppressed")

    for token in tokens:
        if _contains_signing_seed(token, raw, decoded):
            raise ConfigError("command output contained credential material and was suppressed")
    if protect_prefixes:
        _check_output_fragments(raw, words, seeds, cuts)


def complete_fanout(raw: bytes) -> bool:
    """Check every successful HTTP block without echoing header values."""
    failure_headers = {
        "x-iroha-fanout-routes-failed", "x-iroha-fanout-routes-denied",
        "x-iroha-fanout-routes-unavailable", "x-iroha-fanout-routes-not-found",
    }
    successful = False
    for line in raw.decode("iso-8859-1").splitlines():
        if line.startswith("HTTP/"):
            parts = line.split()
            successful = len(parts) >= 2 and re.fullmatch(r"2[0-9]{2}", parts[1]) is not None
        elif successful and ":" in line:
            name, value = line.split(":", 1)
            if name.strip().lower() in failure_headers and value.strip() != "0":
                return False
    return True


def read_curl_file(path: str, family: str, remaining: int) -> bytes:
    """Reject a replaced or incomplete stage before publishing any output."""
    fd, opened = _open_regular_nofollow(path, repo_root=None)
    try:
        suffix = OWNED_SUFFIX_RE.search(path)
        if (not Path(path).name.startswith(f"soraswap-curl-{family}.") or not suffix
                or (int(suffix[1]), int(suffix[2])) != (opened.st_dev, opened.st_ino)
                or opened.st_size > remaining):
            raise ConfigError("invalid protected curl file")
        _check_owned_output(fd, opened, path, opened.st_size)
        raw = _read_complete(fd, maximum=remaining)
        _check_owned_output(fd, opened, path, len(raw))
        if identity(os.fstat(fd)) != identity(opened):
            raise ConfigError("protected curl file changed during capture")
        return raw
    finally:
        os.close(fd)


def write_curl_bytes(fd: int, raw: bytes) -> None:
    view = memoryview(raw)
    while view:
        written = os.write(fd, view)
        if written <= 0:
            raise ConfigError("incomplete curl output write")
        view = view[written:]


def write_curl_body(path: str, raw: bytes, config: os.stat_result) -> None:
    # Delay truncation until after checking the opened destination.
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600)
    try:
        opened = os.fstat(fd)
        if (not stat.S_ISREG(opened.st_mode) or opened.st_nlink != 1
                or opened.st_uid != os.geteuid() or os.path.samestat(opened, config)):
            raise ConfigError("unsafe curl output destination")
        os.ftruncate(fd, 0)
        write_curl_bytes(fd, raw)
    finally:
        os.close(fd)


def release_curl_output(args: argparse.Namespace, data: dict[str, Any], config: os.stat_result) -> int:
    """Scan and release the same immutable bytes, including on curl failure."""
    try:
        check_sent_auth(data)
        families = ["stdout", "stderr", "headers"] + ["response"] * len(args.targets)
        remaining = MAX_DIAGNOSTIC_BYTES
        files = []
        for path, family in zip(args.staged, families, strict=True):
            raw = read_curl_file(path, family, remaining)
            remaining -= len(raw)
            files.append(raw)
        assert_output_has_no_credentials(b"".join(files), data, secret_files=[])
        # A trailing backslash in one component can mask an escape in the next.
        for raw in files:
            assert_output_has_no_credentials(raw, data, secret_files=[])
        if args.status == 0 and not complete_fanout(files[2]):
            return 3
        # Delivery omits headers and writes the response files before the streams.
        # Also check each requested name across nonconsecutive writes.
        outputs = files[3:] + files[:2]
        for payload in outputs:
            assert_output_has_no_credentials(payload, data, secret_files=[], protect_prefixes=True)
        assert_output_has_no_credentials(b"".join(outputs), data, secret_files=[], protect_prefixes=True)
        assert_output_has_no_credentials(b"".join(files[:2]), data, secret_files=[], protect_prefixes=True)
        grouped: dict[str, list[bytes]] = {}
        for target, body in zip(args.targets, files[3:], strict=True):
            grouped.setdefault(target, []).append(body)
        for bodies in grouped.values():
            assert_output_has_no_credentials(b"".join(bodies), data, secret_files=[], protect_prefixes=True)
    except (ConfigError, OSError, ValueError):
        return 1
    try:
        for target, body in zip(args.targets, files[3:], strict=True):
            write_curl_body(target, body, config)
        write_curl_bytes(1, files[0])
        write_curl_bytes(2, files[1])
    except (ConfigError, OSError, ValueError):
        return 4
    return 0


def local_treasury(
    client: Path,
    data: dict[str, Any],
    metadata: dict[str, Any],
    public_env: str,
    config_options: dict[str, Any],
    *,
    create: bool,
) -> None:
    """Install a complete local signer once, or return its validated public key."""
    if (
        public_env or client.name != "client.toml"
        or metadata["chain"] != "00000000-0000-0000-0000-000000000000"
        or not re.fullmatch(r"http://127\.0\.0\.1:[0-9]+/?", metadata["torii_url"])
        or metadata["chain_discriminant"] is None
    ):
        raise ConfigError("local treasury requires a generated loopback client")
    treasury = client.with_name("treasury.client.toml")
    if not create:
        signer, opened, selected = load_config(str(treasury), **config_options)
        if stat.S_IMODE(opened.st_mode) != 0o600 or opened.st_nlink != 1 or opened.st_uid != os.geteuid():
            raise ConfigError("local treasury client must have mode 0600, one hard link and be owned by the user")
        fields = ("chain", "network_id", "torii_url", "chain_discriminant")
        if any(selected[key] != metadata[key] for key in fields):
            raise ConfigError("local treasury must match the generated network and client")
        _nonempty_string(signer["account"].get("private_key"), "local treasury private key")
        if not public_key_role_ok(selected["account_public_key"], data["account"].get("private_key")):
            raise ConfigError("invalid local treasury public key")
        print(_nonempty_string(selected["account_public_key"], "local treasury public key"))
        return

    public_key, private_key = parse_secret_overrides()
    if not public_key or not private_key or public_key == metadata["account_public_key"]:
        raise ConfigError("local treasury requires a separate keypair")
    rendered = _render_config(
        data, metadata, public_env="",
        taira_chain_id=config_options["taira_chain_id"],
        taira_network_id=config_options["taira_network_id"],
        taira_discriminant=config_options["taira_discriminant"],
        public_key_override=public_key, private_key_override=private_key,
    )
    # Keep the staged file on the same filesystem. Never overwrite another
    # deploy's signer or let readers observe a partially written client.
    staged = create_owned_file(rendered, family="treasury", directory=str(treasury.parent))
    try:
        _rename_noreplace(staged, str(treasury))
    except ConfigError:
        unlink_owned_file(staged)
        raise


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo-root", required=True)
    parser.add_argument("--public-env", default="")
    parser.add_argument("--taira-chain-id", required=True)
    parser.add_argument("--taira-network-id", required=True)
    parser.add_argument("--taira-discriminant", type=int, required=True)
    subparsers = parser.add_subparsers(dest="command", required=True)

    inspect = subparsers.add_parser("inspect")
    inspect.add_argument("--config", required=True)
    inspect.add_argument("--production", action="store_true")
    inspect.add_argument("--format", choices=("metadata", "curl", "auth-toml"), default="metadata")

    materialize = subparsers.add_parser("materialize")
    materialize.add_argument("--config", required=True)
    materialize.add_argument("--production", action="store_true")
    materialize.add_argument("--family", default="cli-config")

    treasury = subparsers.add_parser("local-treasury")
    treasury.add_argument("--config", required=True)
    treasury.add_argument("--create", action="store_true")
    treasury.set_defaults(production=False)

    private_key = subparsers.add_parser("private-key-file")
    private_key.add_argument("--config", required=True)
    private_key.add_argument("--production", action="store_true")
    private_key.add_argument("--family", default="private-key")

    write_secret = subparsers.add_parser("write-secret")
    write_secret.add_argument("--family", default="secret")

    output_check = subparsers.add_parser("assert-output-clean")
    output_check.add_argument("--config", required=True)
    output_check.add_argument("--production", action="store_true")
    output_check.add_argument("--secret-file", action="append", default=[])

    release = subparsers.add_parser("release-curl-output")
    release.add_argument("--config", required=True)
    release.add_argument("--production", action="store_true")
    release.add_argument("--status", type=int, required=True)
    release.add_argument("--staged", nargs="+", required=True)
    release.add_argument("targets", nargs="*")

    unlink = subparsers.add_parser("unlink-owned")
    unlink.add_argument("--path", required=True)
    create_dir = subparsers.add_parser("create-owned-dir")
    create_dir.add_argument("--family", default="secrets")
    cleanup_dir = subparsers.add_parser("cleanup-owned-dir")
    cleanup_dir.add_argument("--path", required=True)
    return parser


def main() -> int:
    args = build_parser().parse_args()
    if args.command == "unlink-owned":
        unlink_owned_file(args.path)
        return 0
    if args.command == "create-owned-dir":
        print(create_owned_directory(family=args.family))
        return 0
    if args.command == "cleanup-owned-dir":
        cleanup_owned_directory(args.path)
        return 0
    if args.command == "write-secret":
        raw = sys.stdin.buffer.read(MAX_SECRET_BYTES + 1)
        if len(raw) > MAX_SECRET_BYTES:
            raise ConfigError("secret payload is too large")
        _report_owned_file(create_owned_file(raw, family=args.family))
        return 0

    config_options = dict(
        production=args.production,
        repo_root=args.repo_root,
        taira_chain_id=args.taira_chain_id,
        taira_network_id=args.taira_network_id,
        taira_discriminant=args.taira_discriminant,
    )
    data, config_stat, metadata = load_config(args.config, **config_options)
    if args.command == "release-curl-output":
        return release_curl_output(args, data, config_stat)
    if args.public_env == "testnet" and args.command in {"inspect", "private-key-file"}:
        # Bind reads and credential extraction to the same profile as CLI signing.
        _validate_taira_identity(
            data["account"], metadata, args.taira_chain_id, args.taira_network_id, args.taira_discriminant
        )
    if args.command == "local-treasury":
        local_treasury(Path(args.config), data, metadata, args.public_env, config_options, create=args.create)
        return 0
    if args.command == "assert-output-clean":
        raw = sys.stdin.buffer.read(MAX_DIAGNOSTIC_BYTES + 1)
        if len(raw) > MAX_DIAGNOSTIC_BYTES:
            raise ConfigError(f"command output exceeds {MAX_DIAGNOSTIC_BYTES} bytes")
        assert_output_has_no_credentials(raw, data, secret_files=args.secret_file, protect_prefixes=True)
        return 0
    if args.command == "inspect":
        if args.format == "metadata":
            rendered_metadata = json.dumps(metadata, separators=(",", ":"), ensure_ascii=False)
            if not public_key_role_ok(rendered_metadata, data["account"].get("private_key")):
                raise ConfigError("invalid public client metadata")
            print(rendered_metadata)
        elif args.format == "auth-toml":
            auth = data.get("basic_auth")
            if auth is not None:
                print("[basic_auth]")
                print(f"web_login = {_toml_string(auth['web_login'])}")
                print(f"password = {_toml_string(auth['password'])}")
        else:
            if not public_key_role_ok(metadata["torii_origin"], data["account"].get("private_key")):
                raise ConfigError("invalid public client origin")
            print(metadata["torii_origin"])
            # Command substitution strips trailing newlines. Use a sentinel
            # so an anonymous config cannot be misparsed as its own header.
            print(curl_auth_directive(data) or "-")
        return 0
    if args.command == "private-key-file":
        account = data.get("account")
        if not isinstance(account, dict):
            raise ConfigError("client config account must be a table")
        private_key = account.get("private_key")
        private_key = _nonempty_string(private_key, "client config account.private_key")
        _report_owned_file(create_owned_file((private_key + "\n").encode("utf-8"), family=args.family))
        return 0
    if args.command == "materialize":
        public_key_override, private_key_override = parse_secret_overrides()
        rendered = _render_config(
            data,
            metadata,
            public_env=args.public_env,
            taira_chain_id=args.taira_chain_id,
            taira_network_id=args.taira_network_id,
            taira_discriminant=args.taira_discriminant,
            public_key_override=public_key_override,
            private_key_override=private_key_override,
        )
        _report_owned_file(create_owned_file(rendered, family=args.family))
        return 0
    raise AssertionError(args.command)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ConfigError as exc:
        print(str(exc), file=sys.stderr)
        raise SystemExit(1)
