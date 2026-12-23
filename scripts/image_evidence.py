# SPDX-License-Identifier: Apache-2.0
"""Offline validation of public ImageEvidence snapshots against compared files.

The caller supplies a trusted expected network and a single build's Images.
Observing the instance, ABI and import bindings together at one chain state
is external. Neither the address checksum nor these JSON replies prove that.
"""
from __future__ import annotations

import base64
import binascii
from dataclasses import dataclass
import json
import re
from typing import TYPE_CHECKING, NoReturn

from check_argument_record import marked
from check_call_frames import CODE_DOMAIN
from iroha_canonical_request_auth import canonical_network_id_bytes
from iroha_i105 import GENERATORS

if TYPE_CHECKING:
    from verify_contract_proofs import Images


@dataclass(frozen=True)
class Instance:
    contract: str
    address: str
    space: int
    code_hash: str
    abi_hash: str
    imports: tuple[tuple[str, str], ...]


@dataclass(frozen=True)
class Artifact:
    network: bytes
    space: int
    code_hash: str
    code: bytes


@dataclass(frozen=True)
class Capture:
    network: bytes
    instances: tuple[Instance, ...]
    artifacts: tuple[Artifact, ...]


def _unique(pairs: list[tuple[str, object]]) -> dict:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON field")
    return result


def _invalid_number(_: str) -> NoReturn:
    raise ValueError("expected unsigned integer in image evidence")


def _unsigned(token: str) -> int:
    if token.startswith("-") or len(token) > 20 or int(token) >= 1 << 64:
        raise ValueError("dataspace_id must be an unsigned 64-bit integer")
    return int(token)


def _object(value: object, fields: set[str], label: str) -> dict:
    if type(value) is not dict or value.keys() != fields:
        raise ValueError(f"expected {label} object with exactly {sorted(fields)}")
    return value


def _hash(value: object, label: str) -> bytes:
    # NetworkId, code_hash and abi_hash all use the same Iroha Hash literal.
    try:
        body = canonical_network_id_bytes(value)
    except ValueError:
        raise ValueError(f"invalid canonical {label} literal or checksum") from None
    if not body[-1] & 1:
        raise ValueError(f"missing Iroha hash marker on {label}")
    return body


def _identity(row: dict) -> tuple[int, str]:
    space = row["dataspace_id"]
    if type(space) is not int:  # In particular, JSON true and false are not u64.
        raise ValueError("dataspace_id must be an unsigned 64-bit integer")
    return space, _hash(row["code_hash"], "code_hash").hex()


def _address(value: object, space: int) -> str:
    """Validate Iroha V1 Bech32m and the big-endian dataspace in its payload."""
    hrp = b"irohac"
    alphabet = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    if type(value) is not str or len(value) != 60 or not value.startswith("irohac1"):
        raise ValueError("invalid contract_address")
    try:
        digits = [alphabet.index(c) for c in value[7:]]
    except ValueError:
        raise ValueError("invalid contract_address alphabet") from None
    state = 1
    for digit in [x >> 5 for x in hrp] + [0] + [x & 31 for x in hrp] + digits:
        top = state >> 25
        state = ((state & 0x1ffffff) << 5) ^ digit
        for bit, poly in enumerate(GENERATORS):
            if top & (1 << bit):
                state ^= poly
    if state != 0x2bc830a3:
        raise ValueError("invalid contract_address checksum")
    # 47 symbols encode one version byte, eight space bytes and a 20-byte
    # commitment, followed by three zero bits. The final six are checksum.
    bits = 0
    for symbol in digits[:-6]:
        bits = (bits << 5) | symbol
    payload = (bits >> 3).to_bytes(29, "big")
    if bits & 7 or payload[0] != 1:
        raise ValueError("invalid contract_address padding or version")
    if int.from_bytes(payload[1:9], "big") != space:
        raise ValueError("contract_address encodes a different dataspace_id")
    return value


def _artifact(value: object, network: bytes) -> Artifact:
    reply = _object(value, {"network_id", "artifact_id", "code_b64"}, "artifact")
    observed = _hash(reply["network_id"], "artifact network_id")
    if observed != network:
        raise ValueError("artifact network_id mismatch")
    key = _object(reply["artifact_id"], {"dataspace_id", "code_hash"}, "artifact_id")
    space, code_hash = _identity(key)
    text = reply["code_b64"]
    if type(text) is not str or not text:
        raise ValueError("expected nonempty code_b64")
    try:
        code = base64.b64decode(text, validate=True)
    except (ValueError, binascii.Error):
        raise ValueError("invalid code_b64") from None
    if base64.b64encode(code).decode("ascii") != text:
        raise ValueError("noncanonical code_b64")
    if marked(CODE_DOMAIN + code).hex() != code_hash:
        raise ValueError("code_hash differs from the complete artifact digest")
    return Artifact(observed, space, code_hash, code)


def _instance(value: object, images: Images) -> Instance:
    row = _object(value, {"contract", "contract_address", "dataspace_id",
                          "code_hash", "abi_hash", "imports"}, "instance")
    name = row["contract"]
    if type(name) is not str or name not in images.files:
        raise ValueError("instance refers to an unknown contract")
    space, code_hash = _identity(row)
    address = _address(row["contract_address"], space)
    abi_hash = _hash(row["abi_hash"], "abi_hash").hex()
    targets = images.dependencies[name]
    links = _object(row["imports"], set(targets), f"{name} imports")
    if any(type(target) is not str for target in links.values()):
        raise ValueError(f"{name} imports must contain address strings")
    return Instance(name, address, space, code_hash, abi_hash,
                    tuple((key, links[key]) for key in targets))


def _catalog(images: Images) -> None:
    if not images.files or images.files.keys() != images.dependencies.keys():
        raise ValueError("empty or incomplete local image inventory")
    for key, file in images.files.items():
        if type(key) is not str or not re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+", key):
            raise ValueError("invalid contract key")
        if file.get("path") != "artifacts/compiled/" + key.replace(".", "/") + ".to":
            raise ValueError(f"{key} artifact path differs from its contract key")
        deps = images.dependencies[key]
        if len(deps) != len(set(deps)) or not set(deps) <= images.files.keys():
            raise ValueError(f"{key} has duplicate or unknown local dependencies")


def parse(raw: bytes, images: Images, network: str) -> Capture:
    """Check one UTF-8 snapshot. Preserve row and reply order, and catalog import order."""
    expected = _hash(network, "expected network_id")
    _catalog(images)
    if type(raw) is not bytes:
        raise ValueError("expected UTF-8 image evidence bytes")
    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique, parse_int=_unsigned,
                           parse_float=_invalid_number, parse_constant=_invalid_number)
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError):
        raise ValueError("invalid UTF-8 JSON image evidence") from None
    doc = _object(value, {"network_id", "instances", "artifacts"}, "image evidence")
    observed = _hash(doc["network_id"], "network_id")
    if observed != expected:
        raise ValueError("image evidence network_id mismatch")
    if type(doc["instances"]) is not list or type(doc["artifacts"]) is not list:
        raise ValueError("instances and artifacts must be arrays")
    instances = tuple(_instance(row, images) for row in doc["instances"])
    names = {row.address: row.contract for row in instances}
    if len(names) != len(instances):
        raise ValueError("duplicate contract_address")
    if set(names.values()) != images.files.keys():
        raise ValueError("instances do not cover the local catalog")
    artifacts = tuple(_artifact(reply, observed) for reply in doc["artifacts"])
    replies = {(item.space, item.code_hash): item for item in artifacts}
    if len(replies) != len(artifacts):
        raise ValueError("duplicate artifact identity")
    if replies.keys() != {(row.space, row.code_hash) for row in instances}:
        raise ValueError("missing or unused artifact identity")
    abis = {}
    for row in instances:
        for callee, address in row.imports:
            if names.get(address) != callee:
                raise ValueError(f"{row.contract} import does not resolve to {callee}")
        identity = row.space, row.code_hash
        if abis.setdefault(identity, row.abi_hash) != row.abi_hash:
            raise ValueError("conflicting abi_hash for one artifact identity")
        if replies[identity].code.hex() != images.files[row.contract].get("artifact_hex"):
            raise ValueError(f"{row.contract} reply bytes differ from local artifact")
    return Capture(observed, instances, artifacts)
