#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare local public declarations, embedded C10 selectors and manifest sidecars.

The full C10 generator calls extend to certify this table against the same
Loaded files and AssetAccess bundle as the control-flow proof. The standalone
command compares only the selector projections, without building new images.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import tomllib

import c10_header
import check_asset_access as access
from check_c10_targets import artifact_hash
from code_header import _fields
from iroha_canonical_request_auth import _iroha_literal_crc16
from verify_contract_proofs import Images, ROOT, Snapshot, permission_tokens

KINDS = ("kotoage", "view", "hajimari", "kaizen")
NAMED = {v: k for k, v in access.ROLES.items() if k != "anyone"}


@dataclass(frozen=True)
class Row:
    contract: str
    selector: str
    pc: int
    kind: str
    role: str

    def lean(self) -> str:
        if self.role == "initializer":
            auth = ".runtimeLifecycle"
        elif self.role == "anyone":
            auth = ".anyone"
        else:
            auth = f'.permission "{NAMED[self.role]}"'
        return f'⟨"{self.contract}","{self.selector}",{self.pc},.{self.kind},{auth}⟩'


@dataclass(frozen=True)
class Table:
    seiyaku: str
    permissions: list[str]
    rows: list[Row]

    def lean(self) -> str:
        entries = ",\n".join(r.lean() for r in self.rows)
        return f'⟨"{self.seiyaku}",{json.dumps(self.permissions)},[\n{entries}]⟩'


def _identifier(data: bytes) -> str:
    name, = _fields(data, 1)
    if not re.fullmatch(rb"[a-zA-Z_][a-zA-Z_0-9]*", name):
        raise ValueError("invalid C10 selector identifier")
    return name.decode("ascii")


def _vector(data: bytes) -> list[bytes]:
    count = int.from_bytes(data[:8], "little")
    if 8 + count > len(data):
        raise ValueError("invalid C10 declaration count")
    return _fields(data[8:], count)


def _role(auth: bytes, permissions: list[str]) -> str:
    if auth == bytes(4):
        return "anyone"
    if auth == b"\x02\0\0\0":
        return "initializer"
    if auth[:4] != b"\x01\0\0\0":
        raise ValueError("invalid C10 authorization")
    name, = _fields(auth[4:], 1)
    permission = _identifier(name)
    if permission not in permissions or permission not in NAMED.values():
        raise ValueError("undeclared or unknown C10 permission")
    return access.ROLES[permission]


def decode(contract: str, raw: bytes) -> Table:
    """Reuse C10 header checks, then decode the explicit policy of each row."""
    if not re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+", contract):
        raise ValueError("invalid C10 selector contract")
    _, _, methods = c10_header.parse(raw)
    interface = _fields(raw[96:96 + int.from_bytes(raw[79:87], "little")], 14)
    permissions = []
    for declaration in _vector(interface[5]):
        name, scope = _fields(declaration, 2)
        if scope != bytes(4):
            raise ValueError(f"{contract}: expected an instance-scoped permission")
        permissions.append(_identifier(name))
    if permissions != sorted(set(permissions)) or not set(permissions) <= set(NAMED.values()):
        raise ValueError(f"{contract}: noncanonical or unknown permission declarations")
    rows = []
    for data, (name, pc) in zip(_vector(interface[8]), methods, strict=True):
        fields = _fields(data, 13)
        k = int.from_bytes(fields[1], "little")
        if len(fields[1]) != 4 or k >= len(KINDS):
            raise ValueError(f"{contract}.{name}: invalid C10 entrypoint kind")
        kind = KINDS[k]
        role = _role(fields[6], permissions)
        lifecycle = kind in ("hajimari", "kaizen")
        if lifecycle != (role == "initializer") or (lifecycle and name != kind):
            raise ValueError(f"{contract}.{name}: inconsistent C10 lifecycle policy")
        rows.append(Row(contract, name, pc, kind, role))
    return Table(_identifier(interface[0]), permissions, rows)


def declarations(source: str) -> tuple[str, list[str]]:
    """Read the local seiyaku and its top-level instance declarations only."""
    words = permission_tokens(source)
    if len(words) < 3 or words[0] != "seiyaku" or words[2] != "{":
        raise ValueError("expected a seiyaku declaration")
    depth = 0
    permissions = []
    for i, word in enumerate(words):
        depth += int(word == "{") - int(word == "}")
        if depth == 1 and word == "permission":
            if (i + 2 >= len(words) or words[i+2] != ";" or words[i+1] not in NAMED.values()
                    or words[i-1] not in ("{", ";", "}")):
                raise ValueError(f"{words[1]}: unsupported permission declaration")
            permissions.append(words[i+1])
    if depth or len(set(permissions)) != len(permissions):
        raise ValueError(f"{words[1]}: malformed or repeated permission declaration")
    return words[1], sorted(permissions)


def extract(images: Images, snapshot: Snapshot, nodes: dict[str, access.Function]) -> list[Table]:
    contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
    if not contracts or list(images.files) != [item["name"] for item in contracts]:
        raise ValueError("C10 selector images differ from source inventory")
    tables = []
    public = {key: (node.kind, node.role) for key, node in nodes.items() if node.kind != "private"}
    for item in contracts:
        owner = item["name"]
        source = snapshot.sources[ROOT / item["source"]].decode()
        table = decode(owner, bytes.fromhex(images.files[owner]["artifact_hex"]))
        if declarations(source) != (table.seiyaku, table.permissions):
            raise ValueError(f"{owner}: C10 contract identity or permissions differ from source")
        for row in table.rows:
            label = owner + "." + row.selector
            if public.pop(label, None) != (row.kind, row.role):
                raise ValueError(f"{label}: C10 selector, kind or authorization differs from source")
        tables.append(table)
    if public:
        raise ValueError(f"missing C10 selectors: {sorted(public)}")
    return tables


def extend(source: str, images: Images, snapshot: Snapshot,
           nodes: dict[str, access.Function]) -> tuple[str, str]:
    """Certify all byte PCs, names, kinds, policies and source-plan links."""
    tables = extract(images, snapshot, nodes)
    public = sorted(key for key, node in nodes.items() if node.kind != "private")
    rows = [row for table in tables for row in table.rows]
    indices = [public.index(row.contract + "." + row.selector) for row in rows]
    proof = "\n".join([
        "import SoraSwap.CodeC10Selectors", source,
        "def selectorTables : List SoraSwap.CodeC10Selectors.Table := [",
        ",\n".join(table.lean() for table in tables) + "]",
        "def selectors : List SoraSwap.CodeC10Selectors.Row := selectorTables.flatMap (·.rows)",
        "theorem selectorCheck : SoraSwap.CodeC10Selectors.Verified compiled bundle selectors :=",
        f"  SoraSwap.CodeC10Selectors.verified controlFlow selectorTables {indices}",
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        access.theorem_audit(("selectorCheck",)),
    ])
    return proof, (f"Lean checked {len(rows)} C10 named selectors, byte PCs, invocation kinds "
                   f"and authorizations in {len(tables)} contracts.")


def _hash(data: bytes) -> str:
    body = data.hex().upper()
    return f"hash:{body}#{_iroha_literal_crc16('hash', body):04X}"


def _object(pairs: list[tuple[str, object]]) -> dict:
    value = dict(pairs)
    if len(pairs) != len(value):
        raise ValueError("ambiguous C10 sidecar field")
    return value


def check_manifest(contract: str, raw: bytes, sidecar: bytes) -> None:
    """Check the public projection and image identity, excluding unrelated schemas."""
    table = decode(contract, raw)
    doc = json.loads(sidecar.decode(), object_pairs_hook=_object)
    if (not isinstance(doc, dict) or doc.get("seiyaku_name") != table.seiyaku
            or type(doc.get("features_bitmap")) is not int or doc["features_bitmap"] != raw[6]
            or doc.get("code_hash") != _hash(artifact_hash(raw).to_bytes(32, "little"))
            or doc.get("abi_hash") != _hash(c10_header.ABI)):
        raise ValueError(f"{contract}: inconsistent C10 selector manifest identity")
    declarations = [{"name": name, "scope": {"kind": "Instance", "value": None}}
                    for name in table.permissions]
    if doc.get("permissions") != declarations:
        raise ValueError(f"{contract}: inconsistent C10 manifest permissions")
    entries = doc.get("entrypoints")
    if not isinstance(entries, list) or len(entries) != len(table.rows):
        raise ValueError(f"{contract}: inconsistent C10 manifest entrypoint count")
    for entry, row in zip(entries, table.rows, strict=True):
        auth = {"initializer": "RuntimeLifecycle", "anyone": "Anyone"}.get(row.role, "Permission")
        if (not isinstance(entry, dict) or entry.get("name") != row.selector
                or entry.get("kind") != {"kind": row.kind.capitalize(), "value": None}
                or entry.get("authorization") != {"kind": auth, "value": NAMED.get(row.role)}):
            raise ValueError(f"{contract}.{row.selector}: inconsistent C10 manifest selector")


def manifests(images: Images, snapshot: Snapshot, root: Path) -> tuple[bytes, ...]:
    """Return the checked sidecar snapshot for comparisons across proof replay."""
    contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
    if not contracts or list(images.files) != [item["name"] for item in contracts]:
        raise ValueError("C10 selector sidecars differ from image inventory")
    data = []
    for item in contracts:
        owner = item["name"]
        path = (root / item["artifact"]).with_suffix(".manifest.json")
        if path.resolve() != path or not path.is_file():
            raise ValueError(f"{owner}: invalid C10 selector manifest path")
        sidecar = path.read_bytes()
        check_manifest(owner, bytes.fromhex(images.files[owner]["artifact_hex"]), sidecar)
        data.append(sidecar)
    return tuple(data)


def main() -> None:
    from check_c10 import read_build

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-root", type=Path, default=ROOT)
    root = parser.parse_args().build_root.resolve()
    snapshot = Snapshot.read(ROOT)
    images = read_build(snapshot, root)
    tables = extract(images, snapshot, access.graph(snapshot))
    manifests(images, snapshot, root)
    snapshot.verify_current(ROOT)
    print(f"Matched {sum(len(t.rows) for t in tables)} named selectors and invocation policies "
          f"in {len(tables)} local C10 images, sidecars and source declarations.")


if __name__ == "__main__":
    main()
