#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check bridge registry and settlement guarantees on every successful exit."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

import bridge_clauses as g
from check_asset_access import declarations, extract
import check_bridge_clauses as translation
from contract_projection import separate
import proof_clauses
import verify_contract_proofs as proofs

ROOT = proofs.ROOT
CLAUSES = "45235eb115335856e4ea7aaff9c19e6557a7c820f21784fb4a00e014f18647b0"
SPEC = "a544b9ac151ba63ccbda1471465bbec39237c1c4c3761ca672abd93eb492ce99"
OBLIGATIONS = "65d2e53ae024793cf5baea8d96d5845f04f670d0a512af37cf81e411c10eb4b8"
EXITS = {
    g.ROTATE: 1, g.ENABLE: 2, g.REGISTER: 1, g.BIND: 4, g.OPEN: 2, g.GOVERN: 2,
    g.PAUSE: 2, g.RESUME: 2, g.FREEZE: 2, g.LIFT: 1, g.SEND: 1, g.RECEIVE: 1,
}
ROLES = {**dict.fromkeys((g.ROTATE, g.ENABLE, g.FREEZE, g.LIFT), "admin"),
         **dict.fromkeys((g.BIND, g.OPEN, g.GOVERN, g.PAUSE, g.RESUME), "entry"),
         **dict.fromkeys((g.REGISTER, g.SEND, g.RECEIVE), "assetOps")}


def policy(snapshot: proofs.Snapshot) -> dict:
    expected = tomllib.loads(snapshot.policy.decode())[g.CONTRACT]
    counts = expected["units"]
    counts["hajimari"] = len(g.INITIAL)
    for name, exits in EXITS.items():
        counts[name] = counts.get(name, 0) + exits * len(g.additions(name))
    expected["specification_sha256"] = SPEC
    expected["source_obligations_sha256"] = OBLIGATIONS
    return expected


def check_program(original: str, extended: str) -> None:
    words = proofs.permission_tokens(original)
    actual = {name: (kind, role) for name, (kind, role, _) in declarations(words).items()
              if kind not in {"private", "view"}}
    required = {name: ("kotoage", role) for name, role in ROLES.items()}
    required["hajimari"] = ("hajimari", "initializer")
    if actual != required or set(EXITS) != set(g.METHODS) or actual.keys() != translation.METHODS.keys():
        raise ValueError("review bridge authority and method inventory")
    before, _ = separate(words, {g.REGISTER, g.SEND, g.RECEIVE})
    after, digest = separate(proofs.permission_tokens(extended), set(required))
    if before != after or digest != CLAUSES or extended != g.annotated(original):
        raise ValueError("bridge proof must preserve the program and reviewed annotations")
    translation.check(extended, translation.MODEL.read_text())


def check_coverage(source: str, units: list[dict], effects: dict[str, list[str]]) -> None:
    nodes = extract(g.CONTRACT, source, effects)
    prefix = g.CONTRACT + "."
    calls = {name.removeprefix(prefix): [c.removeprefix(prefix) for c in node.calls if c in nodes]
             for name, node in nodes.items()}
    sites = proof_clauses.check(g.CONTRACT, g.BRIDGE, source, units, calls, effects)
    init = [u for u in units if u["kind"] != "bytecode" and u["name"] == "hajimari"]
    if (len(init) != 1 or init[0]["kind"] != "hajimari"
            or len(init[0]["obligations"]) != len(g.INITIAL)):
        raise ValueError("missing bridge initializer guarantees")
    for name, exits in EXITS.items():
        post = sites.posts.get(prefix + name)
        if (not post or not post.balance or not post.supply
                or post.proved != post.declared * exits):
            raise ValueError(f"{name}: incomplete bridge guarantees")


def images(snapshot: proofs.Snapshot) -> proofs.Images:
    contracts = tomllib.loads(snapshot.manifest.decode())["contracts"]
    bridge, = [c for c in contracts if c["name"] == g.CONTRACT]
    if Path(bridge["source"]) != g.BRIDGE:
        raise ValueError("unexpected bridge source")
    return proofs.Images.read([bridge], ROOT)


def check_result(report: dict, exports: Path, version: str, source: str, expected: dict,
                 compiled: proofs.Images | None) -> None:
    bytecode = compiled is not None
    assumptions = list(proofs.QUEUED_ASSUMPTIONS)
    if bytecode:
        assumptions.append("the bytecode comparison covers executions that do not run out of gas, memory, "
                           "stack or state size, and assumes that every durable scalar exists at the entries "
                           "other than `hajimari`")
    if report["assumptions"] != assumptions:
        raise ValueError("bridge proof requires queued ledger and no imported guarantees")
    proofs.check_report(report, g.BRIDGE, expected, version, source=source.encode(), bytecode=bytecode)
    proofs.check_obligations(g.BRIDGE, proofs.check_exports(report, exports), expected, bytecode=bytecode)
    check_coverage(source, report["units"], expected["effects"])
    if compiled is not None:
        compiled.verify({g.CONTRACT: report["subject"]}, exports.parent)


def verify(koto: Path, checker: Path, bytecode: bool) -> None:
    snapshot = proofs.Snapshot.read(ROOT)
    compiled = images(snapshot) if bytecode else None
    original = snapshot.sources[ROOT / g.BRIDGE].decode()
    extended = g.annotated(original)
    check_program(original, extended)
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    (ROOT / "tmp").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="bridge-lean-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        (root / g.BRIDGE).parent.mkdir(parents=True)
        (root / g.BRIDGE).write_bytes(extended.encode())
        output, exports = root / "bridge.json", root / "proofs"
        exports.mkdir()
        command = [koto.resolve(), "verify", g.BRIDGE, "--source-root", root, "--queued-ledger",
                   "--chain-discriminant", str(profile["chain_discriminant"]), "--report", output,
                   "--lean", checker.resolve(), "--emit-lean", exports]
        if bytecode:
            command.extend(["--bytecode", "--include-artifacts"])
        subprocess.run(command, check=True, cwd=root)
        check_result(json.loads(output.read_bytes()), exports, version, extended, policy(snapshot), compiled)
    snapshot.verify_current(ROOT)
    if bytecode and images(snapshot) != compiled:
        raise ValueError("compiled bridge changed during verification")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--bytecode", action="store_true")
    args = parser.parse_args()
    verify(args.koto, args.checker, args.bytecode)
    print("Lean checked bridge initialization, registry changes and both settlement directions.")

