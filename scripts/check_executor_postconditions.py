#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Prove the launchpad executor bounds balance changes and preserves supply after arbitrary queued effects.

Check the ordinary contract first. In a temporary copy, unfold the private
transfers so the public proof uses both balance updates at the pool call.
Only an imported, proved pool can establish the three new guarantees.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from check_asset_access import graph
from contract_projection import separate
import proof_clauses
import pool_balance_clauses as pool
from verify_contract_proofs import (
    ROOT, check_exports, check_obligations, check_report, check_subject, permission_tokens,
    specification_hash,
)

CONTRACT = "launchpad.liquidity_executor"
EXECUTOR = pool.EXECUTOR
annotated = pool.executor_source
POLICY = {
    "seiyaku": "LaunchpadLiquidityExecutor",
    "units": {"seed_liquidity": 5},
    "specification_sha256": "b849af6224700fb56cad47c707c4d46e5f732fdd33eeee3249f08fe972582f55",
    "source_obligations_sha256": "2677795744c2bad1b8b097dacdc53bdfdda7fa78e118d24be7faf8e747f20ac5",
}


def check_program(original: str, extended: str) -> None:
    before, _ = separate(permission_tokens(original), {"move_seed", "seed_liquidity"})
    after, _ = separate(permission_tokens(extended), set(POLICY["units"]))
    if before != after or extended != annotated(original):
        raise ValueError("executor proof changed the program or expected annotations")


def check_opaque(report: dict) -> None:
    if specification_hash(report["units"]) != POLICY["specification_sha256"]:
        raise ValueError("opaque pool trial used different executor obligations")
    pool.check_queued(report)
    if any(s.startswith("calls enter ") for s in report["assumptions"]):
        raise ValueError("opaque trial unexpectedly used an imported proof")
    lost = [(unit["name"], claim["id"], claim["status"])
            for unit in report["units"] for claim in unit["obligations"]
            if claim["status"] != "proved"]
    prefix = "LaunchpadLiquidityExecutor::seed_liquidity/ensures/"
    if lost != [("seed_liquidity", prefix + i, "unknown") for i in ("2", "3", "4")]:
        raise ValueError("hiding the pool must lose exactly the supply and balance guarantees")


def verify(koto: Path, checker: Path, linked: pool.Inputs) -> None:
    snapshot = linked.snapshot
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    original = snapshot.sources[ROOT / EXECUTOR].decode()
    extended = linked.sources[EXECUTOR].decode()
    check_program(original, extended)
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    inputs = linked.files()
    inputs[EXECUTOR] = original.encode()
    prefix = CONTRACT + "."
    calls = {name.removeprefix(prefix): [target.removeprefix(prefix) for target in node.calls
                                        if target.startswith(prefix)]
             for name, node in graph(snapshot).items() if name.startswith(prefix)}
    ordinary = tomllib.loads(snapshot.policy.decode())[CONTRACT]
    with tempfile.TemporaryDirectory(prefix="executor-proof-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        for name, data in inputs.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        command = [koto.resolve(), "verify", EXECUTOR, "--source-root", root,
                   "--chain-discriminant", str(profile["chain_discriminant"])]

        def prove(label: str, source: str, policy: dict, writers: dict, *options: str | Path) -> dict:
            output, exports = root / f"{label}.json", root / label
            exports.mkdir()
            subprocess.run([*command, *options, "--lean", checker.resolve(), "--report", output,
                            "--emit-lean", exports], cwd=root, check=True)
            report = json.loads(output.read_bytes())
            check_report(report, EXECUTOR, policy, version, source=source.encode())
            check_obligations(EXECUTOR, check_exports(report, exports), policy, bytecode=False)
            proof_clauses.check(CONTRACT, EXECUTOR, source, report["units"], calls, writers)
            return report

        # Check every direct writer before unfolding both uses in the linked proof.
        prove("ordinary", original, ordinary, ordinary["effects"])
        (root / EXECUTOR).write_bytes(extended.encode())
        command.append("--queued-ledger")
        hidden = root / "opaque.json"
        trial = subprocess.run([*command, "--report", hidden], cwd=root, capture_output=True)
        if trial.returncode != 8:
            raise ValueError("expected the executor proof to require the pool")
        opaque = json.loads(hidden.read_bytes())
        check_subject(opaque, EXECUTOR, POLICY, extended.encode())
        check_opaque(opaque)
        report = prove("linked", extended, POLICY, {}, "--callee", pool.POOL)
        linked.check_bindings(report, pool.POOL)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    linked = pool.Inputs.read()
    verify(args.koto, args.checker, linked)
    linked.verify_current()
    print("Lean checked the balance and supply guarantees through the launchpad executor and DLMM pool.")
