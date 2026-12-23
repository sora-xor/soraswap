#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Additional router postconditions that depend on the proved DLMM pool import.

The regular build checks a contract alone. Supply the callee only to the verifier,
unfolding the private helper in a temporary copy with additional public guarantees
for each swap. The ordinary proof checks the helper summary.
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

CONTRACT = "dlmm.dlmm_router"
ROUTER = pool.ROUTER
POOL = pool.POOL
SELECT = pool.SELECT
HELPER = "route_swap_impl"
INPUTS = pool.INPUTS
annotated = pool.router_source
POLICY = {
    "seiyaku": "DlmmRouter",
    "units": {"route_swap_impl": 4, "route_swap": 42, "route_exact_in_base": 21,
              "route_exact_in_quote": 21},
    "specification_sha256": "ce9f5f38d4254b2a05e1b91b464cd20b5cec5c46ff77a6ee750f4d3440aafcff",
    "source_obligations_sha256": "bc351c81db8392a4ea777b27db29dc0257d39dc2e5f287068e4e57143f21d598",
}


def check_program(original: str, extended: str) -> None:
    before, _ = separate(permission_tokens(original), {*INPUTS, HELPER})
    after, _ = separate(permission_tokens(extended), {*INPUTS, HELPER})
    if before != after or extended != annotated(original):
        raise ValueError("router verification changed the program or the expected annotations")


def check_opaque(report: dict) -> None:
    if specification_hash(report["units"]) != POLICY["specification_sha256"]:
        raise ValueError("opaque pool trial used different swap obligations")
    pool.check_queued(report)
    if any(s.startswith("calls enter ") for s in report["assumptions"]):
        raise ValueError("opaque trial unexpectedly used an imported proof")
    refused = {}
    for unit in report["units"]:
        lost = []
        for claim in unit["obligations"]:
            if claim["status"] == "proved":
                continue
            if claim["kind"] != "ensures" or claim["status"] != "unknown":
                raise ValueError("unexpected failure with opaque pool")
            title = claim["title"]
            if title == "result >= min_out":
                lost.append("minimum")
            elif "ledger::asset::total_supply" in title:
                lost.append("supply")
            elif pool.BALANCE in title:
                lost.append("balance")
            else:
                raise ValueError("lost an unrelated router postcondition")
        if lost:
            refused[unit["name"]] = lost
    per_path = ["minimum", "supply"] + ["balance"] * 8
    expected = {fn: per_path * (2 if fn == "route_swap" else 1) for fn in INPUTS}
    if refused != expected:
        raise ValueError(f"unexpected unproved claims without pool: {refused}")


def verify(koto: Path, checker: Path, linked: pool.Inputs) -> None:
    snapshot = linked.snapshot
    project = tomllib.loads(snapshot.manifest.decode())
    profile = project["profiles"]["local"]
    original = snapshot.sources[ROOT / ROUTER].decode()
    extended = linked.sources[ROUTER].decode()
    check_program(original, extended)
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    inputs = linked.files()
    with tempfile.TemporaryDirectory(prefix="router-proof-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        for name, data in inputs.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        exports = root / "proofs"
        exports.mkdir()
        output = root / "router.json"
        command = [koto.resolve(), "verify", ROUTER, "--source-root", root, "--queued-ledger",
                   "--chain-discriminant", str(profile["chain_discriminant"])]
        # Hiding the pool must lose all ten added claims on every return path.
        hidden = root / "opaque.json"
        trial = subprocess.run([*command, "--report", hidden], cwd=root, capture_output=True)
        if trial.returncode != 8:
            raise ValueError("expected the swap proof to require the pool")
        opaque = json.loads(hidden.read_bytes())
        check_subject(opaque, ROUTER, POLICY, inputs[ROUTER])
        check_opaque(opaque)
        subprocess.run([*command, "--callee", POOL, "--lean", checker.resolve(),
                        "--report", output, "--emit-lean", exports], cwd=root, check=True)
        report = json.loads(output.read_bytes())
        linked.check_bindings(report, POOL)
        check_report(report, ROUTER, POLICY, version, source=inputs[ROUTER])
        check_obligations(ROUTER, check_exports(report, exports), POLICY, bytecode=False)
        # The executable graph is unchanged. Attribute every inlined claim
        # to the corresponding site in the verification-only source.
        prefix = CONTRACT + "."
        calls = {name.removeprefix(prefix): [c.removeprefix(prefix) for c in node.calls
                                            if c.startswith(prefix)]
                 for name, node in graph(snapshot).items() if name.startswith(prefix)}
        effects = tomllib.loads(snapshot.policy.decode())[CONTRACT]["effects"]
        proof_clauses.check(CONTRACT, ROUTER, extended, report["units"], calls, effects)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    linked = pool.Inputs.read()
    verify(args.koto, args.checker, linked)
    linked.verify_current()
    print("Lean checked the pool-dependent minimum, balance and supply guarantees for all router swaps.")
