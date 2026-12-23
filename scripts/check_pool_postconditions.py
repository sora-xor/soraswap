#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the pool's portable claims in Lean and check both import chains."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from check_asset_access import graph
from check_native_quantities import definitions, statements
import check_executor_postconditions as executor
import check_router_postconditions as router
import check_factory_postconditions as factory
import check_tick_postconditions as tick
import pool_balance_clauses as pool
import proof_clauses
from verify_contract_proofs import ROOT, Snapshot, check_exports, check_obligations, check_report

CONTRACT = "dlmm.dlmm_pool"
MODEL = ROOT / "formal/SoraSwap/PoolChanges.lean"
POOL_SPEC = "62dcfffb616c545cd10ffe32426e1bf535aaf12eda3665e22399de6ae2292bc1"


def model_digest(source: str) -> str:
    """Bind the row tests and cancellation equations to the reviewed linked claims."""
    formulas = definitions(source, "choices gaps swapChanges seedChanges Query Pair Query.row "
                           "Query.read swapBalance seedBalance routerBalance executorBalance "
                           "routerResidual executorResidual routerOps executorOps "
                           "bounded Scan Sale factoryResidual leg factoryOps")
    results = statements(source, "swap_iff seed_iff router_iff executor_iff router_paid executor_paid "
                         "router_bound tick_bound executor_bound bound_attained "
                         "factory_paid factory_configured")
    pins = [formulas, results, POOL_SPEC, router.POLICY["specification_sha256"],
            executor.POLICY["specification_sha256"], factory.SPEC, tick.TICK_SPEC]
    return sha256(json.dumps(pins, separators=(",", ":")).encode()).hexdigest()


def check_model(source: str) -> None:
    if model_digest(source) != "f721dc92d025f83cdf07db3fb6828a1b0d350ead15e84373232b29e41ba01a59":
        raise ValueError("review the Lean row equations and linked contract clauses together")


def policy(snapshot: Snapshot) -> dict:
    # Keep every ordinary proof unit and all its original obligations.
    result = tomllib.loads(snapshot.policy.decode())[CONTRACT]
    for name in pool.SWAPS:
        result["units"][name] += 7
    result["units"][pool.SEED] += 1
    result["specification_sha256"] = POOL_SPEC
    result["source_obligations_sha256"] = "fe7dc8a4d72847f2dbfdfdbf2db945276650c4a496ba831cc222b65d07b51d87"
    return result


def verify(koto: Path, checker: Path, linked: pool.Inputs) -> None:
    snapshot = linked.snapshot
    # --callee imports a verified specification. Replay its additional
    # certificates explicitly too, as caller exports only cover the caller.
    expected = policy(snapshot)
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    source = linked.sources[pool.POOL]
    with tempfile.TemporaryDirectory(prefix="pool-proof-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        (root / pool.POOL).parent.mkdir(parents=True)
        (root / pool.POOL).write_bytes(source)
        output, exports = root / "pool.json", root / "proofs"
        exports.mkdir()
        subprocess.run([koto.resolve(), "verify", pool.POOL, "--source-root", root, "--queued-ledger",
                        "--chain-discriminant", str(profile["chain_discriminant"]),
                        "--lean", checker.resolve(), "--report", output, "--emit-lean", exports],
                       cwd=root, check=True)
        report = json.loads(output.read_bytes())
        linked.check_bindings(report)
        check_report(report, pool.POOL, expected, version, source=source)
        check_obligations(pool.POOL, check_exports(report, exports), expected, bytecode=False)
        prefix = CONTRACT + "."
        calls = {name.removeprefix(prefix): [c.removeprefix(prefix) for c in node.calls
                                            if c.startswith(prefix)]
                 for name, node in graph(snapshot).items() if name.startswith(prefix)}
        proof_clauses.check(CONTRACT, pool.POOL, source.decode(), report["units"], calls,
                            expected["effects"])


def check_all(koto: Path, checker: Path) -> None:
    check_model(MODEL.read_text())
    linked = pool.Inputs.read()
    checks = (verify, router.verify, executor.verify, factory.verify, tick.verify)
    with ThreadPoolExecutor(max_workers=len(checks)) as workers:
        jobs = [workers.submit(run, koto, checker, linked)
                for run in checks]
        for job in jobs:
            job.result()
    linked.verify_current()
    check_model(MODEL.read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    check_all(args.koto, args.checker)
    print("Lean checked supply and balance bounds on both DLMM import chains, including "
          "trading ticks, per-order accounting and unchanged balances for zero fills.")
