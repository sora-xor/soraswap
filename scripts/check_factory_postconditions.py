#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the factory's supply and balance bounds through the executor and pool."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from check_asset_access import graph
from contract_projection import separate
import pool_balance_clauses as pool
import proof_clauses
from verify_contract_proofs import (
    ROOT, Snapshot, check_exports, check_obligations, check_report, check_subject,
    permission_tokens, specification_hash,
)

FACTORY = Path("contracts/launchpad/sale_factory.ko")
CONTRACT = "launchpad.sale_factory"
SPEC = "7696d7d4b2b97f618fe4d91e8789cdbe6470484137fa764e2deb5615bf407fc1"
METHODS = {"seed_liquidity": 10, "finalize_sale_activation": 13}


def policy(snapshot: Snapshot) -> dict:
    result = tomllib.loads(snapshot.policy.decode())[CONTRACT]
    for name, count in METHODS.items():
        if result["units"][name] != count:
            raise ValueError(f"review the factory obligations for {name}")
        result["units"][name] += 2
    result["specification_sha256"] = SPEC
    result["source_obligations_sha256"] = "65742fd7e8b6a964a75fc627c6d46e589a03e207f6303a45fd4cfbf8f784415c"
    return result


def annotated(source: str) -> str:
    # Cancel the factory's own legs. The nested accounts and pair are
    # private to the executor and pool, even in the two-hop proof.
    base = "PaymentAsset.get(sale).unwrap_or(SaleAsset.get(sale).unwrap_or(fallback_asset()))"
    quote = "SaleAsset.get(sale).unwrap_or(PaymentAsset.get(sale).unwrap_or(fallback_asset()))"
    released = "TreasuryPaymentReleased.get(sale).unwrap_or(0)"
    treasury = "Treasury.get(sale).unwrap_or(FactoryOwner)"
    for name in METHODS:
        source = pool.insert(source, name, pool.SUPPLY)
        residual = pool.DELTA
        if name == "finalize_sale_activation":
            residual += (f" + {pool.row('context::authority()', quote, 'claim_inventory_amount')}"
                         f" - {pool.row('FactoryAccount', quote, 'claim_inventory_amount')}")
        residual += (f" + {pool.row('FactoryAccount', base, released)}"
                     f" - {pool.row(treasury, base, released)}")
        claim = pool.bounded(residual, "SeedPaymentUsed.get(sale).unwrap_or(0)",
                             "SeedSaleUsed.get(sale).unwrap_or(0)")
        source = pool.attach(source, name, [claim])
    return source


def check_program(original: str, extended: str) -> None:
    before, _ = separate(permission_tokens(original), set(METHODS))
    after, _ = separate(permission_tokens(extended), set(METHODS))
    if before != after or extended != annotated(original):
        raise ValueError("factory proof changed the program or expected annotations")


def check_missing(report: dict, *, partial: bool) -> None:
    pool.check_queued(report)
    if any(s.startswith("calls enter ") for s in report["assumptions"]):
        raise ValueError("incomplete chain unexpectedly imported a proof")
    units = report["units"]
    if partial:
        *units, dependency = units
        name = pool.CALLEES[pool.EXECUTOR]
        [failure] = dependency["obligations"]
        if (dependency["kind"] != "callee" or dependency["name"] != name
                or failure["id"] != f"SaleFactory::{name}/unsupported/0"
                or failure["status"] != "unsupported"
                or "specification that is not proved" not in failure["title"]):
            raise ValueError("expected rejection of the unproved executor")
    lost = [(c["id"], c["status"]) for unit in units
            for c in unit["obligations"] if c["status"] != "proved"]
    expected = [(f"SaleFactory::{name}/ensures/{i}", "unknown")
                for name, count in METHODS.items() for i in (count, count + 1)]
    if specification_hash(units) != SPEC or lost != expected:
        raise ValueError("an incomplete chain must lose exactly the four factory claims")


def verify(koto: Path, checker: Path, linked: pool.Inputs) -> None:
    snapshot = linked.snapshot
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    expected = policy(snapshot)
    original = snapshot.sources[ROOT / FACTORY].decode()
    extended = annotated(original)
    check_program(original, extended)
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    inputs = linked.files()
    inputs[FACTORY] = extended.encode()
    with tempfile.TemporaryDirectory(prefix="factory-proof-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        for name, data in inputs.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        command = [koto.resolve(), "verify", FACTORY, "--source-root", root, "--queued-ledger",
                   "--chain-discriminant", str(profile["chain_discriminant"])]
        for label, flags in (("opaque", []), ("partial", ["--callee", pool.EXECUTOR])):
            output = root / f"{label}.json"
            trial = subprocess.run([*command, *flags, "--report", output], cwd=root, capture_output=True)
            if trial.returncode != 8:
                raise ValueError(f"expected unproved factory obligations in {label} trial")
            report = json.loads(output.read_bytes())
            check_subject(report, FACTORY, expected, inputs[FACTORY])
            check_missing(report, partial=bool(flags))
        output, exports = root / "factory.json", root / "proofs"
        exports.mkdir()
        subprocess.run([*command, "--callee", pool.POOL, "--callee", pool.EXECUTOR,
                        "--lean", checker.resolve(), "--report", output, "--emit-lean", exports],
                       cwd=root, check=True)
        report = json.loads(output.read_bytes())
        linked.check_bindings(report, pool.POOL, pool.EXECUTOR)
        check_report(report, FACTORY, expected, version, source=inputs[FACTORY])
        check_obligations(FACTORY, check_exports(report, exports), expected, bytecode=False)
        prefix = CONTRACT + "."
        calls = {name.removeprefix(prefix): [c.removeprefix(prefix) for c in node.calls
                                            if c.startswith(prefix)]
                 for name, node in graph(snapshot).items() if name.startswith(prefix)}
        proof_clauses.check(CONTRACT, FACTORY, extended, report["units"], calls, expected["effects"])
