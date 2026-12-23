#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the additional TWAMM deposit, refund and payout claims independently."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

import check_tick_postconditions as tick
import check_twamm_payment_clauses as clauses
from contract_projection import separate
import pool_balance_clauses as pool
import proof_clauses
from twamm_payment_clauses import ALL_ROWS, CONFIG, QUIET, additions
from verify_contract_proofs import ROOT, Snapshot, check_exports, check_obligations, check_report

# Every successful exit repeats the ordered postconditions for its own method.
EXITS = {"schedule_twamm": 8, "cancel_twamm": 2, "remove_stale_twamm": 2, "claim_twamm": 2}
QUIET_EXITS = {name: 2 if name == "enter_withdrawal_only" else 1 for name in QUIET}
PUBLIC_EXITS = EXITS | QUIET_EXITS | {tick.TICK: 22}
ANNOTATED = {*EXITS, "allocate_slot", tick.RECORD, tick.SLICE, tick.TICK}
CLAUSES = "e2de8a894c955e5989e523d39d7d59b96556efd485d96775e037a468e1ceb799"
SPEC = "c6beb2ca85111bd357278c8b61d7116cd1732ae18a509f5cafcf0c58e8cad0de"
OBLIGATIONS = "cbb2cc8e7f53e2a830db0f128caca9158809dde31e9f05cf89a8524fc7a09bcf"


def policy(snapshot: Snapshot) -> dict:
    expected = tomllib.loads(snapshot.policy.decode())[tick.CONTRACT]
    extra = additions()
    for name, exits in EXITS.items():
        expected["units"][name] += exits * len(extra[name])
    for name, exits in QUIET_EXITS.items():
        expected["units"][name] = 4 * exits
    # Private summaries, all exits of the tick and two inductive loops.
    expected["units"].update(allocate_slot=18, record_twamm_fill=5,
                             settle_twamm_slice=18, native_twamm_tick=109)
    expected["specification_sha256"] = SPEC
    expected["source_obligations_sha256"] = OBLIGATIONS
    return expected


def annotated(original: str) -> str:
    extra = additions()
    if extra.keys() != EXITS.keys() or not all(extra.values()):
        raise ValueError("expected additional claims for all four TWAMM payment methods")
    source = original
    for name, claims in extra.items():
        source = pool.insert(source, name, "".join(f"        ensures({claim})\n" for claim in claims))
    # The slot search and the tick scan need their own preservation proofs.
    left, status = tick.counter("RemainingIn"), tick.counter("Status")
    live = (f"forall(Name key: {left} <= old({left}) && "
            f"implies({left} > 0, {status} == old({status})))")
    for name in ("allocate_slot", tick.RECORD, tick.SLICE, tick.TICK):
        at = source.index("\n    {", source.index(f"fn {name}("))
        claims = [CONFIG, ALL_ROWS] if name == "allocate_slot" else [CONFIG, live]
        source = source[:at] + "".join(f"\n        ensures({c})" for c in claims) + source[at:]
    for bound, invariants in (("invariant(chosen == 0)", [CONFIG, ALL_ROWS]),
                              ("handled <= 64)", [live, CONFIG])):
        if source.count(bound) != 1:
            raise ValueError("review TWAMM payment loops")
        source = source.replace(bound, bound + "".join(f" invariant({i})" for i in invariants))
    for name in QUIET:
        at = source.index(" {", source.index(f"kotoage fn {name}("))
        claims = [CONFIG, ALL_ROWS, tick.BALANCES, tick.SUPPLY]
        source = source[:at] + "".join(f"\n        ensures({c})" for c in claims) + "\n    " + source[at+1:]
    return source


def check_program(original: str, extended: str) -> None:
    public = {name for name, (kind, _, _) in tick.declarations(tick.tokens(original)).items()
              if kind == "kotoage"}
    if public != PUBLIC_EXITS.keys():
        raise ValueError("review hook mutating methods before certifying TWAMM histories")
    before, _ = separate(tick.tokens(original), ANNOTATED)
    after, digest = separate(tick.tokens(extended), ANNOTATED.union(QUIET))
    if before != after or digest != CLAUSES or extended != annotated(original):
        raise ValueError("TWAMM payment proof changed the program or reviewed annotations")
    clauses.check(extended, clauses.MODEL.read_text())


def check_coverage(source: str, units: list[dict], effects: dict[str, list[str]]) -> None:
    nodes = tick.extract(tick.CONTRACT, source, effects)
    prefix = tick.CONTRACT + "."
    calls = {name.removeprefix(prefix): [c.removeprefix(prefix) for c in node.calls if c in nodes]
             for name, node in nodes.items()}
    coverage = proof_clauses.check(tick.CONTRACT, tick.HOOK, source, units, calls, effects)
    for name, exits in PUBLIC_EXITS.items():
        posts = coverage.posts.get(prefix + name)
        # Tick balance and supply guarantees are checked with its linked imports.
        if (not posts or posts.proved != posts.declared * exits
                or name != tick.TICK and not (posts.balance and posts.supply)):
            raise ValueError(f"{name}: incomplete TWAMM payment postconditions")


def verify(koto: Path, checker: Path, linked: pool.Inputs) -> None:
    snapshot = linked.snapshot
    original = snapshot.sources[ROOT / tick.HOOK].decode()
    source = annotated(original)
    check_program(original, source)
    expected = policy(snapshot)
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    (ROOT / "tmp").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="twamm-payments-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        for name, data in linked.files().items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        (root / tick.HOOK).parent.mkdir(parents=True, exist_ok=True)
        (root / tick.HOOK).write_bytes(source.encode())
        output, exports = root / "payments.json", root / "proofs"
        exports.mkdir()
        subprocess.run([koto.resolve(), "verify", tick.HOOK, "--source-root", root, "--queued-ledger",
                        "--chain-discriminant", str(profile["chain_discriminant"]),
                        "--lean", checker.resolve(), "--report", output, "--emit-lean", exports],
                       cwd=root, check=True)
        report = json.loads(output.read_bytes())
        # The hook imports artifacts for compilation. These direct payment proofs
        # must stand on their own without any imported callee guarantees.
        linked.check_bindings(report)
        check_report(report, tick.HOOK, expected, version, source=source.encode())
        check_obligations(tick.HOOK, check_exports(report, exports), expected, bytecode=False)
        check_coverage(source, report["units"], expected["effects"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    linked = pool.Inputs.read()
    verify(args.koto, args.checker, linked)
    linked.verify_current()
    print("Lean checked TWAMM deposits, cancellation and stale-order refunds, and claims.")
