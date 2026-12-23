#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check TWAMM supply, trading bounds, cumulative order changes and quiet paths.

The verifier observes balances and supply. A separate assertion and call
graph check exclude even offsetting writes on inactive, early, empty and
recovery ticks. An on-time tick can still obtain quotes and process zero
orders. Use the change in executed input and output across all order maps
to bound every balance on a trading tick, even across multiple fills.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from check_asset_access import declarations, extract
from contract_projection import separate
import pool_balance_clauses as pool
import proof_clauses
from verify_contract_proofs import (
    ROOT, Snapshot, check_exports, check_obligations, check_report, check_subject,
    permission_tokens as tokens, specification_hash,
)

CONTRACT = "dlmm_hooks.hook_manager"
HOOK = Path("contracts/dlmm_hooks/hook_manager.ko")
TICK = "native_twamm_tick"
SLICE = "settle_twamm_slice"
RECORD = "record_twamm_fill"
INACTIVE = ("old(HookManagerInitialized) == 0 || old(HookManagerWithdrawalOnly) == 1"
            " || old(TwammTriggerEnabled) == 0")
HEIGHT = "context::block_height()"
DUE = "old(TwammLastTickSlot) + old(TwammCadenceSlots)"
EMPTY = "old(TwammActiveOrderCount) == 0"
RETURN = f"{INACTIVE} || {HEIGHT} < {DUE}"
QUIET = f"{INACTIVE} || {HEIGHT} != {DUE} || {EMPTY}"
SUPPLY = ("forall(AssetDefinitionId coin: ledger::asset::total_supply(asset_definition: coin)"
          " == old(ledger::asset::total_supply(asset_definition: coin)))")
BALANCES = ("forall(AccountId who, AssetDefinitionId coin:"
            " ledger::asset::balance(account: who, asset_definition: coin)"
            " == old(ledger::asset::balance(account: who, asset_definition: coin)))")
GUARD = f"prove(!({QUIET}));"
TICK_SPEC = "e7a35c6133421b4db9cf230790531a2caaacb2b718ce113c717128e9d74331cc"
CONTROL_HASH = "df59e216d33d9377da379bf9211d94b9c990d6d19b714429dade570c35425ee6"


def change(field: str) -> str:
    value = f"TwammOrder{field}.get(order_id).unwrap_or(0)"
    return f"({value} - old({value}))"


# The helper returns a count, not the router's output. Recover the
# payment from the actual order rather than leaving it existential.
PAID = change("ExecutedOut")
FILL = (f"implies(result == 1, {change('ExecutedIn')} == amount_in && {PAID} > 0"
        f" && {change('RemainingIn')} + amount_in == 0)")
BOUND = ("implies(result == 1, forall(AccountId who, AssetDefinitionId coin: "
         + pool.bounded(pool.DELTA, "amount_in", PAID) + "))")


def growth(field: str) -> str:
    total = f"sum(TwammOrder{field})"
    return f"({total} - old({total}))"


IN = growth("ExecutedIn")
OUT = growth("ExecutedOut")
REMAINING = growth("RemainingIn")
TOTALS = f"{IN} >= 0 && {OUT} >= 0 && {IN} + {REMAINING} == 0"
TRADING = f"forall(AccountId who, AssetDefinitionId coin: {pool.bounded(pool.DELTA, IN, OUT)})"
RECORD_TOTALS = f"{IN} == amount_in && {OUT} == amount_out && {REMAINING} + amount_in == 0"
SLICE_TOTALS = (f"{IN} == (result == 1 ? amount_in : 0)"
                f" && {OUT} == (result == 1 ? {PAID} : 0) && {REMAINING} + {IN} == 0")


def counter(field: str) -> str:
    return f"TwammOrder{field}.get(key).unwrap_or(0)"


def increment(field: str) -> str:
    return f"({counter(field)} - old({counter(field)}))"


def frame(amount: str, paid: str) -> str:
    return (f"forall(Name key: {increment('ExecutedIn')} == (key == order_id ? {amount} : 0)"
            f" && {increment('ExecutedOut')} == (key == order_id ? {paid} : 0)"
            f" && {increment('RemainingIn')} + {increment('ExecutedIn')} == 0)")


MINIMUM = ("implies(result == 1 && TwammOrderRemainingIn.get(order_id).unwrap_or(0) == 0,"
           " TwammOrderExecutedOut.get(order_id).unwrap_or(0) >= old(TwammOrderMinTotalOut.get(order_id).unwrap_or(0)))")
EACH = (f"forall(Name key: {increment('ExecutedIn')} >= 0 && {increment('ExecutedOut')} >= 0"
        f" && {increment('ExecutedIn')} <= {IN} && {increment('ExecutedOut')} <= {OUT}"
        f" && {increment('ExecutedIn')} + {increment('RemainingIn')} == 0"
        f" && ({increment('ExecutedIn')} == 0) == ({increment('ExecutedOut')} == 0))")
FILLED = (f"forall(Name key: implies({increment('ExecutedIn')} > 0 && {counter('RemainingIn')} == 0,"
          f" {counter('ExecutedOut')} >= {counter('MinTotalOut')}))")
QUIET_TOTALS = (f"(({QUIET} || TwammLastTickProcessed == 0) == ({IN} == 0))"
                f" && (({IN} == 0) == ({OUT} == 0))")
PROGRESS = (f"((executed == 0) == ({IN} == 0)) && (({IN} == 0) == ({OUT} == 0))")


OWNER = "TwammOrderOwner.get(key).unwrap_or(context::authority())"
PRESENT = "TwammOrderOwner.contains(key)"
TERMS = (f"forall(Name key: {increment('MinTotalOut')} == 0 && {increment('TotalIn')} == 0"
         f" && {increment('ClaimedOut')} == 0 && {increment('InputIsBase')} == 0"
         f" && {PRESENT} == old({PRESENT}) && {OWNER} == old({OWNER}))")
POSITIVE = "implies(result == 1, amount_in > 0)"


def policy(snapshot: Snapshot) -> dict:
    expected = tomllib.loads(snapshot.policy.decode())[CONTRACT]
    expected["units"][RECORD] += 3
    expected["units"][SLICE] += 66
    expected["units"][TICK] += 287
    expected["specification_sha256"] = TICK_SPEC
    expected["source_obligations_sha256"] = "de2cad81b9f960c9e2e36c2b749be04b7f8ddbbb9b117a7dc8dc39a69a451d4c"
    return expected


def annotated(source: str, *, unguarded: bool = False) -> str:
    """Keep all existing clauses and executable statements, including the loop bound."""
    tick = [
        SUPPLY,
        BALANCES if unguarded else f"implies({QUIET} || TwammLastTickProcessed == 0, {BALANCES})",
        f"implies({RETURN}, TwammLastTickSlot == old(TwammLastTickSlot)"
        " && TwammLastTickProcessed == old(TwammLastTickProcessed))",
        f"implies(!({RETURN}) && ({HEIGHT} > {DUE} || {EMPTY}),"
        f" TwammLastTickSlot == {HEIGHT} && TwammLastTickProcessed == 0)",
        TOTALS, TRADING, EACH, FILLED, QUIET_TOTALS, TERMS,
    ]
    record = [RECORD_TOTALS, frame("amount_in", "amount_out"), TERMS]
    helper = [SUPPLY, f"implies(result == 0, {BALANCES})", FILL, BOUND,
              SLICE_TOTALS, frame(IN, OUT), POSITIVE, MINIMUM, TERMS, EACH, FILLED]
    for name, claims in ((RECORD, record), (SLICE, helper), (TICK, tick)):
        at = source.index("\n    {", source.index(f"fn {name}("))
        extra = "".join(f"\n        ensures({claim})" for claim in claims)
        source = source[:at] + extra + source[at:]
    invariants = [TOTALS, TRADING, EACH, FILLED, PROGRESS, TERMS,
                  "implies(marking, executed == 0)", SUPPLY, f"implies(executed == 0, {BALANCES})"]
    bound = "handled <= 64)"
    opening = "                        if venue == 0 {"
    if source.count(bound) != 1 or source.count(opening) != 1:
        raise ValueError("review TWAMM scan and venue branch")
    source = source.replace(bound, bound + "".join(f" invariant({i})" for i in invariants))
    return source.replace(opening, f"                        {GUARD}\n{opening}")


def check_exclusion(source: str, writers: dict[str, list[str]]) -> dict[str, list[str]]:
    """Every reachable write or import must pass through the proved branch."""
    body = declarations(tokens(source))[TICK][2]
    branch = tokens("""
        } else {
            ASSERTION
            if venue == 0 { venue = twamm_venue_open() ? 1 : 2; }
            if venue == 2 { break; }
            executed = executed + settle_twamm_slice(order_id: order_id, amount_in: amount_in,
                input_is_base: input_is_base, current_slot: current_slot,);
        }
    """.replace("ASSERTION", GUARD))
    if sum(body[i:i+len(branch)] == branch for i in range(len(body))) != 1:
        raise ValueError("tick assertion must precede both nested calls in the same branch")
    # Only executable calls can move principal. In particular, sum in a
    # quantified invariant is a specification operator, never a dispatch.
    program, _ = separate(tokens(source), {RECORD, SLICE, TICK})
    executable = " ".join(program)
    if tokens(executable) != program:
        raise ValueError("ambiguous tick executable token stream")
    nodes = extract(CONTRACT, executable, writers)
    prefix = CONTRACT + "."
    root = prefix + TICK
    protected = [prefix + "twamm_venue_open", prefix + SLICE]
    if [c for c in nodes[root].calls if c in protected] != protected:
        raise ValueError("a nested call bypasses the tick assertion")
    # Exclude only those two occurrences at the root. A different path
    # through any other helper must remain free of writes and imports.
    pending, seen = [root], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if name not in nodes or nodes[name].direct:
            raise ValueError(f"unguarded tick write or dispatch through {name}")
        pending.extend(c for c in nodes[name].calls if name != root or c not in protected)
    return {name.removeprefix(prefix): [c.removeprefix(prefix) for c in node.calls if c in nodes]
            for name, node in nodes.items()}


def check_program(original: str, extended: str) -> None:
    before, _ = separate(tokens(original), {RECORD, TICK, SLICE})
    after, _ = separate(tokens(extended), {RECORD, TICK, SLICE})
    if before != after or extended != annotated(original):
        raise ValueError("tick verification changed the program or expected annotations")


def check_control(report: dict, *, unguarded: bool, linked: pool.Inputs | None = None) -> None:
    """Check all units. The tick can still use an unproved helper summary."""
    pool.check_queued(report)
    if specification_hash(report["units"]) != (CONTROL_HASH if unguarded else TICK_SPEC):
        raise ValueError("negative trial used different tick obligations")
    lost = [(unit["name"], c["id"], c["title"], c["status"])
            for unit in report["units"] for c in unit["obligations"] if c["status"] != "proved"]
    expected = []
    if linked is None:
        if any(s.startswith("calls enter ") for s in report["assumptions"]):
            raise ValueError("opaque tick trial unexpectedly imported a callee proof")
        # Without a router proof, all three routing paths lose supply
        # and balance bounds, input positivity and the per-order exchange
        # guarantee. Two paths also lose the explicit output positivity check.
        missing = [(37, SUPPLY), (39, FILL), (40, BOUND), (43, POSITIVE), (46, EACH),
                   (49, SUPPLY), (52, BOUND), (55, POSITIVE), (58, EACH),
                   (61, SUPPLY), (63, FILL), (64, BOUND), (67, POSITIVE), (70, EACH)]
        expected = [(SLICE, f"DlmmHookManager::{SLICE}/ensures/{i}", title, "unknown")
                    for i, title in missing]
    else:
        linked.check_bindings(report, pool.POOL, pool.ROUTER)
    if unguarded:
        # The three pre-loop returns still preserve every balance. The
        # unconditional balance claim remains unknown on all 19 loop exits.
        expected += [(TICK, f"DlmmHookManager::{TICK}/ensures/{77 + 12 * path}", BALANCES, "unknown")
                     for path in range(3, 22)]
    if not expected or lost != expected:
        raise ValueError(f"unexpected obligations lost in the tick control: {lost}")


def verify(koto: Path, checker: Path, linked: pool.Inputs) -> None:
    snapshot = linked.snapshot
    expected = policy(snapshot)
    profile = tomllib.loads(snapshot.manifest.decode())["profiles"]["local"]
    original = snapshot.sources[ROOT / HOOK].decode()
    extended = annotated(original)
    check_program(original, extended)
    calls = check_exclusion(extended, expected["effects"])
    version = (checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    with tempfile.TemporaryDirectory(prefix="tick-proof-", dir=ROOT / "tmp") as directory:
        root = Path(directory)
        for name, data in linked.files().items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        (root / HOOK).parent.mkdir(parents=True, exist_ok=True)
        command = [koto.resolve(), "verify", HOOK, "--source-root", root, "--queued-ledger",
                   "--chain-discriminant", str(profile["chain_discriminant"])]
        imports = ["--callee", pool.POOL, "--callee", pool.ROUTER]
        # Vary the imports and the guard independently. Even with both
        # imports proved, a trading tick need not preserve all balances.
        for label, unguarded, imported in (("opaque", False, False), ("opaque-unguarded", True, False),
                                           ("unguarded", True, True)):
            source = annotated(original, unguarded=True) if unguarded else extended
            (root / HOOK).write_bytes(source.encode())
            negative = root / f"{label}.json"
            options = imports if imported else []
            trial = subprocess.run([*command, *options, "--report", negative], cwd=root, capture_output=True)
            if trial.returncode != 8:
                raise ValueError(f"expected unproved tick obligations in the {label} trial")
            report = json.loads(negative.read_bytes())
            check_subject(report, HOOK, expected, source.encode())
            check_control(report, unguarded=unguarded, linked=linked if imported else None)
        (root / HOOK).write_bytes(extended.encode())
        output, exports = root / "tick.json", root / "proofs"
        exports.mkdir()
        subprocess.run([*command, *imports, "--lean", checker.resolve(),
                        "--report", output, "--emit-lean", exports],
                       cwd=root, check=True)
        report = json.loads(output.read_bytes())
        linked.check_bindings(report, pool.POOL, pool.ROUTER)
        check_report(report, HOOK, expected, version, source=extended.encode())
        check_obligations(HOOK, check_exports(report, exports), expected, bytecode=False)
        proof_clauses.check(CONTRACT, HOOK, extended, report["units"], calls, expected["effects"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    linked = pool.Inputs.read()
    verify(args.koto, args.checker, linked)
    linked.verify_current()
    print("Checked TWAMM supply, per-order changes, trading bounds, unchanged balances for "
          "zero fills and no transfers on quiet paths.")
