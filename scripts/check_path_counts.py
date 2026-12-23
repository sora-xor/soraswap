# SPDX-License-Identifier: Apache-2.0
"""Recompute the reviewed count intervals from Kotodama control flow.

Keep every reachable (length, exit) pair until the end of the call.
The lengths count principal instructions, including registration. This
uses the abstract source paths, independently of Lean's path evaluator.
"""
from __future__ import annotations

from functools import cache

from asset_paths import Path, paths
from check_asset_access import graph
from verify_contract_proofs import ROOT, WRITES, Snapshot


INVENTORY = ROOT / "formal/SoraSwap/PathInventory.lean"
Exits = set[tuple[int, str]]


def _then(left: Exits, right: Exits) -> Exits:
    stopped = {(i, flow) for i, flow in left if flow != "next"}
    return stopped | {(i + j, end) for i, flow in left if flow == "next" for j, end in right}


def counts(table: dict[str, Path], public: set[str]) -> dict[str, set[int]]:
    active = set()

    @cache
    def invoke(name: str) -> Exits:
        if name not in table or name in active:
            raise ValueError(f"unknown or recursive call {name}")
        active.add(name)
        outcomes = run(table[name])
        active.remove(name)
        if any(flow == "break" for _, flow in outcomes):
            raise ValueError(f"{name}: break outside loop")
        # A return ends this call. Execution resumes in the caller.
        return {(n, "next") for n, _ in outcomes}

    def run(p: Path) -> Exits:
        match p:
            case Path("skip", None, ()):
                return {(0, "next")}
            case Path("reject", None, ()):
                return set()
            case Path("return" | "break", None, ()):
                return {(0, p.kind)}
            case Path("write", str(op), ()) if op in WRITES:
                return {(1, "next")}
            case Path("call", str(name), ()):
                return invoke(name)
            case Path("choice", None, (yes, no)):
                return run(yes) | run(no)
            case Path("seq", None, parts) if len(parts) >= 2:
                out = {(0, "next")}
                for part in parts:
                    out = _then(out, run(part))
                return out
            case Path("loop" | "upto", int(limit), (body,)) if limit >= 0:
                step = run(body)
                if p.kind == "upto":
                    # A shorter list can stop before the next iteration.
                    step = step | {(0, "break")}
                out = {(0, "next")}
                for _ in range(limit):
                    out = _then(out, step)
                return {(n, "next" if flow == "break" else flow) for n, flow in out}
            case _:
                raise ValueError(f"unsupported path {p!r}")

    return {name: {n for n, _ in invoke(name)} for name in public}


def intervals(values: set[int]) -> list[tuple[int, int]]:
    ranges = []
    for n in sorted(values):
        if ranges and ranges[-1][1] + 1 == n:
            ranges[-1] = (ranges[-1][0], n)
        else:
            ranges.append((n, n))
    return ranges


def render(snapshot: Snapshot) -> str:
    nodes = graph(snapshot)
    results = counts(paths(snapshot, nodes), {k for k, v in nodes.items() if v.kind != "private"})
    roots = set().union(*snapshot.origins().values())
    if any(not values for values in results.values()):
        raise ValueError("public entry has no successful projected path")
    mismatch = roots ^ {name for name, values in results.items() if values != {0}}
    if mismatch:
        raise ValueError(f"public writers differ from asset roots: {sorted(mismatch)}")
    rows = []
    for name in sorted(roots):
        pairs = ",".join(f"({a},{b})" for a, b in intervals(results[name]))
        rows.append(f'  ("{name}",[{pairs}])')
    return """/- SPDX-License-Identifier: Apache-2.0 -/
-- Exact principal instruction counts for successful abstract paths.
-- Inclusive intervals preserve gaps. A public entry omitted here must
-- have only the zero count. Guards and ledger admission remain separate.
-- Review changes against python3 scripts/check_path_counts.py.
namespace SoraSwap.PathInventory

def writers : List (String × List (Nat × Nat)) := [
""" + ",\n".join(rows) + """
]

end SoraSwap.PathInventory
"""


def check(snapshot: Snapshot) -> None:
    if INVENTORY.read_bytes() != render(snapshot).encode("utf-8"):
        raise ValueError("PathInventory.lean differs from successful principal instruction counts")


if __name__ == "__main__":
    snapshot = Snapshot.read(ROOT)
    check(snapshot)
    snapshot.verify_current(ROOT)
    print("Checked exact principal instruction counts on abstract paths for every public entry")
