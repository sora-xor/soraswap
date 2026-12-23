# SPDX-License-Identifier: Apache-2.0
"""Enumerate successful site words grouped by operation kinds.

The stack starts at the nearest callee, with zero-based call ordinals
separate from direct write ordinals. An iteration repeats the same sites.
Only projected control flow is considered, independently of guard values.
For the TWAMM tick, compare exact widths only. Its full site language
grows exponentially with the number of slices.
"""
from __future__ import annotations

from collections import defaultdict
from itertools import count
from typing import NamedTuple

from asset_paths import Path, SKIP, paths
from check_asset_access import graph
from check_path_counts import counts
from verify_contract_proofs import ROOT, WRITES, Snapshot

INVENTORY = ROOT / "formal/SoraSwap/SiteInventory.lean"
TICK = "dlmm_hooks.hook_manager.native_twamm_tick"


class Site(NamedTuple):
    stack: tuple[str, ...]
    ordinal: int
    kind: str


Word = tuple[Site, ...]
Exits = set[tuple[Word, str]]
Groups = dict[tuple[str, ...], set[Word]]


def _then(left: Exits, right: Exits) -> Exits:
    stopped = {(xs, flow) for xs, flow in left if flow != "next"}
    return stopped | {(xs + ys, end) for xs, flow in left if flow == "next" for ys, end in right}


def words(table: dict[str, Path], root: str) -> Groups:
    """Assign static ordinals even in skipped branches, then compose exits."""
    active = set()

    def invoke(name: str, stack: tuple[str, ...]) -> Exits:
        if name not in table or name in active or name == TICK:
            raise ValueError(f"unknown, recursive or excluded call {name}")
        active.add(name)
        ordinal, calls = count(), count()

        def run(p: Path) -> Exits:
            match p:
                case Path("skip", None, ()):
                    return {((), "next")}
                case Path("reject", None, ()):
                    return set()
                case Path("return" | "break", None, ()):
                    return {((), p.kind)}
                case Path("write", str(op), ()) if op in WRITES:
                    return {((Site(stack, next(ordinal), op),), "next")}
                case Path("call", str(target), ()):
                    if table.get(target) == SKIP:
                        raise ValueError(f"{name}: missing route for {target}")
                    return invoke(target, (f"{target}#{next(calls)}", *stack))
                case Path("choice", None, (yes, no)):
                    return run(yes) | run(no)
                case Path("seq", None, parts) if len(parts) >= 2:
                    out = {((), "next")}
                    for part in parts:
                        out = _then(out, run(part))
                    return out
                case Path("loop" | "upto", int(limit), (body,)) if limit >= 0:
                    # Label the body once, even for a zero-iteration loop.
                    step = run(body)
                    if p.kind == "upto":
                        step = step | {((), "break")}
                    out = {((), "next")}
                    for _ in range(limit):
                        out = _then(out, step)
                    return {(xs, "next" if flow == "break" else flow) for xs, flow in out}
                case _:
                    raise ValueError(f"{name}: unsupported route node {p!r}")

        out = run(table[name])
        active.remove(name)
        if any(flow == "break" for _, flow in out):
            raise ValueError(f"{name}: break outside loop")
        return {(xs, "next") for xs, _ in out}

    groups = defaultdict(set)
    for xs, _ in invoke(root, (root,)):
        groups[tuple(site.kind for site in xs)].add(xs)
    return dict(groups)


def render(snapshot: Snapshot) -> str:
    nodes = graph(snapshot)
    table = paths(snapshot, nodes)
    public = {name for name, node in nodes.items() if node.kind != "private"}
    widths = counts(table, public)
    if widths.pop(TICK, None) != {0, *range(2, 257)}:
        raise ValueError("TWAMM tick principal instruction counts changed")

    groups = {name: words(table, name) for name in sorted(public - {TICK})}
    for name, choices in groups.items():
        if not choices or set(map(len, choices)) != widths[name]:
            raise ValueError(f"{name}: inconsistent successful instruction counts")
    writers = {name for name, choices in groups.items() if choices.keys() != {()}}
    origins = set().union(*snapshot.origins().values())
    if writers | {TICK} != origins:
        raise ValueError("site words differ from public asset roots")

    rows = []
    ambiguous = set()
    unique = total = 0
    for name, choices in groups.items():
        for kinds in sorted(choices, key=lambda ops: (len(ops), ops)):
            size = len(choices[kinds])
            total += size
            if size == 1:
                unique += 1
                continue
            ambiguous.add(name)
            labels = ",".join(f".{kind}" for kind in kinds)
            rows.append(f'  ("{name}",[{labels}],{size})')

    census = (len(groups), len(writers), len(groups.keys() - ambiguous), len(writers - ambiguous),
              len(ambiguous), unique, len(rows), total)
    if census != (369, 86, 345, 62, 24, 433, 51, 707):
        raise ValueError(f"changed successful site word census: {census}")

    return """/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAccess

/-!
Every ambiguous pair of public method and operation kinds, excluding
the TWAMM tick. The count is the number of distinct ordered site words.
Review changes against python3 scripts/check_path_sites.py.
-/
namespace SoraSwap.SiteInventory

def ambiguous : List (String × List AssetAccess.Op × Nat) := [
""" + ",\n".join(rows) + """
]

end SoraSwap.SiteInventory
"""


def check(snapshot: Snapshot) -> None:
    if INVENTORY.read_bytes() != render(snapshot).encode("utf-8"):
        raise ValueError("SiteInventory.lean differs from successful site word multiplicities")


if __name__ == "__main__":
    source = Snapshot.read(ROOT)
    check(source)
    source.verify_current(ROOT)
    print("Checked 707 distinct site words across 369 public methods and TWAMM tick counts")
