#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare Lean sponsor budgets with integer arithmetic and optional local Iroha.

Rows fix a resolved program, global asset, valid intent and eligible beneficiary.
The optional probe links trusted Iroha rlibs. It runs guarded executor excerpts
against synthetic maps, bypassing policy staging and physical settlement.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import tempfile
from typing import NamedTuple

import check_sponsor_fees as guard
from check_manifest_signing import start


ROOT = Path(__file__).resolve().parents[1]
U64 = 2**64 - 1


class Row(NamedTuple):
    height: int
    period: int
    tx: int
    block: int
    program: int
    user: int
    floor: int
    vault: int
    block_spent: int
    program_spent: int
    user_spent: int
    gas: int
    nexus: int


def decide(row: Row) -> tuple[int, int, int]:
    if not row.period or any(not 0 <= n <= U64 for n in row):
        raise ValueError("expected unsigned 64-bit fields and positive period")
    # Inputs are in 10^-28 units. All intermediate quantities of two such
    # components plus a window counter fit the wider decimal domain.
    epoch = max(0, row.height - 1) // row.period
    total = row.gas + row.nexus
    if not total:
        return epoch, 1, 1
    available = min(row.vault - row.floor, row.block - row.block_spent,
                    row.program - row.program_spent, row.user - row.user_spent)
    # The three windows and the vault are shared. The transaction bound
    # applies to a single component when called from raw settlement.
    return (epoch, int(total <= min(available, row.tx)),
            int(total <= available and max(row.gas, row.nexus) <= row.tx))


def fixtures():
    # Spend the last unit in every window. Keep each boundary independently
    # observable by holding the other windows fixed.
    base = Row(11, 10, 9, 10, 12, 11, 5, 14, 1, 3, 2, 6, 3)
    for gas, nexus, cap in product((0, 1, 3, 6, 9, 10), (0, 1, 3, 6, 9, 10), (1, 5, 6, 8, 9, 10)):
        yield base._replace(gas=gas, nexus=nexus, tx=cap)
    for field in ("vault", "floor", "block_spent", "program_spent", "user_spent"):
        for delta in (-1, 1):
            for gas, nexus in ((0, 0), (9, 0), (0, 9), (6, 3)):
                yield base._replace(**{field: getattr(base, field) + delta}, gas=gas, nexus=nexus)
    for period in (1, 2, 10, 100, U64):
        for height in sorted({0, 1, period - 1, period, min(period + 1, U64), U64 - 1, U64}):
            yield base._replace(height=height, period=period, gas=2, nexus=7)
    # Checked Quantity sums can exceed u64. An empty charge list visits no
    # vault or window even with zero funds or exhausted counters.
    for gas, nexus in ((0, 0), (U64, 0), (0, U64), (U64 - 1, 1), (U64, 1), (U64, U64)):
        full = Row(U64, U64, U64, U64, U64, U64, 0, U64, 0, 0, 0, gas, nexus)
        yield full
        yield full._replace(floor=1)
        yield full._replace(vault=0)
        yield full._replace(block_spent=U64)
        yield full._replace(program_spent=1)
        yield full._replace(user_spent=1)
    # Normalization at each possible number of trailing zeroes for u64.
    for k in range(20):
        n = 10**k
        yield Row(k, 2, n, n, n, n, 0, n, 0, 0, 0, n - 1, 1)
        yield Row(k, 2, n, n, n, n, 1, n, 0, 0, 0, 1, n - 1)


VECTORS = tuple(fixtures())


def inputs() -> bytes:
    return "".join("row " + " ".join(map(str, row)) + "\n" for row in VECTORS).encode("ascii")


def compare(output: bytes, name: str) -> None:
    lines = output.splitlines(keepends=True)
    if len(lines) != len(VECTORS):
        raise ValueError(f"wrong {name} sponsor vector count")
    for i, (line, row) in enumerate(zip(lines, VECTORS, strict=True)):
        expected = (" ".join(map(str, decide(row))) + "\n").encode("ascii")
        if line != expected:
            raise ValueError(f"{name} sponsor vector {i} {row} expected {expected!r}, got {line!r}")


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", "SponsorVectors.lean"],
        input=inputs(), cwd=ROOT / "formal", stdout=subprocess.PIPE, timeout=180, check=True,
    ).stdout


def probe_source(src: dict[str, str]) -> str:
    guard.check(src)
    ex = src["executor"]
    capacity = guard.sections(src)["capacity"]
    debit = guard.item(ex, "    fn debit_fee_sponsor_program(")
    suffix = debit[start(debit, "        let charge = FeeChargeBound {"):]
    # Keep the original signed-limit check, singleton capacity recheck,
    # checked subtraction, vault assignment and window increment loop.
    fragments = {
        "CAPACITY": guard.items(ex, "pub struct FeeChargeBound {", "struct ResolvedSponsorProgram {",
                                "fn checked_quantity_add(", "fn compact_fee_units(",
                                "fn fee_exceeds_signed_limit(", "fn validate_signed_charge_limits(") + capacity,
        "EPOCH": guard.declaration(capacity, "        let epoch = block_height.saturating_sub(1)"),
        "INCREMENT": guard.item(ex, "    fn increment_fee_sponsor_counter("),
        "DEBIT": suffix.removesuffix("    }\n"),
    }
    source = Path(__file__).with_name("sponsor_vectors.rs").read_text()
    for name, fragment in fragments.items():
        marker = f"// __{name}__"
        if source.count(marker) != 1:
            raise ValueError(f"expected one Rust sponsor insertion point for {name}")
        source = source.replace(marker, fragment)
    return source


def probe(src: dict[str, str], primitives: Path, model: Path, rustc: str) -> bytes:
    primitives, model = primitives.resolve(strict=True), model.resolve(strict=True)
    if model.parent != primitives.parent:
        raise ValueError("use matching Iroha libraries from one deps directory")
    with tempfile.TemporaryDirectory(prefix="sponsor-vectors-") as directory:
        exe = Path(directory) / "probe"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=sponsor_vectors",
             "--extern", f"iroha_data_model={model}", "--extern", f"iroha_primitives={primitives}",
             "-L", f"dependency={model.parent}", "-", "-o", exe],
            input=probe_source(src), text=True, cwd=directory, check=True, timeout=180,
        )
        return subprocess.run([exe], input=inputs(), stdout=subprocess.PIPE,
                              cwd=directory, check=True, timeout=120).stdout


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--iroha-primitives-rlib", type=Path)
    parser.add_argument("--iroha-data-model-rlib", type=Path)
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if bool(args.iroha_primitives_rlib) != bool(args.iroha_data_model_rlib):
        parser.error("supply both trusted Iroha rlibs or neither")
    src = guard.sources(args.iroha)
    guard.check(src)
    compare(lean(), "Lean")
    checked = "Python and Lean"
    if args.iroha_primitives_rlib:
        compare(probe(src, args.iroha_primitives_rlib, args.iroha_data_model_rlib, args.rustc), "Rust")
        checked = "Python, Lean and Rust"
    counts = Counter(decide(row)[1:] for row in VECTORS)
    print(f"{checked} agree on {len(VECTORS)} sponsor vectors "
          f"({counts[1, 1]} both accepted, {counts[0, 1]} settlement only, {counts[0, 0]} both refused)")


if __name__ == "__main__":
    main()
