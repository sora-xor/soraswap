#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check Lean vault locks against integer arithmetic and optional local Rust.

The guarded Rust calculation runs over synthetic rows in storage order.
Allocation decoding and usage reads are fixtures. No ledger access is needed.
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
from check_fee_vectors import MAX, U64, UNIT, fits


ROOT = Path(__file__).resolve().parents[1]


class Row(NamedTuple):
    decoded: int = 1
    program: int = 2
    asset: int = 1
    expiry: int = 10
    allocation: int = 10
    executed: int = 1
    settled: int = 1


def locked(height: int, rows: tuple[Row, ...]) -> str:
    total = 0
    for row in rows:
        if not row.decoded:
            return "error"
        if row.program != 2 or row.asset != 1 or row.expiry < height:
            continue
        if not row.executed or not row.settled:
            return "error"
        # 1 encodes missing usage. A present quantity n is encoded as n + 2.
        remaining = row.allocation - max(0, row.executed - 2, row.settled - 2)
        total += remaining
        if not fits(remaining) or not fits(total):
            return "error"
    return str(total)


def fixtures():
    yield 10, ()
    for executed, settled in product((0, 1, 2, 5, 12, 13), repeat=2):
        yield 10, (Row(executed=executed, settled=settled),)
    for decoded, program, asset, expiry in product((0, 1), (2, 255), (0, 1), (9, 10, 11)):
        middle = Row(decoded, program, asset, expiry, 10, 0, 0)
        yield 10, (Row(), middle, Row(allocation=20, settled=5))
    for height, expiry in product((0, 1, U64 - 1, U64), repeat=2):
        yield height, (Row(expiry=expiry),)
    # Independently keyed rows with the same program, asset and expiry.
    yield 10, (Row(executed=5, settled=4), Row(executed=3, settled=9), Row(allocation=0))
    yield 10, (Row(), Row(), Row())
    yield 10, (Row(expiry=9, executed=0), Row(asset=2, settled=0), Row(program=0, executed=0))
    yield 10, (Row(allocation=U64, executed=U64),)
    for scale in range(29):
        wide = Row(allocation=MAX * 10**scale)
        yield 10, (wide,)
        yield 10, (wide._replace(settled=3),)
        yield 10, (wide, Row(allocation=1))
    # MAX + 1 overflows. MAX + 3 normalizes to a multiple of ten.
    # One ordering fails before reaching that representable final sum.
    yield 10, (Row(allocation=MAX), Row(allocation=1), Row(allocation=2))
    yield 10, (Row(allocation=1), Row(allocation=2), Row(allocation=MAX))
    yield 10, (Row(allocation=MAX * UNIT), Row(allocation=UNIT))
    yield 10, (Row(allocation=MAX * UNIT, program=0, executed=0), Row(allocation=UNIT))


VECTORS = tuple(fixtures())


def inputs() -> bytes:
    lines = []
    for height, rows in VECTORS:
        fields = [height, len(rows), *(field for row in rows for field in row)]
        lines.append("row " + " ".join(map(str, fields)) + "\n")
    return "".join(lines).encode("ascii")


def compare(output: bytes, name: str) -> None:
    lines = output.splitlines(keepends=True)
    if len(lines) != len(VECTORS):
        raise ValueError(f"wrong {name} lock count")
    for i, (line, case) in enumerate(zip(lines, VECTORS, strict=True)):
        expected = (locked(*case) + "\n").encode("ascii")
        if line != expected:
            raise ValueError(f"{name} lock vector {i} {case} expected {expected!r}, got {line!r}")


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", "SponsorLocks.lean"],
        input=inputs(), cwd=ROOT / "formal", stdout=subprocess.PIPE, timeout=180, check=True,
    ).stdout


def probe_source(src: dict[str, str]) -> str:
    guard.check(src)
    method = guard.item(src["world"], "    fn locked_fee_sponsor_vault_capacity(")
    template = Path(__file__).with_name("sponsor_locks.rs").read_text()
    marker = "// __LOCKED__"
    if template.count(marker) != 1:
        raise ValueError("expected one lock insertion point")
    return template.replace(marker, method)


def probe(src: dict[str, str], primitives: Path, model: Path, rustc: str) -> bytes:
    primitives, model = primitives.resolve(strict=True), model.resolve(strict=True)
    if model.parent != primitives.parent:
        raise ValueError("use matching Iroha libraries from one deps directory")
    with tempfile.TemporaryDirectory(prefix="sponsor-locks-") as directory:
        exe = Path(directory) / "probe"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=sponsor_locks",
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
    counts = Counter(locked(*case) for case in VECTORS)
    print(f"{checked} agree on {len(VECTORS)} sponsor lock vectors "
          f"({counts['error']} refused, {counts['0']} zero)")


if __name__ == "__main__":
    main()
