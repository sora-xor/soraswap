#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare Lean rejection budgets with integer boundaries and optional native rows.

The trusted local rlibs supply the actual output owner, Norito lengths and
finish_network_rejection decision. Synthetic rows exercise this API after
reservation, without signing, network execution or receipt authentication.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import tempfile
from typing import NamedTuple

import check_rejection_fees as guard

ROOT = Path(__file__).resolve().parents[1]
U64 = 2**64 - 1
PORTABLE = 16 * 1024


class Row(NamedTuple):
    network: int
    rejected: int
    same: int
    clean: int
    actual: int
    fallback: int
    receipt: int
    max_row: int
    max_total: int
    prior: int
    later: int
    lifecycle: int
    ceiling: int


def decide(row: Row) -> int:
    """Use unbounded sums and the remaining capacity to check both sizes."""
    if not all(row[:4]):
        return 0
    room = min(row.max_row, row.max_total - row.prior - row.later)
    if row.actual <= room:
        return 1
    if row.receipt > PORTABLE or row.lifecycle and row.fallback > row.ceiling:
        return 0
    return 2 if row.fallback <= room else 0


def fixtures():
    # All structural gates, both under generous limits and when omitting detail.
    for flags in product((0, 1), repeat=4):
        for life, maximum in product((0, 1), (600, 4096)):
            yield Row(*flags, 4096, 500, 300, maximum, 8192, 100, 500, life, 500)
    # Widths here are synthetic. Extreme receipt lengths test the portable
    # branch independently of any stricter authentication before this API.
    full, short, prior, later = 33000, 17000, 137, 17000
    for life, fee, ceiling in product((0, 1), (0, PORTABLE, PORTABLE + 1), (short - 1, short)):
        for width, total in [
            (full, prior + full + later), (full, prior + full + later - 1),
            (full - 1, 100000), (short, 100000), (short - 1, 100000),
            (full, prior + short + later), (full, prior + short + later - 1),
        ]:
            yield Row(1, 1, 1, 1, full, short, fee, width, total, prior, later, life, ceiling)
    # Approach the checked u64 sums from each side, with and without a later slot.
    for life, reserved, room in product((0, 1), (0, 500), (499, 500, 4095, 4096)):
        yield Row(1, 1, 1, 1, 4096, 500, 300, 4096, U64, U64 - reserved - room,
                  reserved, life, 500)


VECTORS = tuple(fixtures())


def native_tags():
    for family, life, kind in product(("regular", "c10"), (0, 1), ("none", "pin", "call")):
        prefix = f"{family}-{life}-{kind}-"
        for case in ("exact", "row", "total", "short", "unfunded", "ceiling", "success", "pipeline"):
            yield prefix + case
        for case in ("foreign", "trace", "profile", "applied", "rejected", "callback", "failed", "effect"):
            if case != "effect" or life:
                yield prefix + case
                yield prefix + "tight_" + case


def parse_native(output: bytes) -> tuple[Row, ...]:
    rows = []
    lines = output.decode("ascii").splitlines()
    for tag, line in zip(native_tags(), lines, strict=True):
        label, *fields = line.split(" ")
        if label != tag or len(fields) != 14 or not all(x.isdecimal() for x in fields):
            raise ValueError(f"malformed native rejection case {tag}")
        row = Row(*map(int, fields[:-1]))
        _, life, kind, case = tag.split("-")
        case = case.removeprefix("tight_")
        expected_flags = (
            case != "pipeline", case != "success",
            case not in ("foreign", "trace", "profile", "pipeline"),
            case not in ("applied", "rejected", "callback", "failed", "effect", "pipeline"),
        )
        paid = kind != "none" and case != "pipeline"
        if (row[:4] != expected_flags or row.lifecycle != int(life)
                or bool(row.receipt) != paid or max(row) > U64
                or min(row.actual, row.fallback, row.prior, row.later) == 0
                or row.later != row.ceiling or row.max_row > row.max_total
                or row.ceiling > row.max_row or row.max_total < 3 * row.ceiling):
            raise ValueError(f"wrong native rejection inputs for {tag}")
        # A changed fixture must still hit the intended branch. A shorter
        # frame can turn an intended overflow into an uninformative full fit.
        status = 0
        if case == "exact":
            status = 1
        elif (case in ("row", "total", "short")
              or case == "unfunded" and not paid
              or case == "ceiling" and not (paid and row.lifecycle)):
            status = 2
        if fields[-1] != str(status) or decide(row) != status:
            raise ValueError(f"native rejection decision {tag} disagrees on {row}")
        rows.append(row)
    return tuple(rows)


def inputs(rows: tuple[Row, ...]) -> bytes:
    return "".join("row " + " ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def lean(rows: tuple[Row, ...]) -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", "RejectionVectors.lean"],
        input=inputs(rows), cwd=ROOT / "formal", stdout=subprocess.PIPE, timeout=180, check=True,
    ).stdout


def compare(rows: tuple[Row, ...], output: bytes) -> None:
    answers = output.splitlines(keepends=True)
    if len(answers) != len(rows):
        raise ValueError("wrong Lean rejection vector count")
    for i, (row, answer) in enumerate(zip(rows, answers, strict=True)):
        expected = decide(row)
        if answer != f"{expected}\n".encode("ascii"):
            raise ValueError(f"Lean rejection vector {i} expected {expected}, got {answer!r} for {row}")


def probe(primitives: Path, model: Path, norito: Path, rustc: str) -> bytes:
    libs = {name: path.resolve(strict=True) for name, path in
            [("iroha_primitives", primitives), ("iroha_data_model", model), ("norito", norito)]}
    if len({path.parent for path in libs.values()}) != 1:
        raise ValueError("use matching Iroha and Norito libraries from one deps directory")
    deps = libs["iroha_data_model"].parent
    externs = [arg for name, path in libs.items() for arg in ("--extern", f"{name}={path}")]
    with tempfile.TemporaryDirectory(prefix="rejection-vectors-") as directory:
        exe = Path(directory) / "probe"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=rejection_vectors", *externs,
             "-L", f"dependency={deps}", ROOT / "scripts/rejection_vectors.rs", "-o", exe],
            cwd=directory, check=True, timeout=180,
        )
        return subprocess.run([exe], cwd=directory, check=True, timeout=120, stdout=subprocess.PIPE).stdout


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--iroha-primitives-rlib", type=Path)
    parser.add_argument("--iroha-data-model-rlib", type=Path)
    parser.add_argument("--norito-rlib", type=Path)
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    libs = (args.iroha_primitives_rlib, args.iroha_data_model_rlib, args.norito_rlib)
    if any(libs) and not all(libs):
        parser.error("supply all three trusted rlibs or none")
    guard.check(guard.sources(args.iroha))
    native = parse_native(probe(*libs, args.rustc)) if all(libs) else ()
    rows = VECTORS + native
    compare(rows, lean(rows))
    print(f"Python and Lean agree on {len(VECTORS)} synthetic rejection budget vectors")
    if native:
        counts = Counter(map(decide, native))
        print(f"Rust, Python and Lean agree on {len(native)} Network rows "
              f"({counts[1]} full, {counts[2]} shortened, {counts[0]} refused)")


if __name__ == "__main__":
    main()
