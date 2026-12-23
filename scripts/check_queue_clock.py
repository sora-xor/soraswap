#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare Lean State generation decisions with Python and optional local Rust.

The probe uses reviewed writer and reader source, standard atomics, and a
counter in place of the Tokio notifier. The single-threaded fixtures exercise
guard lifetime and checked arithmetic without modeling a runtime scheduler.
"""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import tempfile

import check_queue_publication as guard


ROOT = Path(__file__).resolve().parents[1]
MAX = 2**64 - 1


def fixtures():
    edges = sorted(set(range(8)) | set(range(MAX - 7, MAX + 1)) |
                   {2**width + d for width in (8, 16, 31, 32, 53, 63) for d in range(-2, 3)})
    rng = Random(0xC10)
    samples = [rng.getrandbits(64) for _ in range(128)]
    for g in edges + samples:
        yield ("write", g)
    for a, b in product(edges, repeat=2):
        yield ("pair", a, b)
    for a in samples:
        for b in (a, a ^ 1, a ^ 2, rng.getrandbits(64)):
            yield ("pair", a, b)


VECTORS = tuple(fixtures())


def expected(kind: str, *values: int) -> str:
    if any(x < 0 or x > MAX for x in values):
        raise ValueError("generation outside u64")
    if kind == "pair":
        a, b = values
        return "1" if a == b and (a & 1) == 0 else "0"
    if kind == "write":
        g, = values
        return f"none {g}" if g & 1 or g > MAX - 2 else f"{g + 1} {g + 2}"
    raise ValueError("unknown clock command")


def inputs() -> bytes:
    return "".join(" ".join(map(str, case)) + "\n" for case in VECTORS).encode("ascii")


def compare(output: bytes, name: str) -> None:
    lines = output.splitlines(keepends=True)
    if len(lines) != len(VECTORS):
        raise ValueError(f"wrong {name} clock result count")
    for i, (case, line) in enumerate(zip(VECTORS, lines, strict=True)):
        answer = (expected(*case) + "\n").encode("ascii")
        if line != answer:
            raise ValueError(f"{name} clock vector {i} {case} expected {answer!r}, got {line!r}")


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "QueueClockVectors.lean"],
        input=inputs(), cwd=ROOT / "formal", stdout=subprocess.PIPE, timeout=120, check=True,
    ).stdout


def probe_source(src: dict[str, str]) -> str:
    guard.check(src)
    writer = guard.items(
        src["generation"], "pub(super) struct StateViewPublication<",
        "pub(super) struct StateViewGenerationWriteGuard<", "impl<'state> StateViewPublication<'state> {",
        "impl Drop for StateViewGenerationWriteGuard<", "impl Drop for StateViewPublication<",
    )
    reader = guard.item(src["state"], "pub(crate) fn is_stable_state_view_generation(")
    reviewed = guard.sections(src)["generation"]
    if writer not in reviewed or reader not in reviewed:
        raise ValueError("clock probe exceeds reviewed sources")
    template = Path(__file__).with_name("queue_clock.rs").read_text()
    marker = "// __CLOCK__"
    if template.count(marker) != 1:
        raise ValueError("expected one clock insertion point")
    return template.replace(marker, writer + reader)


def probe(src: dict[str, str], rustc: str) -> bytes:
    with tempfile.TemporaryDirectory(prefix="queue-clock-") as directory:
        exe = Path(directory) / "probe"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=queue_clock", "-Dwarnings", "-Cpanic=unwind",
             "-", "-o", exe],
            input=probe_source(src), text=True, check=True, cwd=directory, timeout=120,
        )
        return subprocess.run([exe], input=inputs(), stdout=subprocess.PIPE,
                              cwd=directory, check=True, timeout=120).stdout


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--rustc", help="also compile and run the reviewed Rust probe with this compiler")
    args = parser.parse_args()
    src = guard.sources(args.iroha)
    guard.check(src)
    compare(lean(), "Lean")
    checked = "Python and Lean"
    if args.rustc:
        compare(probe(src, args.rustc), "Rust")
        checked = "Python, Lean and Rust"
    writes = [expected(*v) for v in VECTORS if v[0] == "write"]
    refused = sum(answer.startswith("none ") for answer in writes)
    pairs = [expected(*v) for v in VECTORS if v[0] == "pair"]
    print(f"{checked} agree on {len(VECTORS)} State clock vectors "
          f"({len(writes)} writer attempts, {refused} refused, {len(pairs)} pairs, {pairs.count('1')} stable)")


if __name__ == "__main__":
    main()
