#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare Lean queue histories to uncached integer replay and optional local Rust.

Only fixed synthetic commands are used. Ordered byte IDs stand for entrypoint
hash ranks. The Rust store is inserted verbatim after the source guard passes.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

import check_fee_queue as guard
from check_fee_vectors import MAX, UNIT, fits


ROOT = Path(__file__).resolve().parents[1]


def hold(tx: int, *rows: tuple[int, int, int, int]) -> str:
    """Encode a well-formed quote. Each resource occurs at most once."""
    if not 0 <= tx < 256 or len({(k, i) for k, i, _, _ in rows}) != len(rows):
        raise ValueError("invalid entrypoint or duplicate resource")
    for k, i, q, c in rows:
        if not (0 <= k < 4 and 0 <= i < 256 and fits(q) and fits(c)):
            raise ValueError("invalid queue row")
    return "hold " + " ".join(map(str, [tx, len(rows), *(x for row in rows for x in row)]))


def ordered(k: int, wide_id: int):
    # Admission adds the candidate last. Later requests first check the old
    # values in entrypoint order. MAX + 1 fails though MAX + 3 normalizes.
    limit = MAX + 3
    yield "reset"
    yield hold(2, (k, 1, 1, limit))
    yield hold(4, (k, 1, 2, limit))
    yield hold(wide_id, (k, 1, MAX, limit))
    yield hold(5, (k, 1, 0, limit))
    yield hold(6, (k, 0, 1, 1))
    yield f"drop {wide_id}"
    yield hold(7, (k, 1, 0, 3))
    yield "drop 2"
    yield "drop 4"
    yield hold(8, (k, 1, limit, limit))


def fixtures():
    yield "reset"
    yield "drop 255"
    yield hold(0)
    yield hold(0, (0, 0, 1, 1))
    yield "drop 0"
    yield hold(0, (0, 0, 0, 0))
    yield hold(0)
    yield "drop 0"
    for k in range(4):
        # Fresh limits may shrink or grow. A zero row checks existing
        # capacity but contributes no positive entry to the cache.
        yield "reset"
        yield hold(9, (k, 255, 6, 6))
        yield hold(1, (k, 255, 0, 5))
        yield hold(1, (k, 255, 0, 6))
        yield hold(3, (k, 255, 4, 10))
        yield hold(4, (k, 255, 1, 10))
        yield "drop 1"
        yield "drop 9"
        yield "drop 9"
        yield hold(4, (k, 255, 7, 10))
        yield hold(4, (k, 255, 6, 10))
        yield hold(4, (k, 0, 9, 9))
        yield "drop 3"
        yield "drop 4"
        yield hold(9, (k, 255, 10, 10))
        # Simultaneous checks. Reuse both the keys and the refused ID.
        full = [(j, 3, 5, 5) for j in reversed(range(4))]
        yield "reset"
        yield hold(1, (k, 3, 1, 1))
        yield hold(2, *full)
        yield "drop 1"
        yield hold(2, *full)
        yield "drop 2"
        for j in range(4):
            yield hold(j, (j, 3, 5, 5))
        yield hold(8, *full)
        for wide_id in (0, 255):
            yield from ordered(k, wide_id)
        for scale in range(29):
            wide = MAX * 10**scale
            yield "reset"
            yield hold(1, (k, 1, wide, wide))
            yield hold(2, (k, 1, 1, MAX * UNIT))
            yield "drop 1"
            yield hold(2, (k, 1, 1, 1))
    # Many unsorted keys exercise binary search in both asset families.
    keys = [(k, i) for i in (255, 0, 127, 1) for k in (1, 0)]
    yield "reset"
    yield hold(1, *((k, i, MAX, MAX) for k, i in keys))
    for tx, (k, i) in enumerate(keys, 2):
        yield hold(tx, (k, i, 1, MAX + 3))
        yield hold(tx, (k, i, 3, MAX + 3))
    yield "drop 1"
    yield hold(255, *((k, i, 1, 4) for k, i in keys))


VECTORS = tuple(fixtures())


def replay(commands):
    """Recompute all touched prefixes from original holds, with no cache."""
    live = {}
    for command in commands:
        op, *fields = command.split()
        if op == "reset":
            live.clear()
        elif op == "drop":
            live.pop(int(fields[0]), None)
        else:
            tx, n, *values = map(int, fields)
            if op != "hold" or len(values) != 4 * n:
                raise ValueError("invalid command")
            charges = {}
            for k, i, amount, limit in zip(*[iter(values)] * 4, strict=True):
                key = k, i
                total = 0
                for other in sorted(live):
                    total += live[other].get(key, 0)
                    if not fits(total):
                        break
                else:
                    if fits(total + amount) and total + amount <= limit:
                        charges[key] = amount
            if tx in live or len(charges) != n:
                yield "no"
                continue
            live[tx] = charges
        yield "ok"


def inputs() -> bytes:
    return ("\n".join(VECTORS) + "\n").encode("ascii")


def compare(output: bytes, name: str) -> None:
    lines = output.splitlines(keepends=True)
    if len(lines) != len(VECTORS):
        raise ValueError(f"wrong {name} queue command count")
    for i, (line, command, answer) in enumerate(zip(lines, VECTORS, replay(VECTORS), strict=True)):
        expected = (answer + "\n").encode("ascii")
        if line != expected:
            raise ValueError(f"{name} command {i} {command} expected {expected!r}, got {line!r}")


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", "FeeQueueVectors.lean"],
        input=inputs(), cwd=ROOT / "formal", stdout=subprocess.PIPE, timeout=180, check=True,
    ).stdout


def probe_source(src: dict[str, str]) -> str:
    guard.check(src)
    template = Path(__file__).with_name("fee_queue_vectors.rs").read_text()
    marker = "// __STORE__"
    if template.count(marker) != 1:
        raise ValueError("expected one queue store insertion point")
    return template.replace(marker, guard.store_source(src["queue"]))


def probe(src: dict[str, str], primitives: Path, model: Path, rustc: str) -> bytes:
    primitives, model = primitives.resolve(strict=True), model.resolve(strict=True)
    if model.parent != primitives.parent:
        raise ValueError("use matching Iroha libraries from one deps directory")
    with tempfile.TemporaryDirectory(prefix="fee-queue-") as directory:
        exe = Path(directory) / "probe"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=fee_queue_vectors",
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
    counts = Counter(c.split()[0] for c in VECTORS)
    refused = Counter(replay(VECTORS))["no"]
    print(f"{checked} agree on {len(VECTORS)} queue commands "
          f"({counts['reset']} resets, {counts['drop']} releases, {counts['hold']} holds, {refused} refused)")


if __name__ == "__main__":
    main()
