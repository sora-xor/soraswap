#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare fixed fee vectors with Lean and optionally the installed Iroha libraries.

Python uses unbounded integer arithmetic. Rust links the provided trusted rlibs
and compiles reviewed executor slices. No node, network or Cargo build is used.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

import check_fee_execution as guard


ROOT = Path(__file__).resolve().parents[1]
U64 = 2**64 - 1
U128 = 2**128 - 1
MAX = 2**511 - 1
UNIT = 10**28
GIB = 2**30
MONTH = 30 * 24 * 60 * 60


def units(m: int, scale: int) -> int:
    if not (0 <= m <= MAX and 0 <= scale <= 28 and (not scale or m % 10)):
        raise ValueError("noncanonical decimal fixture")
    return m * 10**(28 - scale)


def fits(n: int) -> bool:
    for _ in range(28):
        if n % 10:
            break
        n //= 10
    return 0 <= n <= MAX


def fees(rates: list[int], counts: list[int]) -> str:
    gas = min(U64, counts[2] + counts[3])
    total = 0
    for i, count in enumerate((1, counts[0], counts[1], gas)):
        term = units(*rates[2*i:2*i+2]) * count
        total += term
        # The wide path checks each product before each partial sum.
        if not fits(term) or not fits(total):
            return f"none {gas * counts[4] * UNIT}"
    return f"{total} {gas * counts[4] * UNIT}"


def pin(enabled: int, m: int, scale: int, size: int, replicas: int,
        start: int, stop: int, window: int) -> str:
    units(m, scale)
    if not replicas or start >= stop:
        return "none"
    volume = max(1, size if enabled else (size + GIB - 1) // GIB)
    seconds = volume * replicas * max(stop - start, window)
    if seconds > U128:
        return "none"
    # Round the entire obligation once to the 10^-9 currency quantum.
    divisor = (GIB if enabled else 1) * MONTH * 10**scale
    result, remainder = divmod(m * seconds * 10**9, divisor)
    if remainder and (enabled or 2 * remainder >= divisor):
        result += 1
    amount = result * 10**19
    return str(amount) if fits(amount) else "none"


def limits(gas_id: int, gas: int, nexus_id: int, nexus: int, *caps: int) -> str:
    by_kind = {}
    for i in range(0, len(caps), 3):
        kind, asset, amount = caps[i:i+3]
        by_kind.setdefault(kind, (asset, amount))
    for kind, asset, amount in ((1, gas_id, gas), (0, nexus_id, nexus)):
        if not amount:
            continue
        if kind not in by_kind or by_kind[kind][0] != asset or by_kind[kind][1] < amount:
            return "0"
    return "1"


def cases():
    # Each decimal scale, both alignment directions, the last compact
    # mantissa and the first wide one, and the signed 512-bit boundary.
    for d in range(29):
        for x, i, y, j in ((MAX, d, MAX, d), (MAX, d, MAX, (d+1) % 29),
                           (U128, d, U128 + 1, d), (U128 + 1, d, U128, 28-d),
                           (0, 0, 1, d), (1, d, 0, 0)):
            yield "compare", (x, i, y, j), str(int(units(x, i) > units(y, j)))
        rates = [1, d, 1, 28-d, 7, d, 3, 28-d]
        counts = [201, 1, 200, 0, 2]
        yield "fees", (*rates, *counts), fees(rates, counts)

    for rates, counts in (
        ([0, 0] * 4, [0] * 5),
        ([0, 0] * 4, [U64] * 5),
        ([1, 1, 1, 1, 1, 1, 1, 1], [4, 1, 3, 1, 7]),
        ([1, 9, 2, 12, 3, 1, 0, 0], [300, 0, U64-1, 2, U64]),
        ([1, 9, 2, 12, 3, 1, 1, 28], [U64] * 5),
        ([U128, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0]),
        ([U128, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0]),
        ([U128, 9, 1, 28, 0, 0, 0, 0], [1, 0, 0, 0, 0]),
        ([MAX, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1]),
        ([MAX, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1]),
        ([MAX, 28, 3, 28, 0, 0, 0, 0], [1, 0, 0, 0, 1]),
        ([6, 28, MAX, 28, 0, 0, 0, 0], [2, 0, 0, 0, 1]),
        ([MAX, 28, 1, 28, 2, 28, 0, 0], [1, 1, 0, 0, 1]),
        ([0, 0, MAX, 1, 0, 0, 0, 0], [10, 0, 0, 0, 1]),
        ([0, 0, 0, 0, 0, 0, MAX, 0], [0, 0, 1, 1, 1]),
    ):
        yield "fees", (*rates, *counts), fees(rates, counts)

    for enabled in (0, 1):
        for size in (0, 1, GIB-1, GIB, GIB+1, U64):
            for count in (1, 65535):
                args = (enabled, 5, 1, size, count, 5, 30, 604800)
                yield "pin", args, pin(*args)
        for args in (
            (1, 9, GIB, 1, 0, MONTH//2-1, 1),
            (1, 9, GIB, 1, 0, MONTH//2, 1),
            (1, 9, GIB, 1, 0, MONTH//2+1, 1),
            (1, 9, GIB, 1, 0, MONTH, 1),
            (1, 28, 0, 1, 0, 1, 1),
            (5, 1, 10, 0, 1, 2, 1),
            (5, 1, 10, 1, 2, 2, 1),
            (5, 1, 10, 1, 2, 1, 1),
            (5, 1, U64, 1, 0, U64, 1),
            (5, 1, U64, 2, 0, U64, 1),
            (MAX, 0, GIB, 1, 0, MONTH, 1),
            (MAX, 0, GIB, 2, 0, MONTH, 1),
            (MAX, 28, GIB, 1, 0, 1, U64),
        ):
            yield "pin", (enabled, *args), pin(enabled, *args)

    for nexus_id in (2, 255):
        for a in (0, 1, 2, 3):
            for b in (0, 1, 2, 3):
                gas, nexus = (1, 2, 2), (0, nexus_id, 2)
                for caps in ((), gas, nexus, nexus+gas, gas+nexus, (1, 9, 2)+gas+nexus,
                             (0, nexus_id, 1)+nexus+gas, nexus+gas+(1, 2, 1)):
                    args = (2, a, nexus_id, b, *caps)
                    yield "limits", args, limits(*args)
    for cap, low, other in ((1, 0, 2), (UNIT, UNIT-1, UNIT+1), (MAX, MAX-1, MAX*10),
                            (MAX*UNIT, MAX*UNIT//10, (MAX-1)*UNIT)):
        for paid in (cap, low, other):
            args = (0, paid, 0, 0, 1, 0, cap)
            yield "limits", args, limits(*args)


VECTORS = tuple(cases())


def inputs() -> bytes:
    return "".join(f"{op} {' '.join(map(str, args))}\n" for op, args, _ in VECTORS).encode("ascii")


def compare(output: bytes, name: str) -> None:
    rows = output.splitlines(keepends=True)
    if len(rows) != len(VECTORS):
        raise ValueError(f"wrong {name} fee vector count")
    for i, (row, (op, args, expected)) in enumerate(zip(rows, VECTORS, strict=True)):
        if row != (expected + "\n").encode("ascii"):
            raise ValueError(f"{name} fee vector {i} ({op} {args}) expected {expected}, got {row!r}")


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", "FeeExecutionVectors.lean"],
        input=inputs(), cwd=ROOT / "formal", stdout=subprocess.PIPE, timeout=180, check=True,
    ).stdout


def probe_source(src: dict[str, str]) -> str:
    guard.check(src)
    code = guard.sections(src)
    methods = guard.item(src["executor"], "pub struct FeeChargeBound {") + code["amount"] + code["limits"]
    template = Path(__file__).with_name("fee_vectors.rs").read_text()
    marker = "// __EXECUTOR__"
    if template.count(marker) != 1:
        raise ValueError("expected one Rust fee insertion point")
    return template.replace(marker, methods)


def probe(src: dict[str, str], primitives: Path, model: Path, rustc: str) -> bytes:
    primitives, model = primitives.resolve(strict=True), model.resolve(strict=True)
    if model.parent != primitives.parent:
        raise ValueError("use matching Iroha libraries from one deps directory")
    with tempfile.TemporaryDirectory(prefix="fee-vectors-") as directory:
        exe = Path(directory) / "probe"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=fee_vectors",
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
    counts = Counter(op for op, _, _ in VECTORS)
    print(f"{checked} agree on {len(VECTORS)} fee vectors ({dict(counts)})")


if __name__ == "__main__":
    main()
