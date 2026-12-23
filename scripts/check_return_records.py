#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare C10 return framing and argument schemas against local Iroha offline.

Use the compiled Lean modules and synthetic repeated bytes. Compare full
short frames, the native measured and serialized sizes at every boundary,
the three nonempty argument schemas, and the gas formulas evaluated on
those sizes. This does not execute an IVM or validate the repeated bytes
as typed return values.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / "tmp/native-intent-frames/target"
LIMIT = 1048576 - 39
SHAPES = (("account", 1), ("quantity", 1), ("router", 6), ("executor", 8))
ARGUMENTS = (("trade", 2, 2), ("quoteInput", 3, 3), ("poolQuote", 4, 3))
AMOUNTS = (84, 85, 86, 127, 128, 148)


def samples(n: int) -> list[int]:
    # Each extra 89-byte pointer adds 103 framed bytes. At the record
    # cap all three variable-length prefixes for the first value are wide.
    tail = 103 * (n - 1)
    exact = LIMIT - 102 - tail
    lower = LIMIT - 72 - n - 89 * (n - 1)
    cuts = (106, 115, 120, 16360 - tail, 16370, 16376, exact, lower)
    return [39, 89, 96, 97, 98, 99] + [cut + delta for cut in cuts for delta in (-1, 0, 1)]


def native_cases() -> bytes:
    return "".join(" ".join(map(str, samples(n))) + "\n" for _, n in SHAPES).encode("ascii")


def native(iroha: Path, target: Path) -> bytes:
    # Use the same workspace patches, lock and offline dependency cache as
    # check_native_intent_frames.py. Keep a distinct binary in the cache.
    tmp = ROOT / "tmp"
    target = target.resolve()
    if not target.is_relative_to(tmp.resolve()) or target == tmp.resolve():
        raise ValueError("select a Cargo target directory under repository tmp/")
    script = (ROOT / "tools/contract_deploy/build.sh").read_text(encoding="utf-8")
    _, start, rest = script.partition("<<'PY'\n")
    generator, end, _ = rest.partition("\nPY\n")
    if not start or not end or script.count("<<'PY'") != 1:
        raise ValueError("review contract deployment manifest generator")
    tmp.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="return-records-", dir=tmp) as directory:
        work = Path(directory)
        (work / "src").mkdir()
        (work / "src/main.rs").write_bytes(Path(__file__).with_name("native_return_records.rs").read_bytes())
        subprocess.run([sys.executable, "-", work, iroha, work], input=generator.encode(), check=True, timeout=30)
        manifest = work / "Cargo.toml"
        body = manifest.read_text(encoding="utf-8")
        old = '[[bin]]\nname = "soraswap-contract-deploy"'
        if body.count(old) != 1:
            raise ValueError("review contract deployment binary target")
        manifest.write_text(body.replace(old, '[[bin]]\nname = "soraswap-return-records"'), encoding="utf-8")
        env = dict(os.environ, CARGO_NET_OFFLINE="true", NORITO_SKIP_BINDINGS_SYNC="1",
                   CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0", RUSTUP_AUTO_INSTALL="0")
        return subprocess.run(
            ["cargo", "run", "--quiet", "--offline", "--jobs", "3", "--bin", "soraswap-return-records",
             "--manifest-path", manifest, "--target-dir", target], cwd=iroha, env=env,
            input=native_cases(), stdout=subprocess.PIPE, timeout=1800, check=True,
        ).stdout


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "-s262144", "--run", "ReturnRecordVectors.lean"],
        cwd=ROOT / "formal", stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, timeout=180, check=True,
    ).stdout


def compare(reference: bytes, actual: bytes) -> tuple[int, int]:
    """Reject incomplete or duplicated results even if both programs agree."""
    expected = reference.decode("ascii").splitlines()
    observed = actual.decode("ascii").splitlines()
    count = sum(len(samples(n)) for _, n in SHAPES)
    total = 1 + len(SHAPES) + count + len(ARGUMENTS) * (1 + len(AMOUNTS))
    if len(expected) != total or len(observed) != total:
        raise ValueError("incomplete return record or argument inventory")
    pairs = iter(zip(expected, observed))

    def row(key: str, fields: int) -> list[str]:
        left, right = next(pairs)
        if left != right:
            raise ValueError(f"native and Lean outputs disagree at {key}")
        data = left.split()
        if len(data) != fields or not left.startswith(key + " "):
            raise ValueError(f"missing or malformed result at {key}")
        return data

    def schema_row(key: str) -> tuple[int, bytes]:
        schema_size, digest, schema = row(key, len(key.split()) + 3)[-3:]
        if (not re.fullmatch("[0-9a-f]{64}", digest) or not schema
                or len(bytes.fromhex(schema)) != int(schema_size)):
            raise ValueError(f"invalid schema frame for {key}")
        return int(schema_size), bytes.fromhex(digest)

    if row("limit", 2)[1] != str(LIMIT):
        raise ValueError("unexpected return record limit")
    full = 0
    for label, n in SHAPES:
        _, digest = schema_row(f"schema {label} {n}")
        boundaries = set()
        for length in samples(n):
            key = f"record {label} {length}"
            _, _, _, size, lower, read, publish, fits, frame = row(key, 9)
            size = int(size)
            boundaries.add(size)
            if not (0 < int(lower) <= size and int(read) > int(publish) > 0
                    and fits == str(size <= LIMIT).lower()):
                raise ValueError(f"inconsistent costs or cap at {key}")
            if length < 128:
                raw = bytes.fromhex(frame)
                if len(raw) != size or raw[40:73] != b"\x20" + digest:
                    raise ValueError(f"invalid short frame at {key}")
                full += 1
            elif frame != "-":
                raise ValueError(f"unexpected large frame at {key}")
        if not {LIMIT - 1, LIMIT, LIMIT + 1} <= boundaries:
            raise ValueError(f"missing exact record cap cases for {label}")
    for label, width, pointers in ARGUMENTS:
        schema_size, _ = schema_row(f"arguments {label} {width} {pointers}")
        base = 32 + schema_size + (32 + 59 + 32) * width
        for amount in AMOUNTS:
            key = f"quote {label} {amount}"
            _, _, _, measured, gas = row(key, 5)
            pointer_bytes = amount + 85 + (pointers - 2) * 84
            if int(measured) != pointer_bytes or int(gas) != base + pointer_bytes:
                raise ValueError(f"inconsistent argument charge at {key}")
    return count, full


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path, help="local Iroha workspace with offline Cargo dependencies")
    parser.add_argument("--target-dir", type=Path, default=CACHE, help="Cargo cache under repository tmp/")
    args = parser.parse_args()
    try:
        actual = lean()
        count, full = compare(native(args.iroha.resolve(strict=True), args.target_dir), actual)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"Compared {len(SHAPES)} canonical return schemas and hashes, {count} record sizes and "
          f"gas calculations, and {full} complete short records.")
    print(f"Compared {len(ARGUMENTS)} canonical argument schemas and hashes and "
          f"{len(ARGUMENTS) * len(AMOUNTS)} argument gas quotes.")


if __name__ == "__main__":
    main()
