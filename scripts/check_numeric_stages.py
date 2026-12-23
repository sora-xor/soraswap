#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Cross-check staged V1 frame, TLV, and private-record admission.

Only deterministic public fixtures enter either process. Pass --oracle
to compare with a locally built scripts/numeric_stage_oracle.rs too.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import blake2b, sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_argument_source import one
import check_numeric_frame as numeric
import check_private_records as private

REVIEWED = {
    "integer": "89ce491ec7e41a6b2d7656f8d0648316d2c9597d58a1b22926a1fed1cf4491eb",
    "scaled": "563cf43a7fd1bc95e83beeea580bcde26291ae5f8dbd2ca461a41f78895bc098",
    "observed": "b837a13527e99776cfe88988dc5dadf8807b8e7ca0dcb63bdc6d00e0e68d7bc9",
}


def reviewed(src: dict[str, str]) -> dict[str, str]:
    num, big, abi = src["num"], src["big"], src["abi"]
    # All three nominal wrappers dispatch to the generic staged decoder.
    wrappers = re.findall(r"^    pub fn decode_frame_observed<.*?^    \}$", abi, re.M | re.S)
    if len(wrappers) != 3:
        raise ValueError("expected three observed numeric decoders")
    return {
        "integer": "\n".join([
            one(big, r"^    pub fn from_twos_bytes\(.*?^    \}$"),
            one(big, r"^pub\(crate\) fn canonical_twos_payload\(.*?^\}$"),
        ]),
        "scaled": "\n".join([
            one(num, r"^    pub\(crate\) fn try_new_raw<.*?^    \}$"),
            one(num, r"^    pub fn validate_decimal_observed<.*?^    \}$"),
            one(num, r"^    pub fn from_canonical_numeric\(.*?^    \}$"),
            *(one(num, rf"^fn {name}[<(].*?^\}}$") for name in (
                "validate_decimal_parts_observed", "magnitude_divisible_by_ten", "logical_limbs")),
        ]),
        "observed": "\n".join([*wrappers, one(abi, r"^fn decode_frame_observed<.*?^\}$")]),
    }


def check_sources(src: dict[str, str]) -> None:
    actual = {name: sha256(s.encode()).hexdigest() for name, s in reviewed(src).items()}
    if actual != REVIEWED:
        changed = sorted(k for k in actual.keys() | REVIEWED.keys() if actual.get(k) != REVIEWED.get(k))
        raise ValueError("review staged numeric sources for " + ", ".join(changed))


@dataclass(frozen=True)
class Case:
    name: str
    mode: str
    kind: int
    data: bytes
    value: tuple[int, int] | None


def frame(kind: int, body: bytes) -> bytes:
    name = private.KINDS[kind].title()
    schema = sha256(b"norito:v1:type-name\0" + f"iroha.numeric.{name}ValueV1".encode()).digest()[:16]
    return (b"NRT0\0\0" + schema + b"\0" + len(body).to_bytes(8, "little")
            + numeric.crc64(body).to_bytes(8, "little") + b"\0" + body)


def envelope(kind: int, payload: bytes) -> bytes:
    digest = bytearray(blake2b(payload, digest_size=32).digest())
    digest[-1] |= 1
    tag = (17, 18, 16)[kind]
    return tag.to_bytes(2, "big") + b"\1" + len(payload).to_bytes(4, "big") + payload + digest


def cases() -> list[Case]:
    result = []

    def add(name, kind, data, value=None):
        result.extend([
            Case(name, "frame", kind, data, value),
            Case(name, "envelope", kind, envelope(kind, data), value),
            Case(name, "record", kind, private.wrap(kind, data), value),
        ])

    for name, m, scale in private.CASES:
        row = numeric.vector(name, m, scale)
        kind = private.KINDS.index(row["kind"])
        data = bytes.fromhex(row["frame_hex"])
        add(name, kind, data, (m, scale or 0))
        for mode, wire in (("frame", data), ("record", private.wrap(kind, data)),
                           ("envelope", bytes.fromhex(row["envelope_hex"]))):
            for other in (0, 1, 2):
                if other != kind:
                    result.append(Case(f"{name}-as-{other}", mode, other, wire, None))
            for label, bad in (("short", wire[:-1]), ("long", wire + b"\0")):
                result.append(Case(f"{name}-{label}", mode, kind, bad, None))

    # Every legal signed width, including the extreme negative value.
    # Recompute the enclosing fields even for redundant sign extension.
    for width in range(1, 65):
        edge = 1 << (8 * width - 1)
        for sign, m in (("min", -edge), ("max", edge - 1)):
            label = f"width-{width}-{sign}"
            signed = m.to_bytes(width, "little", signed=True)
            add(label, 0, frame(0, width.to_bytes(4, "little") + signed), (m, 0))
            padded = signed + (b"\xff" if m < 0 else b"\0")
            add(label + "-extended", 0, frame(0, (width + 1).to_bytes(4, "little") + padded))

    # Nonzero high limbs make divisibility depend on fold order.
    for kind in (1, 2):
        for scale in (0, 1, 28, 29):
            for m in (0, -1, 1, 2**64 + 4, 2**64 + 3, -(2**64 + 4), -(2**64 + 3)):
                width = 0 if m == 0 else (1 if abs(m) == 1 else 9)
                body = width.to_bytes(4, "little") + m.to_bytes(width, "little", signed=True) + bytes([scale])
                good = scale <= 28 and (scale == 0 or m % 10 != 0) and (kind != 2 or m >= 0)
                add(f"scaled-{kind}-{scale}-{m}", kind, frame(kind, body), (m, scale) if good else None)

    for kind in range(3):
        tail = b"" if kind == 0 else b"\0"
        for index, body in enumerate((b"", b"\0" * 3, b"\xff" * 4, b"\1\0\0\0\0" + tail,
                                      b"\2\0\0\0\1" + tail, b"\0" * 5 + tail)):
            add(f"bad-body-{kind}-{index}", kind, frame(kind, body))
        valid = frame(kind, b"\1\0\0\0\1" + tail)
        for mode, data in (("frame", valid), ("record", private.wrap(kind, valid)),
                           ("envelope", envelope(kind, valid))):
            for offset in range(len(data)):
                bad = bytearray(data)
                bad[offset] ^= 1
                result.append(Case(f"flip-{kind}-{offset}", mode, kind, bytes(bad), None))
        # Keep the outer checksum valid while damaging its compact fields.
        outer = private.wrap(kind, valid)
        for offset in (0, 1, 5, 6, 13):
            body = bytearray(outer[40:])
            body[offset] ^= 0x80
            bad = outer[:31] + numeric.crc64(body).to_bytes(8, "little") + outer[39:40] + body
            result.append(Case(f"field-{kind}-{offset}", "record", kind, bytes(bad), None))
    for mode in ("frame", "record", "envelope"):
        for length in (0, 1, 39, 40, 512, 513):
            result.append(Case(f"size-{length}", mode, 0, bytes(length), None))
    return result


LEAN = r"""import SoraSwap.NumericPrivate
open SoraSwap
open NumericScalar (Scalar Kind)

def evaluate (mode : String) (k : Kind) (bs : List UInt8) : Option Scalar :=
  if mode = "frame" then NumericStage.decode k bs
  else if mode = "record" then NumericPrivate.decode k bs
  else (NumericPointer.parse bs).filter fun x => decide (x.kind = k)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mode::tag::data := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "missing fields")
    unless ["frame","record","envelope"].contains mode do throw (IO.userError "unknown mode")
    let some k := tag.toNat?.bind CodeC10InputRecord.kind | throw (IO.userError "unknown tag")
    let some ns := data.mapM String.toNat? | throw (IO.userError "invalid byte")
    unless ns.all (· < 256) do throw (IO.userError "byte out of range")
    match evaluate mode k (ns.map Nat.toUInt8) with
    | none => IO.println "no"
    | some x => IO.println s!"ok {CodeC10InputRecord.tag x.kind} {x.m} {x.scale}"
"""


def results(rows: list[Case], output: str, source: str) -> None:
    lines = output.splitlines()
    if len(lines) != len(rows):
        raise ValueError(f"{source} returned {len(lines)} rows for {len(rows)} cases")
    for case, line in zip(rows, lines, strict=True):
        expected = "no"
        if case.value is not None:
            m, scale = case.value
            expected = f"ok {case.kind} {m} {scale}"
        if line != expected:
            raise ValueError(f"{source} disagreed on {case.mode}/{case.name}: {line!r} != {expected!r}")


def compare(rows: list[Case], formal: Path, oracle: Path | None) -> None:
    inputs = "".join(f"{case.mode} {case.kind} " + " ".join(map(str, case.data)) + "\n" for case in rows)
    with TemporaryDirectory(prefix="numeric-stage-") as tmp:
        source = Path(tmp) / "Stages.lean"
        source.write_text(LEAN, encoding="utf-8")
        out = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--run", str(source)],
            cwd=formal, input=inputs, text=True)
    results(rows, out, "Lean")
    if oracle is not None:
        # This optional executable is supplied explicitly, never discovered on PATH.
        wire = "".join(f"{case.mode} {case.kind} {case.data.hex() or '-'}\n" for case in rows)
        results(rows, subprocess.check_output([str(oracle.resolve(strict=True))], input=wire, text=True),
                "Iroha")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--oracle", type=Path, help="compiled numeric_stage_oracle.rs")
    args = parser.parse_args()
    src = numeric.sources(args.iroha)
    numeric.check(src)
    private.check_sources(private.sources(args.iroha))
    check_sources(src)
    rows = cases()
    compare(rows, private.FORMAL, args.oracle)
    label = "Lean and Iroha" if args.oracle is not None else "Lean"
    for mode in ("frame", "envelope", "record"):
        total = sum(row.mode == mode for row in rows)
        accepted = sum(row.mode == mode and row.value is not None for row in rows)
        print(f"Checked {total} {mode} inputs in {label}, {accepted} accepted and {total-accepted} refused")


if __name__ == "__main__":
    main()

