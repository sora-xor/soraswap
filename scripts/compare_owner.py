#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare IVM ordinary memory and OUTPUT cursor decisions against Lean.

Run against the local reviewed Iroha checkout after building CodeC10OwnerBatch.
Only synthetic offsets are passed to the fixtures. The Rust harness assumes
frame admission and a 64-bit logical memory length, without allocating an
image or reading or modifying its contents. No tracking or funding is run.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from typing import NamedTuple

from check_code_flow import functions, single

FORMAL = Path(__file__).resolve().parents[1] / "formal"
U32 = (1 << 32) - 1
U64 = (1 << 64) - 1
HEAP = 0x100000
INPUT = 0x200000
OUTPUT = 0x210000
CAP = 0x8000
STACK = 0x300000


class Case(NamedTuple):
    code: int
    heap: int
    top: int
    cursor: int
    addr: int
    size: int


def samples() -> list[Case]:
    rows: set[Case] = set()
    full = (HEAP, INPUT - HEAP, STACK + 0x400000)
    for code, heap, top in [(0, 0, STACK + 0x10000), (37, 23, STACK + 0x10000), full]:
        # Include empty requests at shared endpoints, holes, and reads
        # straddling two regions that are individually readable.
        for point in (0, code, HEAP, HEAP + heap, INPUT, OUTPUT, OUTPUT + CAP, STACK, top):
            for addr in (point - 8, point - 1, point, point + 1):
                if addr >= 0:
                    for size in (0, 1, 2, 8, 16, 0x10000):
                        rows.add(Case(code, heap, top, 0, addr, size))
        for addr, size in ((0, code), (HEAP, heap), (INPUT, OUTPUT - INPUT),
                           (OUTPUT, CAP), (STACK, top - STACK)):
            rows.add(Case(code, heap, top, 0, addr, size))

    # Exercise cursor rewind, forward gaps, exact fits, one-byte overruns
    # and denied writes where the cursor decision alone would succeed.
    for cursor in (0, 1, 8, CAP // 2, CAP - 1, CAP):
        for offset in (-1, 0, 1, cursor - 1, cursor, cursor + 1, CAP - 1, CAP, CAP + 1):
            rest = max(0, CAP - offset)
            for size in (0, 1, 8, rest, rest + 1, U64):
                rows.add(Case(*full, cursor, OUTPUT + offset, size))

    # An abstract large stack isolates u32 length conversion and checked
    # u64 addition. The concrete IVM stack allocator has a lower limit.
    for addr in (STACK, U64 - U32, U64 - 8, U64 - 1, U64):
        for size in (0, 1, 8, 9, U32, U32 + 1, U64):
            rows.add(Case(0, 0, U64, 7, addr, size))
    return sorted(rows)


LEAN = r"""
import SoraSwap.CodeC10OwnerBatch
open SoraSwap
open CodeC10OwnerMap (Map Valid allow)
open CodeC10OwnerCursor (capacity native)
open CodeC10OwnerBatch (record)

def cursorText (n : Option Nat) := n.elim "-" toString

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [code,heap,top,c,a,n] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected six natural numbers")
    let x : Map := ⟨code,heap,top⟩
    let r : CodeC10Region.Region := ⟨a,a+n⟩
    unless Valid x ∧ c ≤ capacity ∧ a < 2^64 ∧ n < 2^64 do
      throw (IO.userError "invalid owner map or input")
    IO.println s!"{allow x r false} {allow x r true} {cursorText (native c a n)} {cursorText (record x c r)}"
"""


RUST = r"""
use std::io::{self, BufRead};
use std::ops::BitOr;

#[derive(Clone, Copy)]
__PERMISSIONS__

#[allow(dead_code)]
enum VmTrap { MemoryAccessViolation { addr: u32, perm: Perm } }
#[allow(dead_code)]
enum VMError { Trap(VmTrap) }
fn likely(value: bool) -> bool { value }

struct Frames;
impl Frames {
    fn check_access(&self, _: u64, _: u64, _: Perm) -> Result<(), VMError> { Ok(()) }
}
struct Span(usize);
impl Span {
    fn len(&self) -> usize { self.0 }
}
struct Memory {
    code_length: u64, heap_limit: u64, stack_limit: u64, output_cursor: u64,
    call_frames: Frames, data: Span,
}
impl Memory {
__ACCESS__

    fn record(&self, addr: u64, len: u64) -> Result<u64, VMError> {
__STORE_CHECKS__
        let _ = (start, end);
        Ok(output_cursor)
    }
}
fn cursor_text(value: Result<u64, VMError>) -> String {
    value.map(|v| v.to_string()).unwrap_or_else(|_| "-".into())
}
fn main() {
    assert_eq!(usize::BITS, 64);
    for line in io::stdin().lock().lines() {
        let [code, heap, top, cursor, addr, size]: [u64; 6] = line.unwrap()
            .split_whitespace().map(|x| x.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap();
        let m = Memory {
            code_length: code, heap_limit: heap, stack_limit: top - Memory::STACK_START,
            output_cursor: cursor, call_frames: Frames, data: Span(top.try_into().unwrap()),
        };
        println!("{} {} {} {}",
            m.checked_region_bounds_for(addr, size, Perm::READ).is_ok(),
            m.checked_region_bounds_for(addr, size, Perm::WRITE).is_ok(),
            cursor_text(m.checked_output_append_cursor(addr, size)),
            cursor_text(m.record(addr, size)));
    }
}
"""


def rust_source(iroha: Path) -> str:
    # Reuse the same unique-match selectors as the ivm_entry, ivm_access
    # and ivm_spills reviews. Only the permission-related definitions enter
    # the fixture, never the surrounding implementation or a Cargo build.
    memory = (iroha / "crates/ivm/src/memory.rs").read_text(encoding="utf-8")
    abi = (iroha / "crates/ivm_abi/src/error.rs").read_text(encoding="utf-8")
    permissions = "\n".join([
        single(abi, r"^pub struct Perm\(u8\);$"),
        single(abi, r"^impl Perm \{.*?^\}$"),
        single(abi, r"^impl BitOr for Perm \{.*?^\}$"),
    ])
    access = "\n".join([
        single(memory, r"^    pub const HEAP_START: [^\n]+;$"),
        *(single(memory, rf"^    pub const {name}: [^\n]+$")
          for name in ("STACK_START", "STACK_SLOP", "INPUT_START", "INPUT_SIZE",
                       "OUTPUT_START", "OUTPUT_SIZE")),
        *functions(memory, "region_perm check_perm checked_region_bounds_for "
                           "checked_output_append_cursor", methods=True),
    ])
    store, = functions(memory, "store_bytes", methods=True)
    checks = single(store, r"^        let \(start, end\) = self\.checked_region_bounds_for"
                           r"\(addr, len, Perm::WRITE\)\?;\n"
                           r"        let output_cursor = self\.checked_output_append_cursor"
                           r"\(addr, len\)\?;$")
    return (RUST.replace("__PERMISSIONS__", permissions)
            .replace("__ACCESS__", access).replace("__STORE_CHECKS__", checks))


def compare(rows: list[Case], rust: list[str], lean: list[str]) -> None:
    if not rows or len(rust) != len(rows) or len(lean) != len(rows):
        raise ValueError(f"expected {len(rows)} observations, got Rust {len(rust)}, Lean {len(lean)}")
    for sample, actual, expected in zip(rows, rust, lean, strict=True):
        if actual != expected:
            raise ValueError(f"{sample} differs (read, write, cursor, checked store) "
                             f"Rust {actual!r}, Lean {expected!r}")


def check(iroha: Path, formal: Path, *, lean_cmd: tuple[str, ...] = ("lake", "env", "lean")) -> int:
    rows = samples()
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    with TemporaryDirectory(prefix="ivm-owner-") as name:
        root = Path(name)
        source = root / "owner.rs"
        driver = root / "Owner.lean"
        exe = root / "owner"
        source.write_text(rust_source(iroha), encoding="utf-8")
        driver.write_text(LEAN, encoding="utf-8")
        subprocess.run(["rustc", "--edition=2024", "-Dwarnings", str(source), "-o", str(exe)],
                       cwd=root, check=True)
        rust = subprocess.check_output([str(exe)], cwd=root, input=data, text=True)
        lean = subprocess.check_output([*lean_cmd, "-DwarningAsError=true", "-DautoImplicit=false",
                                        "--run", str(driver)], cwd=formal, input=data, text=True)
        compare(rows, rust.splitlines(), lean.splitlines())
    return len(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path, help="reviewed local Iroha checkout")
    parser.add_argument("--formal", type=Path, default=FORMAL, help="built Lean project directory")
    args = parser.parse_args()
    try:
        count = check(args.iroha.resolve(strict=True), args.formal.resolve(strict=True))
    except subprocess.CalledProcessError as exc:
        parser.exit(1, f"{exc}\n{exc.stdout or ''}")
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"Compared {count} synthetic IVM ranges for READ, WRITE, OUTPUT cursor and checked store.")


if __name__ == "__main__":
    main()
