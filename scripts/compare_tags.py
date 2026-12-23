#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare IVM private range queries, memory gates and register tags with Lean.

Run after building CodeC10TagMemory. Compile selected Rust methods with
vector-backed canonical range fixtures, a register tag mask and a supplied
stack limit. The fixtures contain no register data or memory contents.
A reversed interval tests both the raw interval APIs and an overflowing
address plus length. These are privacy checks alone. Ordinary memory
permissions, register updates and instruction dispatch are separate.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from typing import NamedTuple

from check_code_flow import functions, single

FORMAL = Path(__file__).resolve().parents[1] / "formal"
HEAP = 0x100000
STACK = 0x300000
U64 = (1 << 64) - 1
Intervals = tuple[tuple[int, int], ...]


class Case(NamedTuple):
    labels: Intervals
    start: int
    stop: int
    zk: bool
    stack: int = 32
    mask: int = 0
    x: int = 1
    y: int = 2

    def line(self) -> str:
        length = (self.stop - self.start) & U64
        values = [self.start, self.stop, length, int(self.zk), self.stack, self.mask, self.x, self.y]
        for lo, hi in self.labels:
            values.extend([lo, hi])
        return " ".join(map(str, values)) + "\n"


def samples() -> list[Case]:
    rows: set[Case] = set()
    # Include fully hidden, untagged and partially hidden spans in both
    # stack and heap. Exercise both neighbors of a lower-bound search.
    for base in (HEAP, STACK):
        intervals = ((base, base + 8), (base + 10, base + 11),
                     (base + 14, base + 17), (base + 24, base + 32))
        edges = [-1, 0, 1, 7, 8, 9, 10, 11, 12, 14, 15, 17, 23, 24, 25, 31, 32, 33]
        for labels in ((), intervals[:1], intervals):
            for a in edges:
                for b in edges:
                    for zk in (False, True):
                        rows.add(Case(labels, base + a, base + b, zk))
    # Exact top, the bytes just before and after it, and validity of
    # ranges with u64::MAX as an endpoint or length.
    mixed = ((HEAP + 1, HEAP + 10), (STACK, STACK + 8), (STACK + 16, STACK + 32))
    for zk in (False, True):
        for stack in (0, 7, 8, 9, 31, 32, 33, U64 - STACK):
            for start, stop in ((STACK, STACK), (STACK, STACK + 8), (STACK + 16, STACK + 32),
                                (HEAP + 1, STACK + 32), (STACK, U64), (U64 - 1, U64)):
                rows.add(Case(mixed, start, stop, zk, stack))
        for labels in ((), mixed, ((0, U64),), ((1, 3), (U64 - 8, U64))):
            for start, stop in ((0, U64), (1, 0), (U64, U64), (U64, 0), (U64 - 8, U64),
                                (U64 - 7, 0), (U64 - 1, 6), (U64, U64 - 1)):
                rows.add(Case(labels, start, stop, zk))
        # Order, aliasing and hardwired zero. A third trap operand can
        # cause refusal even when the first two are both public.
        for mask in (0, 2, 4, 6, 1 << 17, 1 << 31, 0xAAAA_AAAA, 0xFFFF_FFFE):
            for x in (0, 1, 2, 17, 31):
                for y in (0, 1, 2, 17, 31):
                    rows.add(Case(mixed, STACK, STACK + 8, zk, mask=mask, x=x, y=y))
    return sorted(rows)


LEAN = r"""
import SoraSwap.CodeC10TagMemory

open SoraSwap
open CodeC10Region (Region)
open CodeC10TagIntersect (count hit)

def pairs : List Nat → Option (List Region)
  | [] => some []
  | a::b::xs => (pairs xs).map (⟨a,b⟩ :: ·)
  | [_] => none

def bit (tag : Option Bool) := tag.elim "-" toString

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (addr::stop::len::mode::stack::mask::x::y::rest) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad synthetic query")
    let some xs := pairs rest | throw (IO.userError "incomplete interval")
    let r : Region := ⟨addr,stop⟩
    let zk := mode == 1
    let top := 0x300000 + stack
    let tags := mask.testBit
    let trap := CodeC10TagMemory.permit zk tags
    IO.println (String.intercalate "|" [toString (count xs r),toString (hit xs r),
      bit (CodeC10TagMemory.load zk xs top addr len),
      toString (CodeC10TagMemory.publicRead zk xs addr len),
      toString (CodeC10TagMemory.spill zk false top addr len),
      toString (CodeC10TagMemory.spill zk true top addr len),
      bit (CodeC10TagMemory.join zk tags x y),bit (CodeC10TagMemory.unary zk tags x),
      toString (trap []),toString (trap [x]),toString (trap [x,y]),toString (trap [x,y,17])])
"""


RUST = r"""
use std::io::{self, BufRead};
use std::ops::Range;

enum VmTrap { PrivacyViolation }
enum VMError { Trap(VmTrap) }

mod ranges {
    use super::*;
    pub(super) struct PrivateMemoryRanges { pub ranges: Vec<(u64, u64)> }
    impl PrivateMemoryRanges {
__RANGES__
    }
}
use ranges::PrivateMemoryRanges;

__REGISTER_COUNT__
struct Registers { tags: [bool; REGISTER_COUNT] }
impl Registers {
__TAG__
}
struct Memory { stack_limit: u64 }
impl Memory {
__MEMORY__
}
struct IVM {
    private_memory_bytes: PrivateMemoryRanges,
    memory: Memory,
    registers: Registers,
    zk_mode: bool,
}
impl IVM {
__METHODS__
}

fn bit(tag: Option<bool>) -> &'static str {
    match tag { None => "-", Some(false) => "false", Some(true) => "true" }
}

fn main() {
    assert_eq!(usize::BITS, 64);
    assert_eq!(REGISTER_COUNT, 32);
    for line in io::stdin().lock().lines() {
        let xs = line.unwrap().split_whitespace().map(|s| s.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        let [addr, stop, len, mode, stack, mask, x, y, rest @ ..] = xs.as_slice()
            else { panic!("bad synthetic query") };
        assert_eq!(rest.len() % 2, 0);
        assert_eq!(addr.wrapping_add(*len), *stop);
        let (x, y) = (*x as usize, *y as usize);
        let vm = IVM {
            zk_mode: *mode == 1,
            private_memory_bytes: PrivateMemoryRanges {
                ranges: rest.chunks_exact(2).map(|p| (p[0],p[1])).collect(),
            },
            registers: Registers { tags: std::array::from_fn(|i| mask & (1u64 << i) != 0) },
            memory: Memory { stack_limit: *stack },
        };
        let trap = |ids: &[usize]| vm.zk_require_public_trap_operands(ids).is_ok();
        println!("{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            vm.private_memory_bytes.intersection_len(*addr..*stop),
            vm.private_memory_bytes.intersects(*addr..*stop),
            bit(vm.memory_load_privacy_tag(*addr,*len).ok()),
            vm.ensure_public_memory(*addr,*len).is_ok(),
            vm.validate_memory_store_privacy(*addr,*len,false).is_ok(),
            vm.validate_memory_store_privacy(*addr,*len,true).is_ok(),
            bit(vm.zk_join_tags(x,y)), bit(vm.zk_unary_tag(x)),
            trap(&[]),trap(&[x]),trap(&[x,y]),trap(&[x,y,17]));
    }
}
"""


RANGES = ("is_empty", "lower_bound", "intersection_len", "intersects")
METHODS = ("memory_privacy_range", "memory_load_privacy_tag", "ensure_public_memory",
           "validate_memory_store_privacy", "zk_join_tags", "zk_unary_tag",
           "zk_require_public_trap_operands")


def rust_source(iroha: Path) -> str:
    vm = iroha / "crates/ivm/src"
    labels = (vm / "private_memory_ranges.rs").read_text(encoding="utf-8")
    memory = (vm / "memory.rs").read_text(encoding="utf-8")
    registers = (vm / "registers.rs").read_text(encoding="utf-8")
    machine = (vm / "ivm.rs").read_text(encoding="utf-8")
    words = (iroha / "crates/ivm_abi/src/instruction.rs").read_text(encoding="utf-8")
    count = single(words, r"^    pub const REGISTER_COUNT: [^\n]+;$")
    ranges = "\n".join(single(labels, rf"^    (?:pub\(super\) )?fn {name}\(.*?^    \}}$")
                       for name in RANGES)
    stack = "\n".join([
        single(memory, r"^    pub const STACK_START: [^\n]+;$"),
        *functions(memory, "stack_top", methods=True),
    ])
    tag, = functions(registers, "tag", methods=True)
    gates = "\n".join(functions(machine, " ".join(METHODS), methods=True))
    return (RUST.replace("__REGISTER_COUNT__", count).replace("__RANGES__", ranges)
            .replace("__MEMORY__", stack).replace("__TAG__", tag).replace("__METHODS__", gates))


def compare(rows: list[Case], rust: list[str], lean: list[str]) -> None:
    if not rows or len(rust) != len(rows) or len(lean) != len(rows):
        raise ValueError(f"expected {len(rows)} observations, got Rust {len(rust)}, Lean {len(lean)}")
    fields = ("byte count", "intersection", "load", "public read", "public spill",
              "private spill", "join", "unary", "empty trap", "first trap", "pair trap",
              "triple trap")
    for sample, actual, expected in zip(rows, rust, lean, strict=True):
        left, right = actual.split("|"), expected.split("|")
        if len(left) != len(fields) or len(right) != len(fields):
            raise ValueError(f"malformed observation for {sample}")
        for field, x, y in zip(fields, left, right, strict=True):
            if x != y:
                raise ValueError(f"{sample} differs in {field}, Rust {x!r}, Lean {y!r}")


def check(iroha: Path, formal: Path, *, lean_cmd: tuple[str, ...] = ("lake", "env", "lean")) -> int:
    rows = samples()
    data = "".join(row.line() for row in rows)
    with TemporaryDirectory(prefix="ivm-tags-") as name:
        root = Path(name)
        source = root / "tags.rs"
        driver = root / "Tags.lean"
        exe = root / "tags"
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
    print(f"Compared {count} synthetic IVM range queries, load, public read, spill, "
          "register propagation and trap admission decisions.")


if __name__ == "__main__":
    main()
