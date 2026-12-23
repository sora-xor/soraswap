#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare IVM range preflight, edits, iteration and private cleanup with Lean.

Run after building CodeC10ScrubRangesWalk and CodeC10ScrubState. All
2,381 cases use synthetic intervals and public fixture bytes. Of these,
2,362 compare the full state transition and 19 use shortened storage.
Compile selected Rust methods directly on a 64-bit host. The harness
supplies vector storage, grants reservations, uses a serial recorder and
replaces confidential discard with ordinary fixture writes. Trace and
tracking clear calls and Merkle coordinates are observed through stubs.
Full images use ScrubState.attempt. For deliberately short buffers the
Rust cleanup methods are compared with the underlying range and recorder
checks, bypassing the Lean import guard on backing size. This comparison
excludes allocation failures, concurrency and physical erasure guarantees.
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
SPAN = 32
U64 = (1 << 64) - 1
Intervals = tuple[tuple[int, int], ...]


class Case(NamedTuple):
    initial: Intervals
    start: int
    stop: int
    secret: bool
    heap: int = SPAN
    stack: int = SPAN
    size: int = STACK + SPAN
    recorder: int = 1  # 0 absent, 1 running, 2 stopped
    capacity: int = 2 * SPAN
    ordinal: int = 17

    def line(self) -> str:
        values = [self.heap, self.stack, self.size, self.recorder, self.capacity,
                  self.ordinal, self.start, self.stop, int(self.secret)]
        for lo, hi in self.initial:
            values.extend([lo, hi])
        return " ".join(map(str, values)) + "\n"


def samples() -> list[Case]:
    rows: set[Case] = set()
    seed = ((HEAP + 3, HEAP + 8), (HEAP + 12, HEAP + 15), (HEAP + 20, HEAP + 24),
            (STACK, STACK + 2), (STACK + 8, STACK + 11))
    # Both directions include empty, reversed, adjacent, contained,
    # crossing and multi-merge edits against canonical interval vectors.
    edges = [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 15, 16, 19, 20, 24, 25, 31, 32, 33]
    for initial in [(), seed[:1], seed]:
        for a in edges:
            for b in edges:
                for private in (False, True):
                    rows.add(Case(initial, HEAP + a, HEAP + b, private))
    # Each split exercises the one-slot public edit, including non-head ranges.
    for a, b in seed:
        if b - a > 2:
            rows.add(Case(seed, a + 1, b - 1, False))
    # Invalid final ranges must prevent a valid prefix from being erased.
    for start, stop in [(0, 1), (HEAP - 1, HEAP + 1), (HEAP + SPAN, STACK),
                        (HEAP, STACK + 1), (STACK - 1, STACK), (STACK, STACK + SPAN),
                        (STACK + SPAN - 1, STACK + SPAN + 1), (U64 - 1, U64), (0, U64)]:
        for private in (False, True):
            rows.add(Case(seed, start, stop, private))
    for size in [0, HEAP + 7, HEAP + 24, STACK + 10, STACK + 11, STACK + SPAN]:
        for heap, stack in [(23, 32), (24, 10), (24, 11), (32, 32)]:
            rows.add(Case(seed, 0, 0, False, heap, stack, size))
    # Exercise exact capacity and ordinal boundaries, stopped and absent
    # recorders, and the no-range bypass of diagnostic recording.
    for initial in [(), seed[:1], seed]:
        width = sum(b - a for a, b in initial)
        for mode in [0, 1, 2]:
            for cap in [0, max(0, width - 1), width, width + 1]:
                for ordinal in [0, U64 - len(initial), U64]:
                    # No interval change. Vary private register tags independently.
                    for tagged in (False, True):
                        rows.add(Case(initial, 0, 0, tagged, recorder=mode,
                                      capacity=cap, ordinal=ordinal))
    # Exercise raw scrub validation of empty and reversed labels without
    # changing the label list, outside the canonical edit assumptions.
    for stop in [HEAP + 4, HEAP + 5]:
        rows.add(Case(((HEAP + 5, stop),), 0, 0, False, size=STACK + SPAN - 1))
    return sorted(rows)


LEAN = r"""
import SoraSwap.CodeC10ScrubRangesWalk
import SoraSwap.CodeC10ScrubState

open SoraSwap
open CodeC10Region (Region Memory)
open CodeC10ScrubWalk (visit validate)
open CodeC10ScrubRecorder (Log)
open CodeC10ScrubState (Image attempt after capture)

def pairs : List Nat → Option (List Region)
  | [] => some []
  | a::b::xs => (pairs xs).map (⟨a,b⟩ :: ·)
  | [_] => none

def showRanges (rs : List Region) :=
  String.intercalate "," (rs.map fun r => s!"{r.start}-{r.stop}")

def showLog (d : Log) : String :=
  let rows := d.rows.map fun r =>
    let s := r.stamp
    s!"{s.step}/{s.ordinal}/{s.offset}/{s.address}/{r.old.toNat}/{r.after.toNat}"
  s!"{d.ordinal}:" ++ String.intercalate "," rows

def fixture : Memory := fun i => BitVec.ofNat 8 (i%251+1)

def run (s : Image) : Bool × Image :=
  if s.layout.top ≤ s.size then attempt s
  else if validate s.layout s.size s.labels then
    match capture s with
    | some log => (true,after s log)
    | none => (false,s)
  else (false,s)

def showFile (s : Image) :=
  let fields := (List.range 32).map fun i => s!"{(s.regs.words i).toNat}/{s.regs.tags i}"
  s!"{s.regs.dirty}:" ++ String.intercalate "," fields

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (heap::stack::size::mode::cap::ordinal::a::b::secret::rest) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad synthetic edit")
    let some xs := pairs rest | throw (IO.userError "incomplete interval")
    let r : Region := ⟨a,b⟩
    let grow := CodeC10ScrubRanges.needs xs r (secret == 1)
    let ys := CodeC10ScrubRangesWalk.walk xs r (secret == 1)
    let seen := visit ys
    let valid := validate ⟨0,heap,0x300000+stack⟩ size ys
    let called := valid && !ys.isEmpty && mode != 0
    let d : Log := ⟨mode == 1,cap,23,ordinal,[]⟩
    let file : CodeC10ScrubRegisters.File := ⟨fun i => BitVec.ofNat 64 i,
      fun i => secret == 1 && [1,12,31].contains i,false⟩
    let start : Image := ⟨⟨0,heap,0x300000+stack⟩,size,fixture,ys,file,ordinal%2 == 1,
      ⟨[1],[2],[3]⟩,if mode == 0 then none else some d⟩
    let (ok,finish) := run start
    let touched := if ok then seen else []
    let m := finish.mem
    let offsets := [0x100000,0x300000].flatMap fun start => (List.range 32).map (start + ·)
    let data := String.intercalate "," ((offsets.filter (· < size)).map fun i => toString (m i).toNat)
    let log := finish.recorder.elim "-" showLog
    IO.println (String.intercalate "|" [toString grow,showRanges ys,showRanges seen,toString ok,
      showRanges touched,data,toString called,log,showRanges finish.labels,showFile finish,
      toString finish.logs.trace.isEmpty,toString (finish.logs.reads.isEmpty && finish.logs.writes.isEmpty)])
"""


RUST = r"""
use std::cell::{Cell, RefCell, RefMut};
use std::io::{self, BufRead};
use std::ops::Range;

mod iroha_allocation { pub enum AllocationRefusal { DemandOverflow } }
mod error { pub enum ExecutionDeferral { LocalInvariantViolation, ActiveMemoryCapacity } }
use error::ExecutionDeferral;
#[allow(dead_code)]
enum VmDeferral {
    AllocationDeferred(iroha_allocation::AllocationRefusal),
    ExecutionDeferred(ExecutionDeferral),
    HostUnavailable,
}
#[allow(dead_code)]
enum VMError { Deferred(VmDeferral) }
mod iroha_crypto {
    pub trait Fixture { fn clear(&mut self); }
    impl Fixture for [u8] { fn clear(&mut self) { self.fill(0); } }
    impl Fixture for u64 { fn clear(&mut self) { *self = 0; } }
    pub fn zeroize_value_for_confidential_discard<T: Fixture + ?Sized>(data: &mut T) {
        data.clear();
    }
}

type Span = (u64, u64);
mod intervals {
    use super::*;
    trait Edit {
        fn insert_reserved(&mut self, i: usize, value: Span);
        fn remove_range(&mut self, indices: Range<usize>);
        fn remove_at(&mut self, i: usize);
    }
    impl Edit for Vec<Span> {
        fn insert_reserved(&mut self, i: usize, value: Span) { self.insert(i, value); }
        fn remove_range(&mut self, indices: Range<usize>) { self.drain(indices); }
        fn remove_at(&mut self, i: usize) { self.remove(i); }
    }
    pub(super) struct PrivateMemoryRanges {
        pub ranges: Vec<Span>,
        pub reserved: bool,
    }
    impl PrivateMemoryRanges {
        fn try_reserve_capacity(&mut self, n: usize) -> Result<(), VMError> {
            assert!(!self.reserved && n == self.ranges.len()+1);
            self.reserved = true;
            self.ranges.reserve(1);
            Ok(())
        }
__RANGES__
    }
}
use intervals::PrivateMemoryRanges;

#[derive(Clone)]
enum DiagnosticMemoryAccessKind { PrivateReset }
#[derive(Clone)]
enum DiagnosticMemoryPrivacyTag { Public }
#[derive(Clone)]
struct DiagnosticMemoryAccess {
    step_ordinal: u64, access_ordinal: u64, byte_offset: u32, address: u64,
    before: u8, after: u8, kind: DiagnosticMemoryAccessKind, privacy_tag: DiagnosticMemoryPrivacyTag,
}
struct Rows(Vec<DiagnosticMemoryAccess>);
impl Rows {
    fn as_slice(&self) -> &[DiagnosticMemoryAccess] { &self.0 }
    fn append(&mut self, rows: &[DiagnosticMemoryAccess]) -> Result<(), ()> {
        self.0.extend_from_slice(rows);
        Ok(())
    }
}
struct Log {
    started: bool, step_ordinal: u64, next_access_ordinal: u64, capacity: usize, rows: Rows,
}
struct Inner { log: RefCell<Log>, called: Cell<bool> }
impl Inner {
    fn lock(&self) -> RefMut<'_, Log> {
        assert!(!self.called.replace(true));
        self.log.borrow_mut()
    }
}
struct DiagnosticMemoryAccessRecorder { inner: Inner }
impl DiagnosticMemoryAccessRecorder {
__RECORDER__

    fn show(&self) -> String {
        let d = self.inner.log.borrow();
        let rows = d.rows.as_slice().iter().map(|r| {
            let DiagnosticMemoryAccessKind::PrivateReset = r.kind;
            let DiagnosticMemoryPrivacyTag::Public = r.privacy_tag;
            format!("{}/{}/{}/{}/{}/{}", r.step_ordinal, r.access_ordinal,
                    r.byte_offset, r.address, r.before, r.after)
        }).collect::<Vec<_>>().join(",");
        format!("{}:{}", d.next_access_ordinal, rows)
    }
}

struct Memory<'a> {
    data: &'a mut [u8],
    heap_limit: u64,
    stack_limit: u64,
    diagnostic_access_recorder: Option<DiagnosticMemoryAccessRecorder>,
    touched: Vec<Span>,
    tracking_cleared: Cell<bool>,
}
impl Memory<'_> {
__OWNER__
    fn update_merkle(&mut self, start: usize, len: usize) {
        self.touched.push((start as u64, (start+len) as u64));
    }
    fn clear_tracking(&self) { assert!(!self.tracking_cleared.replace(true)); }
__SCRUB__
}

struct Registers { gpr: [u64; 32], tags: [bool; 32], dirty: Cell<bool> }
impl Registers {
__REGISTERS__
    fn show(&self) -> String {
        let values = (0..32).map(|i| format!("{}/{}", self.gpr[i], self.tags[i]))
            .collect::<Vec<_>>().join(",");
        format!("{}:{}", self.dirty.get(), values)
    }
}

struct Owner<'a> {
    memory: Memory<'a>, registers: Registers, private_memory_bytes: PrivateMemoryRanges,
    zk_mode: bool, traces_cleared: bool,
}
mod lifecycle {
    use super::*;
    impl Owner<'_> {
        fn clear_zk_trace_logs(&mut self) {
            assert!(!self.traces_cleared);
            self.traces_cleared = true;
        }
__CLEANUP__
    }
}

fn show_ranges(rows: &[Span]) -> String {
    rows.iter().map(|(a,b)| format!("{a}-{b}")).collect::<Vec<_>>().join(",")
}
fn main() {
    assert_eq!(usize::BITS, 64);
    let offsets = [Memory::HEAP_START, Memory::STACK_START].into_iter()
        .flat_map(|start| start..start+32).map(|i| i as usize).collect::<Vec<_>>();
    let mut fixture = vec![165u8; Memory::STACK_START as usize + 32];
    for &i in &offsets { fixture[i] = (i%251+1) as u8; }
    let mut image = fixture.clone();
    for line in io::stdin().lock().lines() {
        let xs = line.unwrap().split_whitespace().map(|s| s.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        let [heap, stack, size, mode, capacity, ordinal, start, stop, secret, rest @ ..] =
            xs.as_slice() else { panic!("bad synthetic edit") };
        let mut tags = PrivateMemoryRanges {
            ranges: rest.chunks_exact(2).map(|r| (r[0],r[1])).collect(), reserved: false,
        };
        let r = *start..*stop;
        assert!(tags.try_prepare_update(&r, *secret == 1).is_ok());
        tags.apply_prepared_update(r, *secret == 1);
        let mut visits = vec![];
        while let Some(item) = tags.next_after(visits.last().map(|s: &Span| s.0)) {
            assert!(visits.len() < tags.ranges.len());
            visits.push(item);
        }
        let memory = Memory {
            data: &mut image[..*size as usize], heap_limit: *heap, stack_limit: *stack,
            diagnostic_access_recorder: (*mode != 0).then(|| DiagnosticMemoryAccessRecorder {
                inner: Inner { log: RefCell::new(Log {
                    started: *mode == 1, step_ordinal: 23, next_access_ordinal: *ordinal,
                    capacity: *capacity as usize, rows: Rows(vec![]),
                }), called: Cell::new(false) }
            }), touched: vec![], tracking_cleared: Cell::new(false),
        };
        let edited = show_ranges(&tags.ranges);
        let mut owner = Owner {
            memory, private_memory_bytes: tags,
            registers: Registers {
                gpr: std::array::from_fn(|i| i as u64),
                tags: std::array::from_fn(|i| *secret == 1 && [1, 12, 31].contains(&i)),
                dirty: Cell::new(false),
            }, zk_mode: *ordinal % 2 == 1, traces_cleared: false,
        };
        let ok = owner.scrub_private_state().is_ok();
        let memory = &owner.memory;
        let bytes = offsets.iter().filter_map(|&i| memory.data.get(i).map(u8::to_string))
            .collect::<Vec<_>>().join(",");
        let (called, log) = memory.diagnostic_access_recorder.as_ref()
            .map_or((false, "-".into()), |d| (d.inner.called.get(), d.show()));
        println!("{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}", owner.private_memory_bytes.reserved,
                 edited, show_ranges(&visits), ok, show_ranges(&memory.touched), bytes, called, log,
                 show_ranges(&owner.private_memory_bytes.ranges), owner.registers.show(),
                 owner.traces_cleared, memory.tracking_cleared.get());
        for &i in &offsets { image[i] = fixture[i]; }
        assert!(image == fixture, "write outside sampled windows");
    }
}
"""


METHODS = ("is_empty", "clear", "lower_bound", "try_prepare_update", "apply_prepared_update",
           "insert_prepared", "remove_prepared", "next_after")


def rust_source(iroha: Path) -> str:
    vm = iroha / "crates/ivm/src"
    tags = (vm / "private_memory_ranges.rs").read_text(encoding="utf-8")
    memory = (vm / "memory.rs").read_text(encoding="utf-8")
    scrub = (vm / "memory/private_scrub.rs").read_text(encoding="utf-8")
    recorder = (vm / "execution_memory_recorder/private_scrub.rs").read_text(encoding="utf-8")
    registers = (vm / "registers.rs").read_text(encoding="utf-8")
    lifecycle = (vm / "ivm/private_cleanup.rs").read_text(encoding="utf-8")
    ranges = "\n".join(single(tags, rf"^    (?:pub\(super\) )?fn {name}\(.*?^    \}}$")
                       for name in METHODS)
    owner = "\n".join([
        single(memory, r"^    pub const HEAP_START: [^\n]+;$"),
        single(memory, r"^    pub const STACK_START: [^\n]+;$"),
        *functions(memory, "stack_top", methods=True),
    ])
    wipe, = functions(scrub, "scrub_private_ranges", methods=True)
    record, = functions(recorder, "record_private_scrub", methods=True)
    words = "\n".join(functions(registers, "scrub_private has_private", methods=True))
    cleanup = "\n".join(single(lifecycle, rf"^    pub\(super\) fn {name}\(.*?^    \}}$")
                        for name in ("scrub_private_memory", "scrub_private_state"))
    return (RUST.replace("__RANGES__", ranges).replace("__OWNER__", owner)
            .replace("__SCRUB__", wipe).replace("__RECORDER__", record)
            .replace("__REGISTERS__", words).replace("__CLEANUP__", cleanup))


def compare(rows: list[Case], rust: list[str], lean: list[str]) -> None:
    if not rows or len(rust) != len(rows) or len(lean) != len(rows):
        raise ValueError(f"expected {len(rows)} observations, got Rust {len(rust)}, Lean {len(lean)}")
    fields = ("reservation", "edited ranges", "iteration", "cleanup", "touched intervals",
              "image", "recorder call", "diagnostic rows", "labels", "registers",
              "trace clear", "tracking clear")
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
    with TemporaryDirectory(prefix="ivm-scrub-") as name:
        root = Path(name)
        source = root / "scrub.rs"
        driver = root / "Scrub.lean"
        exe = root / "scrub"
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
    print(f"Compared {count} synthetic IVM private range edits, reservations, visits, "
          "cleanup results, memory, diagnostic rows, registers and trace clear calls.")


if __name__ == "__main__":
    main()
