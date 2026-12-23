/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedProgram

/-! Execute C10 words directly. Only the observations use the stable
operation identifiers of CodeSeedSpec. Branches, jumps, frame entries,
loads, stores and return instructions use the C10 image throughout. -/
namespace SoraSwap.CodeC10SeedMachine
open CodeSeedMachine (State Cell Frame Result Path Host Event initial restored enabled answer)
open CodeC10SeedProgram (entry load)
open CodeC10Word (Inst)

/-- Tags on comparison, helper, permission and cross-contract events.
These label the corresponding operations in the shared host specification.
The jumps that C10 folded into branches have no events. -/
def tag : Nat → Nat
  | 342 => 347 | 352 => 357 | 364 => 369 | 374 => 379 | 384 => 389
  | 475 => 480 | 519 => 526 | 501 => 508
  | 562 => 569 | 584 => 591 | 595 => 602 | 797 => 806 | 681 => 689
  | 631 => 639 | 658 => 666 | 677 => 685
  | 817 => 826 | 825 => 834 | 836 => 846 | 857 => 867 | 868 => 879 | 894 => 905
  | 907 => 918 | 919 => 931 | 934 => 947 | 960 => 974 | 976 => 990 | 990 => 1004
  | i => i

def constants : List (Nat × Nat) := [(3,1),(14,8),(25,5),(26,4),(28,2),(29,0)]

/-- The specification uses symbols 31 through 34 for the permission
field, permission name, account binding and invalid-name fallback. -/
def symbol (index : Nat) := if 30 ≤ index then index + 1 else index

def beginFrame (a : Frame) (flag : Bool) := {initial a flag with pc := entry a}

def site (s : State) := {s with pc := tag s.pc + 1}

def advance (s next : State) := {next with pc := s.pc + 1}

def service (host : Host) (s : State) (id : Nat) : Option State :=
  let op := if id < 65536 then 0x60000000 + id else 0x62000000 + id
  (CodeSeedMachine.service host (site s) op).map (advance s)

def helper (pc : Nat) : Option Frame :=
  if pc = 1 then some .ownerCheck else if pc = 461 then some .move else none

def nested (s : State) (dest : Nat) : Option State := do
  let frame ← helper dest
  -- Reuse the checked argument marshaller for this symbolic helper.
  let next ← CodeSeedMachine.call (site s) frame.entry
  return advance s next

def add (v : Cell) (n : Int) : Option Cell := do
  if n = 0 then return v
  match v with
  | .ptr i =>
    guard (0 ≤ (i : Int) + n ∧ (i : Int) + n < 2^64)
    return .ptr ((i : Int) + n).toNat
  | .raw 0 =>
    guard (0 ≤ n)
    return .raw n.toNat
  | _ => none

def target (s : State) (delta : Int) : Option Nat := do
  let i := (s.pc : Int) + delta
  guard (0 ≤ i ∧ i < 992)
  return i.toNat

def localStep (s : State) (word : Inst) : Option State := do
  let t := {s with pc := s.pc + 1}
  match word with
  | .immediate 0x20 d a k => return t.put d (← add (s.reg a) k)
  | .immediate 0x23 d a k =>
    let .raw x := s.reg a | none
    guard (0 ≤ k)
    return t.put d (.raw (x ^^^ k.toNat))
  | .immediate 0x30 d a k =>
    guard (0 ≤ k ∧ k < 128)
    return t.put d (← CodeSeedMachine.read s (s.reg a) k.toNat)
  | .store v a k =>
    guard (0 ≤ k ∧ k < 128)
    CodeSeedMachine.store t (s.reg a) k.toNat (s.reg v)
  | .literal 0x34 d i => return t.put d (.lit (symbol i))
  | .literal 0x35 d i =>
    let value ← constants.lookup i
    return t.put d (.raw value)
  | .branch op a b k =>
    guard (op = 0x40 ∨ op = 0x41)
    let .raw x := s.reg a | none
    let .raw y := s.reg b | none
    if (op == 0x40) == (x == y) then return {t with pc := ← target s k}
    return t
  | .jal 0 k => return {t with pc := ← target s k}
  | .jal 1 k => nested s (← target s k)
  | _ => none

def step (host : Host) (s : State) : Inst → Option State
  | .syscall id => service host s id
  | w => localStep s w

def run (body : List Nat) (a : Frame) (host : Host) : Nat → State → Option Result
  | 0,_ => none
  | fuel+1,s => do
    let w ← body[s.pc]?
    let op ← CodeC10Word.decode w
    if op = .immediate 0x48 0 1 0 ∧ s.reg 1 = .saved 1 then
      guard (restored a s)
      let out := (List.range a.width).map (fun i => s.mem (704+8*i))
      guard (!out.contains .missing)
      return ⟨.returned out,s.events.reverse⟩
    if op = .syscall 4 then
      let .lit table := s.reg 10 | none
      let .raw id := s.reg 11 | none
      guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
      return ⟨.aborted table id,s.events.reverse⟩
    run body a host fuel (← step host s op)

def invoke (body : List Nat) (a : Frame) (flag : Bool) (host : Host) :=
  run body a host 270 (beginFrame a flag)

def execute (body : List Nat) (p : Path) := invoke body p.frame (enabled p) (answer p)

def interpret (f : CodeImage.File) (p : Path) := execute (load f) p

end SoraSwap.CodeC10SeedMachine
