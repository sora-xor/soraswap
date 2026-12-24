/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochServices
import SoraSwap.CodeC10Word

/-! Step through each auction frame, its call interfaces and the common
abort code by fetching words from their certified image offsets. -/
namespace SoraSwap.CodeEpochMachine
open CodeEpochBlocks

def immAdd (v : Cell) (y : Int) : Option Cell := do
  if y = 0 then return v
  match v with
  | .raw 0 =>
    guard (0 ≤ y)
    return .raw y.toNat
  | .tuple i =>
    guard (y = 8)
    return .member i
  | .ptr i => return .ptr (← shift i y)
  | _ => none

def helper : Nat → Option Frame
  | 1 => some .active
  | 38 => some .running
  | 69 => some .existsOrder
  | 160 => some .assetScale
  | 205 => some .unit
  | 663 => some .capacity
  | 2275 => some .status
  | 2379 => some .filled
  | 2761 => some .lot
  | 2842 => some .move
  | 2986 => some .amount
  | 1967 => some .crosses
  | 3041 => some .orderEpoch
  | 3104 => some .orderOwner
  | 3763 => some .price
  | 5600 => some .tickPrice
  | 5972 => some .whole
  | 851 => some .closing
  | 750 => some .record
  | 3555 => some .archive
  | 3727 => some .distance
  | 5624 => some .totals
  | 1521 => some .triggerName
  | _ => none

def prepare (s : State) (dest : Nat) : Option (Event × Nat) := do
  let f ← helper dest
  let .ptr target := s.reg 12 | none
  let arity := (inputs f).length
  guard (s.reg 11 = .raw arity ∧ s.reg 13 = .raw f.width)
  let .ptr base := s.reg 31 | none
  guard (64 ≤ base ∧ target % 8 = 0 ∧ base ≤ target ∧ target + 8*f.width ≤ 512)
  let args ← if arity = 0 then do
      guard (s.reg 10 = .raw 0)
      pure []
    else do
      let .ptr source := s.reg 10 | none
      guard (source % 8 = 0 ∧ base ≤ source ∧ source + 8*arity ≤ 512 ∧
        (target + 8*f.width ≤ source ∨ source + 8*arity ≤ target))
      pure ((List.range arity).map (fun i => s.mem (source + 8*i)))
  guard (!args.contains .missing)
  return (.call (s.pc-1) f args,target)

/-- The symbols for the results of the call at this site. -/
def results (site width : Nat) : List Cell :=
  if width = 1 then [.out site] else (List.range width).map (.part site)

def call (s : State) (dest : Nat) : Option State := do
  let f ← helper dest
  let (e,i) ← prepare s dest
  return {s.record e with
    bank := fun j => if j = 10 then .ptr i else if j = 11 then .raw f.width
      else if j = 31 ∨ (j ≠ 1 ∧ j ∈ saved) then s.reg j else .missing
    mem := fun j => if i ≤ j ∧ j < i + 8*f.width then
        (if j % 8 = 0 then ((results (s.pc-1) f.width)[(j-i)/8]?).getD .missing else .missing)
      else s.mem j}

/-- Execute the decoded subset used by these frames. All LOAD64 and
STORE64 displacements in the checked program are nonnegative. Stack
adjustments and backward jumps use signed offsets. -/
def execute (host : Host) (s : State) (inst : CodeC10Word.Inst) : Option State := do
  let t := {s with pc := s.pc + 1}
  match inst with
  | .immediate 0x20 d x y => return t.put d (← immAdd (s.reg x) y)
  | .immediate 0x23 d x y =>
    let .raw b := s.reg x | none
    guard (0 ≤ y)
    return t.put d (.raw (b ^^^ y.toNat))
  | .three 0x0f d x y =>
    guard (s.reg y = .raw 0)
    match s.reg x with
    | .blob _ => return t.put d (.raw 1)
    | .raw 0 => return t.put d (.raw 0)
    | _ => none
  | .immediate 0x30 d x y =>
    guard (0 ≤ y)
    return t.put d (← read s (s.reg x) y.toNat)
  | .store d x y =>
    guard (0 ≤ y)
    store t (s.reg x) y.toNat (s.reg d)
  | .literal 0x34 d i => return t.put d (.lit i)
  | .literal 0x35 d i =>
    let k ← CodeEpochABI.constants.lookup i
    return t.put d (.raw k)
  | .branch op d x y =>
    guard (op = 0x40 ∨ op = 0x41)
    let .raw a := s.reg d | none
    let .raw b := s.reg x | none
    if (op == 0x40) == (a == b) then return {s with pc := ← shift s.pc y}
    return t
  | .jal d y =>
    guard (d ≤ 1)
    let dest ← shift s.pc y
    if d = 1 then call t dest else return {t with pc := dest}
  | .syscall id => service host t id
  | _ => none

def step (host : Host) (s : State) (w : Nat) : Option State := do
  execute host s (← CodeC10Word.decode w)

def run (body : Program) (a : Frame) (host : Host) : Nat → State → Option Result
  | 0,_ => none
  | fuel+1,s => do
    let w ← body.fetch s.pc
    if w = 0x48004000 ∧ s.reg 1 = .saved 1 then
      guard (restored a s)
      let out := (List.range a.width).map (fun i => s.mem (704+8*i))
      guard (!out.contains .missing)
      return ⟨.returned out,s.events.reverse⟩
    if w = 0x60000004 then
      let .lit table := s.reg 10 | none
      let .raw id := s.reg 11 | none
      guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
      return ⟨.aborted table id,s.events.reverse⟩
    run body a host fuel (← step host s w)

def invoke (body : Program) (a : Frame) (host : Host) := run body a host 1600 (initial a)

end SoraSwap.CodeEpochMachine
