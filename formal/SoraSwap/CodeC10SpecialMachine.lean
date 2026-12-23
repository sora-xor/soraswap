/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveMachine
import SoraSwap.CodeC10Word

/-! C10 instruction semantics for the six transfer helpers with
specialized guards, state reads or numeric conversion. The shared move
model supplies the symbolic cells, stack frame and fresh option memory.
Literal indices, instruction widths and offsets refer to C10. -/
namespace SoraSwap.CodeC10SpecialMachine
open CodeMoveMachine (Cell State Result nonzero store restored)
open CodeMoveSpec (Kind Flags)
open CodeC10Word (Inst decode)

/-- Two probes of the collateral map can receive different replies.
Keep the first contains check separate from the second read. -/
def lookup (c : Flags) (s : State) : Option State := do
  match s.reg 10 with
  | .lit 46 => return (s.record (.lookup 46)).reply (.blob 46)
  | .lit 40 => return (s.record (.lookup 40)).reply (.blob 40)
  | .path 24 =>
    let found := if s.prior then c.fetched else c.asset
    return ({s with prior := true}.record (.lookup 24)).reply (if found then .blob 24 else .raw 0)
  | .path 21 => return (s.record (.lookup 21)).reply (if c.vault then .blob 21 else .raw 0)
  | _ => none

def service (zeroSlot : Nat) (c : Flags) (s : State) (id : Nat) : Option State := do
  match id with
  | 0xe0 =>
    guard (s.reg 10 ≠ .missing)
    return s.record (.publish (s.reg 10))
  | 0x5f =>
    guard (s.reg 10 = .dst ∧ s.reg 11 = .src)
    return s.reply (.raw (!c.different).toNat)
  | 0x1014e =>
    guard (s.reg 10 = .quantity ∧ s.reg 11 = .lit zeroSlot)
    return s.reply (.raw c.positive.toNat)
  | 0x1010e =>
    guard (s.reg 10 = .whole ∧ s.reg 11 = .lit 0)
    return s.reply (.raw c.positive.toNat)
  | 0x1010f =>
    guard (s.reg 10 = .whole ∧ s.reg 11 = .lit 0 ∧ c.positive)
    return s.reply (.raw 1)
  | 0x10140 =>
    guard (s.reg 10 = .whole ∧ s.reg 11 = .raw 0 ∧ s.reg 12 = .raw 0 ∧
      s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 1)
    let value := if c.converted then Cell.converted else .raw 0
    return ((s.record .convert).reply value).put 11 (if c.converted then .raw 0 else .badStatus)
  | 0xf0 =>
    guard (s.reg 10 = .raw 16 ∧ !s.fresh)
    return ({s with fresh := true}.record .allocate).reply .scratch
  | 0x10035 =>
    guard (s.reg 10 = .lit 0 ∧ s.reg 11 = .stack 72 ∧ s.reg 12 = .raw 1 ∧ s.stack 72 = .market)
    return s.reply .index
  | 0x56 =>
    let .lit field := s.reg 10 | none
    guard ((field = 24 ∨ field = 21) ∧ s.reg 11 = .index)
    return s.reply (.path field)
  | 0x50 => lookup c s
  | 0x10036 =>
    let .blob field := s.reg 11 | none
    guard (field ∈ [24,46,40] ∧ s.reg 10 = .lit (field + 1))
    return s.reply (.tuple field)
  | 0x2c => return s.record (.transfer (s.packet (s.pc-1)))
  | _ => none

def load (k : Kind) (s : State) (ptr : Cell) (z : Nat) : Option Cell :=
  match ptr with
  | .tuple field =>
    if z = 8 then
      match field with
      | 24 => some .collateral
      | 46 => some .cover
      | 40 => some .options
      | _ => none
    else none
  | _ => CodeMoveMachine.read k s ptr z

def add (k : Kind) (v : Cell) (z : Int) : Option Cell := do
  if z < 0 then
    guard (v = .top ∧ z = -(CodeMoveImage.frame k : Int))
    return .stack 0
  guard (z < 128)
  CodeMoveMachine.add k v z.toNat

def relative (pc : Nat) (offset : Int) : Option Nat := do
  guard (0 ≤ pc + offset)
  return (pc + offset).toNat

def step (k : Kind) (zeroSlot count : Nat) (c : Flags) (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc + 1}
  match ← decode w with
  | .immediate 0x20 d x z => return t.put d (← add k (s.reg x) z)
  | .immediate 0x23 d x z =>
    let .raw a := s.reg x | none
    guard (z = 1)
    return t.put d (.raw (a ^^^ 1))
  | .three op d x y =>
    guard ((op = 0x0e ∨ op = 0x0f) ∧ s.reg y = .raw 0)
    let nz ← nonzero (s.reg x)
    return t.put d (.raw (if op = 0x0e then (!nz).toNat else nz.toNat))
  | .immediate 0x30 d x z =>
    guard (0 ≤ z)
    let v ← load k s (s.reg x) z.toNat
    guard (v ≠ .missing)
    return t.put d v
  | .store x base z =>
    guard (0 ≤ z)
    store k t (s.reg base) z.toNat (s.reg x)
  | .literal 0x34 d i => return t.put d (.lit i)
  | .literal 0x35 d i =>
    if i = count then return t.put d (.raw 1)
    guard (k = .perps ∧ i = 24)
    return t.put d (.raw k.error)
  | .branch op x y off =>
    guard (op = 0x40 ∨ op = 0x41)
    let .raw a := s.reg x | none
    let .raw b := s.reg y | none
    if (op == 0x40) == (a == b) then
      let target ← relative s.pc off
      return {s with pc := target}
    return t
  | .jal 0 off =>
    let target ← relative s.pc off
    return {s with pc := target}
  | .syscall id => service zeroSlot c t id
  | _ => none

def finish (s : State) (w : Nat) : Option Result := do
  if w = 0x48004000 then
    guard (restored s)
    return ⟨.returned,s.events.reverse⟩
  guard (w = 0x60000004)
  let .lit table := s.reg 10 | none
  let .raw id := s.reg 11 | none
  guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
  return ⟨.aborted table id,s.events.reverse⟩

end SoraSwap.CodeC10SpecialMachine
