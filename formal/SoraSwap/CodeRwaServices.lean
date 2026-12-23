/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeRwaMachine

def schema (i : Nat) : Option Nat :=
  (CodeRwaABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeRwaABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,.authority,.field 2 =>
    return p != .report .controller && p != .window .controller && p != .settle .controller
  | 0x5f,.authority,.field 13 => return p != .cancel .owner
  | 0x1012b,.price,.lit 22 => return p != .issue .price && p != .report .price
  | 0x1014e,.total,.lit 23 => return p != .issue .supply
  | 0x1010f,.status,.lit 12 => return p != .report .low
  | 0x1010d,.status,.lit 19 => return p != .report .high
  | 0x1010f,.period,.lit 12 => return p != .window .low
  | 0x1010d,.period,.lit 47 => return p != .window .high
  | 0x1014f,.total,.field 18 => return p != .report .short
  | 0x1010a,.field 29,.lit 12 => return p != .request .inactive
  | 0x1014e,.qty,.lit 23 => return p != .request .zero
  | 0x1014d,.field 18,.field 28 => return p != .request .depleted
  | 0x1014d,.qty,.calc 0x10144 (.field 28) (.field 18) => return p != .request .short
  | 0x1014e,.payout precision,.lit 23 =>
    guard (precision = if p.scale then .scale else .lit 45)
    return p != .request (.dust p.scale)
  | 0x1010a,.field 10,.lit 12 => return p != .settle .closed && p != .cancel .closed
  | 0x1010d,.slot,.field 34 => return p != .settle .expired
  | 0x1014f,.field 28,.field 18 => return p != .settle .depleted
  | 0x1014f,.field 18,.field 16 => return p != .settle .short && p != .cancel .short
  | _,_,_ => none

def service (p : Path) (s : State) (w : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  let op := w % 0x1000000
  match w with
  | 0x600000a4 => return s.reply .authority
  | 0x62010027 => return s.reply .subject
  | 0x600000e0 =>
    guard (a ≠ .missing)
    return s.record (.publish a)
  | 0x600000f0 =>
    guard (a = .raw 16)
    return {s.reply (.ptr s.next) with next := s.next+16}
  | 0x60000056 =>
    let .lit i := a | none
    return s.reply (.key i b)
  | 0x60000050 =>
    let i ← target a
    return (s.record (.lookup a)).reply (if p.present i then .blob i else .raw 0)
  | 0x62010035 =>
    let .lit t := a | none
    let .ptr base := b | none
    guard (c = .raw 1 ∧ s.mem base ≠ .missing ∧ writable s base)
    return s.reply (.encoded t (s.mem base))
  | 0x62010036 =>
    let .blob i := b | none
    let t ← schema i
    guard (a = .lit t)
    return s.reply (.tuple i)
  | 0x60000051 =>
    let i ← target a
    let .encoded t _ := b | none
    guard (schema i = some t)
    return (s.record (.write a b)).reply .missing
  | 0x62010021 => return s.reply .height
  | 0x62010101 =>
    guard (a = .height)
    return s.reply .slot
  | 0x62010001 =>
    guard (a = .raw 3 ∧ b = .field 25)
    return (s.record (.definition b)).reply .definition
  | 0x62010150 =>
    guard (a = .qty ∧ b = .field 26 ∧ c = .lit 43 ∧
           s.reg 14 = .raw 2 ∧ s.reg 15 = .raw 0)
    return s.reply (.payout (s.reg 13))
  | 0x62010105 | 0x62010143 | 0x62010144 =>
    guard (noModes s ∧ a ≠ .missing ∧ b ≠ .missing)
    return s.reply (.calc op a b)
  | 0x6000005f | 0x6201010a | 0x6201010f | 0x6201012b | 0x6201010d | 0x6201014d | 0x6201014e | 0x6201014f =>
    let answer ← comparison p op a b
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeRwaMachine
