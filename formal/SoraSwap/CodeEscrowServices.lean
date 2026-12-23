/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeEscrowMachine

def schema (i : Nat) : Option Nat :=
  (CodeEscrowABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeEscrowABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeEscrowABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = none)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x1014e,.qty,.lit 25 => return p != .create .zero
  | 0x1010a,.expiry,.lit 13 => return !p.timed
  | 0x1010f,.expiry,.slot => return p != .create .expired
  | 0x1010e,.code,.lit 13 => return p != .create (.invalid p.timed)
  | 0x1010a,.field 7,.lit 9 =>
    return p != .take false .closed && p != .take true .closed &&
      p != .cancel .closed && p != .refund .closed
  | 0x1010a,.field 11,.code => return p != .take false .mismatch
  | 0x1010a,.field 11,.eventCode => return p != .take true .mismatch
  | 0x1010e,.field 12,.lit 13 => return p.timed
  | 0x1010d,.slot,.field 12 => return p != .take false .expired && p != .take true .expired
  | 0x1010e,.slot,.field 12 => return p != .refund .live
  | 0x5f,.authority,.field 14 => return p != .wrong p.timed
  | 0x5f,.authority,.field 26 => return p != .cancel .wrong
  | 0x1014e,.field 16,.lit 25 => return p.leg != .zero
  | 0x5f,.field 22,.authority | 0x5f,.field 26,.field 22 | 0x5f,.field 14,.field 22 =>
    return p.leg == .self
  | _,_,_ => none

abbrev Host := Event → Option Bool

def answer (p : Path) : Host
  | .lookup key => (target key).map p.present
  | .event i => some (p.event i)
  | .test op a b => comparison p op a b
  | _ => none

def service (host : Host) (s : State) (w : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  let op := w % 0x1000000
  match w with
  | 0x62010021 => return s.reply .height
  | 0x62010101 =>
    guard (a = .height)
    return s.reply .slot
  | 0x600000f1 =>
    guard (a = .lit 31)
    return s.reply .json
  | 0x6000007a | 0x62010160 =>
    let i := if op = 0x7a then 32 else 33
    guard (a = .json ∧ b = .lit i)
    let found ← host (.event i)
    return (s.record (.event i)).reply (.option i found)
  | 0x600000a4 => return s.reply .authority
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
    let found ← host (.lookup a)
    return (s.record (.lookup a)).reply (if found then .blob i else .raw 0)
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
  | 0x62010105 =>
    guard (noModes s ∧ a ≠ .missing ∧ b ≠ .missing)
    return s.reply (.calc op a b)
  | 0x6000005f | 0x6201010a | 0x6201010f | 0x6201010d | 0x6201010e | 0x6201014e =>
    let answer ← host (.test op a b)
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeEscrowMachine
