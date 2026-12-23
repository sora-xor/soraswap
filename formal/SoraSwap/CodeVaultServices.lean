/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeVaultMachine

def schema (i : Nat) : Option Nat :=
  (CodeVaultABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .lit 35 => return 35
  | .key i (.encoded t _) =>
    let some f := CodeVaultABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,.field 18,.authority => return p == .self
  | 0x5f,.authority,.field 7 => return p != .wrongOwner
  | 0x1014e,.qty,.lit 24 => return p != .zero false && p != .zero true
  | 0x1014f,.field 34,.qty => return p != .insufficient
  | 0x1014a,.rounded argument,.qty =>
    guard (argument = if p.scale then .scale else .lit 46)
    return p != .badPrecision p.scale
  | 0x1010a,.field 9,.lit 11 => return !p.ready && p != .closed
  | 0x1010a,.field 9,.lit 23 => return p.ready
  | 0x1010a,.field 40,.lit 22 => return p == .request p.scale .sync
  | 0x1010f,.slot,.field 12 => return p != .early
  | _,_,_ => none

def service (p : Path) (s : State) (w : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  let op := w % 0x1000000
  match w with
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
    guard (a = .raw 3 ∧ b = .field 16)
    return (s.record (.definition b)).reply .definition
  | 0x62010147 =>
    guard (a = .qty ∧ b = .lit 45 ∧ s.reg 13 = .raw 2 ∧ s.reg 14 = .raw 0)
    return s.reply (.rounded c)
  | 0x62010105 | 0x62010143 | 0x62010144 =>
    guard (noModes s ∧ a ≠ .missing ∧ b ≠ .missing)
    return s.reply (.calc op a b)
  | 0x6000005f | 0x6201010a | 0x6201010f | 0x6201014a | 0x6201014e | 0x6201014f =>
    let answer ← comparison p op a b
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | 0x60000022 | 0x60000023 =>
    return (s.record (.payment (s.pc-1) op [a,b,c])).reply .missing
  | _ => none

end SoraSwap.CodeVaultMachine
