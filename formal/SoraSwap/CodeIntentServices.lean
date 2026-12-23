/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeIntentMachine

def schema (i : Nat) : Option Nat :=
  (CodeIntentABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeIntentABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeIntentABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = none)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,.treasury,.vault => return p == .init true
  | 0x5f,.output,.input => return p == .create .same
  | 0x1014e,.qty,.lit 20 => return p != .create .zero
  | 0x1014e,.minimum,.lit 20 => return p != .create .small
  | 0x1010f,.bps,.lit 19 => return p != .create .negative
  | 0x1010d,.bps,.lit 47 => return p != .create .excessive
  | 0x1010f,.deadline,.slot => return p != .create .late
  | 0x1010f,.nonce,.lit 19 => return p != .create .nonce
  | 0x1014a,.rounded .qty _,.qty => return p != .create (.bad p.first)
  | 0x5f,.field 15,.authority =>
    return p == .create (.deposit p.first true) || p == .fill .self
  | 0x5f,.authority,.field 10 => return p != .cancel .wrong
  | 0x1010a,.field 9,.lit 12 => return p != .cancel .closed && p != .fill .closed
  | 0x1014e,.field 5,.lit 20 => return p.last != .zero
  | 0x5f,.authority,.field 15 => return p == .cancel (.transfer .self)
  | 0x1014f,.amountOut,.field 6 => return p != .fill .low
  | 0x1010d,.slot,.field 8 => return p != .fill .late
  | 0x1014a,.rounded (.field 5) _,.field 5 => return p != .fill (.bad p.first)
  | 0x1014a,.rounded .amountOut _,.amountOut => return p != .fill (.badOutput p.first p.second)
  | 0x5f,.field 10,.authority => return p.delivery == .same
  | 0x1014e,.amountOut,.lit 20 => return p.delivery != .zero
  | 0x1014e,.net ..,.lit 20 => return p.net
  | 0x1014e,.fee ..,.lit 20 => return p.last != .zero
  | 0x5f,.field 35,.field 15 => return p.last == .self
  | _,_,_ => none

abbrev Host := Event → Option Bool

def answer (p : Path) : Host
  | .lookup key => (target key).map p.present
  | .definition .input => some (p != .create .missing)
  | .definition (.field 2) => some (p != .fill .missing)
  | .definition (.field 4) => some (p != .fill (.missingOutput p.first))
  | .explicit .input | .explicit (.field 2) => some p.first
  | .explicit (.field 4) => some p.second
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
  | 0x62010001 =>
    guard (a = .raw 3)
    let found ← host (.definition b)
    let t := s.record (.definition b)
    if found then
      let mode ← host (.explicit b)
      return (t.record (.explicit b)).reply (.definition b true mode)
    return t.reply (.definition b false false)
  | 0x62010147 =>
    guard (b = .lit 21 ∧ s.reg 13 = .raw 2 ∧ s.reg 14 = .raw 0)
    return s.reply (.rounded a c)
  | 0x62010120 =>
    guard (b = .raw 0 ∧ noModes s)
    return s.reply (.decimal a)
  | 0x62010150 =>
    guard (c = .lit 34 ∧ s.reg 14 = .raw 2 ∧ s.reg 15 = .raw 0)
    return s.reply (.fee a b (s.reg 13))
  | 0x62010144 =>
    guard (noModes s)
    return s.reply (.net a b)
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
  | 0x6000005f | 0x6201010a | 0x6201010f | 0x6201010d | 0x6201014a | 0x6201014f | 0x6201014e =>
    let answer ← host (.test op a b)
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeIntentMachine
