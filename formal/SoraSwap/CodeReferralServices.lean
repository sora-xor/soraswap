/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeReferralMachine

def schema (i : Nat) : Option Nat :=
  (CodeReferralABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeReferralABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeReferralABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = none)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x1014e,.threshold,.lit 1 => return p != .init .zero
  | 0x1010f,.direct,.lit 25 => return p != .init .directLow
  | 0x1010d,.direct,.lit 26 => return p != .init .directHigh
  | 0x1010f,.upstream,.lit 25 => return p != .init .parentLow
  | 0x1010d,.upstream,.lit 26 => return p != .init .parentHigh
  | 0x1010a,.addI .direct .upstream,.lit 26 => return p != .init .total
  | 0x5f,.parent,.member => return p == .parent .same
  | 0x1014e,.qty,.lit 1 => return p != .accrue .zero
  | 0x1014a,.rounded .qty _,.qty => return p != .accrue (.bad p.mode)
  | 0x5f,.field (.lit 6),.authority => return p == .accrue (.self p.mode)
  | 0x1014e,.share ..,.lit 1 => return p.memberPay
  | 0x1014e,.rest ..,.lit 1 => return p.parentPay
  | 0x5f,.field (.key 20 _),.authority => return p != .claim .wrong
  | 0x1014e,.field (.key 17 _),.lit 1 => return p != .claim .zero
  | 0x1014f,.field (.key 17 _),.field (.lit 21) => return p != .claim .below
  | 0x5f,.authority,.field (.lit 6) => return p == .claim .self
  | _,_,_ => none

abbrev Host := Event → Option Bool

def answer (p : Path) : Host
  | .lookup k => some (p.present k)
  | .definition (.field (.lit 3)) => some (p != .accrue .missing)
  | .explicit (.field (.lit 3)) => some p.mode
  | .test op a b => comparison p op a b
  | _ => none

def service (host : Host) (s : State) (w : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  let op := w % 0x1000000
  match w with
  | 0x62010105 =>
    guard (noModes s)
    return s.reply (.addI a b)
  | 0x62010143 =>
    guard (noModes s)
    return s.reply (.addQ a b)
  | 0x62010001 =>
    guard (a = .raw 3)
    let found ← host (.definition b)
    let t := s.record (.definition b)
    if found then
      let mode ← host (.explicit b)
      return (t.record (.explicit b)).reply (.definition b true mode)
    return t.reply (.definition b false false)
  | 0x62010147 =>
    guard (b = .lit 5 ∧ s.reg 13 = .raw 2 ∧ s.reg 14 = .raw 0)
    return s.reply (.rounded a c)
  | 0x62010120 =>
    guard (b = .raw 0 ∧ noModes s)
    return s.reply (.decimal a)
  | 0x62010150 =>
    guard (c = .lit 13 ∧ s.reg 14 = .raw 2 ∧ s.reg 15 = .raw 0)
    return s.reply (.share a b (s.reg 13))
  | 0x62010144 =>
    guard (noModes s)
    return s.reply (.rest a b)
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
    let _ ← target a
    let found ← host (.lookup a)
    return (s.record (.lookup a)).reply (if found then .blob a else .raw 0)
  | 0x62010035 =>
    let .lit t := a | none
    let .ptr base := b | none
    guard (c = .raw 1 ∧ s.mem base ≠ .missing ∧ writable s base)
    return s.reply (.encoded t (s.mem base))
  | 0x62010036 =>
    let .blob k := b | none
    let i ← target k
    let t ← schema i
    guard (a = .lit t)
    return s.reply (.tuple k)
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

end SoraSwap.CodeReferralMachine
