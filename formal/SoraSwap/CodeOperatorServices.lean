/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeOperatorMachine

def schema (i : Nat) : Option Nat :=
  (CodeOperatorABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeOperatorABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .key 34 (.lit 33) => return 34
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x1014e,.minimum,.lit 1 => return p != .register .zero
  | 0x1014e,.qty,.lit 1 =>
    return p != .accrue .zero && p != .bond .zero && p != .request .zero
  | 0x1014e,.field (.key 9 _),.lit 1 => return p != .claim .zero
  | 0x1014e,.field (.key 29 _),.lit 1 => return p != .withdraw (.zero true)
  | 0x1014e,.lit 1,.lit 1 => return false
  | 0x5f,.authority,.field (.key 12 _) => return !p.wrong
  | 0x5f,_,_ => return p.self
  | 0x1014f,.addQ ..,.field (.key 16 _) => return p != .bond .small
  | 0x1014f,.field (.key 15 _),.field (.key 16 _) => return p != .heartbeat .small
  | 0x1012c,.field (.key 20 _),.lit 22 => return p != .bond .sick
  | 0x1010a,.field (.key 17 _),.lit 18 => return p != .claim .jailed
  | 0x1010e,.slot,.field (.key 25 _) => return p != .heartbeat .stale
  | 0x1010d,.slot,.now => return p != .heartbeat .future
  | 0x1012c,.health,.lit 23 => return p != .heartbeat .low
  | 0x1012a,.health,.lit 26 => return p != .heartbeat .high
  | 0x10129,.health,.lit 22 => return p == .heartbeat .jailed
  | 0x1014d,.qty,.field (.key 15 _) => return p != .request .short
  | 0x1014a,.rounded .qty _,.qty => return p != .request (.bad p.mode)
  | 0x1014c,.subQ ..,.field (.key 16 _) => return p.jail
  | 0x1010f,.delay,.lit 24 => return p != .delay .low
  | 0x1010d,.delay,.lit 35 => return p != .delay .high
  | 0x1010f,.now,.field (.key 31 _) => return p != .withdraw .early
  | _,_,_ => none

abbrev Host := Event → Option Bool

def answer (p : Path) : Host
  | .lookup k => some (p.present k)
  | .definition (.field (.key 13 _)) => some (p != .request .missing)
  | .explicit (.field (.key 13 _)) => some p.mode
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
    guard (b = .lit 28 ∧ s.reg 13 = .raw 2 ∧ s.reg 14 = .raw 0)
    return s.reply (.rounded a c)
  | 0x62010144 =>
    guard (noModes s)
    return s.reply (.subQ a b)
  | 0x62010021 => return s.reply .height
  | 0x62010101 =>
    guard (a = .height)
    return s.reply .now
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
  | 0x6000005f | 0x6201010a | 0x6201010f | 0x6201010d | 0x6201014a | 0x6201014f | 0x6201014e
  | 0x6201014c | 0x6201014d | 0x62010129 | 0x6201012a | 0x6201012c | 0x6201010e =>
    let answer ← host (.test op a b)
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeOperatorMachine
