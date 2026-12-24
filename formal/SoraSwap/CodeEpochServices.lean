/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochMachine
import SoraSwap.CodeEpochABI

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeEpochMachine

def schema (i : Nat) : Option Nat :=
  (CodeEpochABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeEpochABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeEpochABI.fields.find? (fun a => a.index == i) | none
    guard f.key.isNone
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

abbrev Host := Event → Option Bool

def staged (s : State) (key : Cell) :=
  s.events.any fun e => match e with
    | .write k _ => k == key
    | _ => false

def service (host : Host) (s : State) (op : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  match op with
  | 0x10021 => return s.reply .blockNumber
  | 0x10101 =>
    guard (a = .blockNumber)
    return s.reply .height
  | 0x10105 | 0x10106 | 0x10143 | 0x10144
  | 0x10107 | 0x10108 | 0x10109 | 0x10125 =>
    guard (noModes s)
    return s.reply (.binary op a b)
  | 0x10120 | 0x10142 =>
    guard (b = .raw 0 ∧ noModes s)
    return s.reply (.unary op a)
  | 0x10147 =>
    guard (s.reg 14 = .raw 0)
    return s.reply (.div op a b c (s.reg 13))
  | 0x10150 =>
    guard (s.reg 15 = .raw 0)
    return s.reply (.mulDiv op a b c (s.reg 13) (s.reg 14))
  | 0x10001 =>
    guard (a = .raw 3)
    let found ← host (.definition b)
    let t := s.record (.definition b)
    if found then
      let mode ← host (.explicit b)
      return (t.record (.explicit b)).reply (.definition b true mode)
    return t.reply (.definition b false false)
  | 0xa4 => return s.reply .authority
  | 0xe0 =>
    guard (a ≠ .missing)
    return s.record (.publish a)
  | 0xf0 =>
    guard (a = .raw 16)
    return {s.reply (.ptr s.next) with next := s.next+16}
  | 0x56 =>
    let .lit i := a | none
    return s.reply (.key i b)
  | 0x50 =>
    let _ ← target a
    let found ← host (.lookup a)
    return (s.record (.lookup a)).reply (if found || staged s a then .blob a else .raw 0)
  | 0x10035 =>
    let .lit t := a | none
    let .ptr base := b | none
    guard (c = .raw 1 ∧ s.mem base ≠ .missing ∧ writable s base)
    return s.reply (.encoded t (s.mem base))
  | 0x10036 =>
    let .blob k := b | none
    let i ← target k
    let t ← schema i
    guard (a = .lit t)
    return s.reply (.tuple k)
  | 0x51 =>
    let i ← target a
    let .encoded t _ := b | none
    guard (schema i = some t)
    return (s.record (.write a b)).reply .missing
  | 0x5f | 0x1014e | 0x1014f | 0x1014a
  | 0x1010a | 0x1010e | 0x1010f | 0x1010b | 0x1010c
  | 0x1010d | 0x1014c | 0x1014d =>
    let e := Event.test (s.pc-1) op a b
    let verdict ← host e
    return (s.record e).reply (.raw verdict.toNat)
  | 0x2c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | 0x42 => return (s.record (.trigger (s.pc-1) a b)).reply .missing
  | _ => none

end SoraSwap.CodeEpochMachine
