/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeCoverMachine

def schema (i : Nat) : Option Nat :=
  (CodeCoverABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeCoverABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeCoverABI.fields.find? (fun a => a.index == i) | none
    guard f.key.isNone
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

abbrev Host := Event → Option Bool

def testReply (p : Path) (pc : Nat) : Option Bool :=
  match p,pc with
  | .ownerCheck b,19 | .move b,2019 | .fund b,1263 => some b
  | .opening a,5544 => some (a != .withdrawal)
  | .opening a,5560 => some (a != .safeMode)
  | .opening a,5582 => some (a != .backlog)
  | .opening a,5599 => some (a != .unconfigured)
  | .opening a,5615 => some (a != .stale)
  | .opening a,5625 => some (a != .negative)
  | .opening a,6588 => some (a != .reversed)
  | .opening a,5666 => some (a != .width)
  | .opening a,5682 => some (a != .payout)
  | .pricing _ a,5731 => some (a != .precision)
  | .pricing _ a,5741 => some (a != .notional)
  | .pricing _ a,5757 => some (a != .short)
  | .pricing _ a,6601 => some (a != .long)
  | .pricing _ a,5776 => some (a != .duration)
  | .pricing _ a,6606 => some (a != .late)
  | .pricing _ a,5795 => some (a != .few)
  | .pricing _ a,6611 => some (a != .many)
  | .pricing _ a,5849 => some (a != .premium)
  | .pricing _ a,5865 => some (a != .limit)
  | .pricing _ a,5890 => some (a != .uncovered)
  | .pricing _ a,5928 => some (a != .insufficient)
  | .close a,202 => some (a != .reserve)
  | .close a,263 => some (a != .zero)
  | .close a,452 => some (a != .high)
  | .close a,488 => some (a != .corrupt)
  | .close a,280 => some (a != .last)
  | .pay a,2570 => some (a != .status)
  | .pay a,2611 => some (a != .paid)
  | .pay a,2652 => some (a != .zero)
  | .route a,6823 => some (a != .owner)
  | .route a,6865 => some (a != .status)
  | .route a,6912 => some (a != .cash)
  | .push a,4320 => some (a != .status)
  | .push a,4372 => some (a != .delay)
  | .withdraw a,7203 => some (a != .zero)
  | .withdraw a,7231 => some (a != .cash)
  | .pricing ..,i => if i ∈ [5544,5560,5582,5599,5615,5625,6588,5666,5682] then some true else none
  | _,_ => none

def answer (p : Path) : Host
  | .lookup k => some (p.present k)
  | .definition _ => match p with
    | .opening .missing => some false
    | .pricing .. => some true
    | _ => none
  | .explicit _ => match p with
    | .pricing b _ => some b
    | _ => none
  | .test pc .. => testReply p pc
  | _ => none

def service (host : Host) (s : State) (w : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  let op := w % 0x1000000
  match w with
  | 0x62010021 => return s.reply .blockNumber
  | 0x62010101 =>
    guard (a = .blockNumber)
    return s.reply .height
  | 0x62010105 | 0x62010106 | 0x62010143 | 0x62010144
  | 0x62010123 | 0x62010124 =>
    guard (noModes s)
    return s.reply (.binary op a b)
  | 0x62010120 | 0x62010142 =>
    guard (b = .raw 0 ∧ noModes s)
    return s.reply (.unary op a)
  | 0x62010147 =>
    guard (s.reg 14 = .raw 0)
    return s.reply (.div op a b c (s.reg 13))
  | 0x600000f9 =>
    return (s.record (.cash a b)).reply (.cash a b)
  | 0x62010001 =>
    guard (a = .raw 3)
    let found ← host (.definition b)
    let t := s.record (.definition b)
    if found then
      let mode ← host (.explicit b)
      return (t.record (.explicit b)).reply (.definition b true mode)
    return t.reply (.definition b false false)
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
  | 0x6000005f | 0x6201014e | 0x6201014f | 0x6201014a
  | 0x6201010a | 0x6201010b | 0x6201010c | 0x6201010d | 0x6201010f
  | 0x6201012b | 0x6201012c =>
    let e := Event.test (s.pc-1) op a b
    let verdict ← host e
    return (s.record e).reply (.raw verdict.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeCoverMachine
