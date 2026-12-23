/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeFarmMachine

def schema (i : Nat) : Option Nat :=
  (CodeFarmABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeFarmABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeFarmABI.fields.find? (fun a => a.index == i) | none
    guard f.key.isNone
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

abbrev Host := Event → Option Bool

def testReply (p : Path) (pc : Nat) : Option Bool :=
  match p,pc with
  | .owner b,583 => b
  | .move b,1618 => some b.isSome
  | .move b,1626 => b
  | .fund b,1181 => some b
  | .stake b,1806 | .unstake b,2496 => some b.isSome
  | .unstake b,2549 => b
  | .claim b,879 => b.map Prod.snd
  | .carry b,629 => some b.isNone
  | .carry b,650 => b.map (!·)
  | .advance a,2138 => some (a != .rewind)
  | .advance a,2148 => some (a == .same)
  | .advance a,2173 => some (a != .empty)
  | .advance a,2443 => some (a != .idle)
  | .advance a,2454 => some (a != .unfunded)
  | .advance (.emit cap _),2240 => some cap
  | .advance (.emit _ b),2252 => some b
  | .accrue _ a,124 | .accrue _ a,416 => some (a != .empty)
  | .accrue _ (.fractional b ..),374 => some b
  | .accrue _ (.fractional ..),383 => some true
  | .accrue _ (.simple _),374 | .accrue _ (.simple _),383 => some false
  | .accrue _ (.simple b),506 => some b
  | .accrue _ (.fractional _ b _),166 => some b
  | .accrue _ (.fractional _ _ b),255 => some b
  | _,_ => none

def answer (p : Path) : Host
  | .lookup k => some (p.present k)
  | .definition _ => match p with
    | .claim b => some b.isSome
    | _ => none
  | .explicit _ => match p with
    | .claim b => b.map Prod.fst
    | _ => none
  | .convert _ => match p with
    | .checked b => some b
    | _ => none
  | .test pc .. => testReply p pc
  | _ => none

/-- Compare the common position-key form without reducing equality of the
entire recursive expression each time a freshly staged row is read. -/
def sameKey (a b : Cell) : Bool :=
  match a,b with
  | .key i (.encoded 0 .id),.key j (.encoded 0 .id) => i == j
  | .lit i,.lit j => i == j
  | _,_ => a == b

theorem sameKey_iff (a b : Cell) : sameKey a b = true ↔ a = b := by
  unfold sameKey
  split <;> simp

def staged (s : State) (key : Cell) :=
  s.events.any fun e => match e with
    | .write k _ => sameKey k key
    | _ => false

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
  | 0x62010122 | 0x62010123 | 0x62010124 =>
    guard (noModes s)
    return s.reply (.binary op a b)
  | 0x62010120 | 0x6201012d | 0x62010142 =>
    guard (b = .raw 0 ∧ noModes s)
    return s.reply (.unary op a)
  | 0x62010126 | 0x62010147 =>
    guard (s.reg 14 = .raw 0)
    return s.reply (.div op a b c (s.reg 13))
  | 0x62010130 | 0x62010150 =>
    guard (s.reg 15 = .raw 0)
    return s.reply (.mulDiv op a b c (s.reg 13) (s.reg 14))
  | 0x62010141 =>
    guard (b = .raw 0 ∧ c = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 1)
    let ok ← host (.convert a)
    return ((s.record (.convert a)).reply (if ok then .converted else .missing)).put 11 (.raw (!ok).toNat)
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
    return (s.record (.lookup a)).reply (if found || staged s a then .blob a else .raw 0)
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
  | 0x6201010a | 0x6201010e | 0x6201010f | 0x62010127 | 0x6201012b =>
    let e := Event.test (s.pc-1) op a b
    let verdict ← host e
    return (s.record e).reply (.raw verdict.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeFarmMachine
