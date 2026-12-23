/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeMarginMachine

def schema (i : Nat) : Option Nat :=
  (CodeMarginABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeMarginABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,.authority,.field (.key 1 _) =>
    return p != .deposit .wrong && p != .withdraw .wrong && p != .approve .wrong
  | 0x5f,.authority,.field (.key 20 _) =>
    return p != .configure .wrong && p != .lock .wrong && p != .release .wrong
  | 0x5f,.market,.field (.key 15 _) =>
    return p != .deposit .other && p != .approve .other && p != .lock .other && p != .release .other
  | 0x5f,.field (.key 23 _),.authority =>
    return p == .deposit (.self true) || p == .deposit (.self false)
  | 0x1012b,.weight,.lit 41 => return p != .register .lowWeight
  | 0x1012a,.weight,.lit 13 => return p != .register .highWeight
  | 0x1012b,.threshold,.lit 41 => return p != .register .lowThreshold
  | 0x1012a,.threshold,.lit 13 => return p != .register .highThreshold
  | 0x1012c,.penalty,.lit 41 => return p != .configure .low
  | 0x1012a,.penalty,.lit 45 => return p != .configure .high
  | 0x1014e,.qty,.lit 12 =>
    return p != .deposit .zero && p != .withdraw .zero && p != .lock .zero && p != .release .zero
  | 0x1014f,.field (.key 3 _),.qty => return p != .withdraw .short
  | 0x1014f,.qty,.field (.key 5 _) => return p != .approve .short
  | 0x1014f,.field (.key 5 _),.qty => return p != .release .short
  | 0x1014d,.addQ ..,_ => return p != .lock (.denied false) && p != .lock (.denied true)
  | 0x1014a,.field (.key 5 _),.lit 12 => return p.mode == .zero
  | 0x10128,.mulDiv ..,.mulDiv .. => return p.mode == .shifted
  | 0x1012c,.field (.key 6 _),.field (.key 32 _) =>
    let .withdraw (.checked _ safe) := p | none
    return safe
  | 0x10129,.field (.key 6 _),.field (.key 32 _) => return p != .liquidate .healthy
  | 0x1014e,.seize ..,.field (.key 3 _) =>
    let .liquidate (.settled _ _ cap _) := p | none
    return cap
  | 0x1014e,_,.lit 12 =>
    let .liquidate (.settled _ _ _ positive) := p | none
    return positive
  | _,_,_ => none

abbrev Host := Event → Option Bool

def answer (p : Path) : Host
  | .lookup k => some (p.present k)
  | .definition (.field (.key 33 _)) => some (p != .liquidate .missing)
  | .explicit (.field (.key 33 _)) =>
    match p with
    | .liquidate (.settled e ..) => some e
    | _ => none
  | .test op a b => comparison p op a b
  | _ => none

/-- Compare the common account-key form without reducing equality of the
entire recursive expression each time a freshly staged row is read. -/
def sameKey (a b : Cell) : Bool :=
  match a,b with
  | .key i (.encoded 0 .id),.key j (.encoded 0 .id) => i == j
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
  | 0x62010122 =>
    guard (noModes s)
    return s.reply (.sum a b)
  | 0x62010124 =>
    guard (noModes s)
    return s.reply (.product a b)
  | 0x62010142 =>
    guard (b = .raw 0 ∧ noModes s)
    return s.reply (.decimal a)
  | 0x62010130 | 0x62010150 =>
    guard (s.reg 15 = .raw 0)
    if w = 0x62010130 then return s.reply (.mulDiv a b c (s.reg 13) (s.reg 14))
    return s.reply (.seize a b c (s.reg 13) (s.reg 14))
  | 0x62010144 =>
    guard (noModes s)
    return s.reply (.subQ a b)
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
  | 0x6000005f | 0x6201014d | 0x6201014e | 0x6201014f | 0x6201014a
  | 0x62010128 | 0x62010129 | 0x6201012a | 0x6201012b | 0x6201012c =>
    let answer ← host (.test op a b)
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeMarginMachine
