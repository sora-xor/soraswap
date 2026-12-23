/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeMachine

/-! Service semantics for successful host operations. A proposed payment
is a packet, still subject to ledger admission. Arithmetic stays symbolic. -/
namespace SoraSwap.CodeBridgeMachine

def schema (i : Nat) : Option Nat :=
  (CodeBridgeABI.fields.find? (fun a => a.index == i)).map (·.schema)

def target (k : Cell) : Option Nat := do
  match k with
  | .key i (.encoded t _) =>
    let some f := CodeBridgeABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = some t)
    return i
  | .lit i =>
    let some f := CodeBridgeABI.fields.find? (fun a => a.index == i) | none
    guard (f.key = none)
    return i
  | _ => none

def noModes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (noModes s) := by unfold noModes; infer_instance

def comparison (p : Path) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x1010a,.field 44,.lit 16 => return p != .register .disabled
  | 0x1010f,.domain,.lit 6 => return p != .register .domain
  | 0x1010f,.decimals,.lit 6 => return p != .register .low
  | 0x1010d,.decimals,.lit 56 => return p != .register .high
  | 0x5f,.field 37,.authority => return p == .register .treasury
  | 0x1014e,.field 46,.lit 36 => return p != .register .free
  | 0x5f,.authority,.field 18 => return p != .unauthorized
  | 0x1010a,.field 17,.lit 16 =>
    return p != .denied true (.disabled true) && p != .denied false (.disabled true)
  | 0x1010a,.lit 6,.lit 16 => return false
  | 0x1010a,.field 32,.lit 6 => return p != .denied true .paused && p != .denied false .paused
  | 0x1010a,.lit 6,.lit 6 => return true
  | 0x1014e,.qty,.lit 36 => return p != .lock p.paused .zero && p != .finalize p.paused .zero
  | 0x1010a,.field 40,.lit 6 => return p != .finalize p.paused .used
  | 0x1010a,.field 33,.lit 6 =>
    return p != .lock p.paused (.burned p.nonce) && p != .finalize p.paused (.minted p.seen)
  | 0x1014d,.qty,.field 34 => return p != .finalize p.paused (.short p.seen p.home true)
  | 0x1014d,.qty,.lit 36 => return false
  | 0x5f,.field 59,.recipient | 0x5f,.recipient,.field 59 =>
    return p == .finalize p.paused (.vault p.seen p.home)
  | 0x5f,.field 59,.authority => return p == .lock p.paused (.self p.nonce p.home)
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
  | 0x62010105 | 0x62010143 | 0x62010144 =>
    guard (noModes s ∧ a ≠ .missing ∧ b ≠ .missing)
    return s.reply (.calc op a b)
  | 0x6000005f | 0x6201010a | 0x6201010f | 0x6201010d | 0x6201014d | 0x6201014e =>
    let answer ← comparison p op a b
    return (s.record (.test op a b)).reply (.raw answer.toNat)
  | 0x60000022 | 0x60000023 =>
    return (s.record (.payment (s.pc-1) op [a,b,c])).reply .missing
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | _ => none

end SoraSwap.CodeBridgeMachine
