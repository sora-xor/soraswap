/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedMachine

/-! Typed host operations for the executor. Nested calls record the
exact receiver, binding, arguments and return slot, leaving successful
return values symbolic until composition. -/
namespace SoraSwap.CodeSeedMachine

def schema (i : Nat) : Option Nat :=
  if i = 4 then some 5 else (CodeSeedABI.fields.find? (fun a => a.index == i)).map (·.schema)

abbrev Host := Event → Option Bool

def answer (p : Path) : Host
  | .readName .. => match p with
    | .permission b _ => some b.isSome
    | _ => none
  | .test pc .. =>
    match p,pc with
    | .ownerCheck b,19 => some b
    | .move b,480 => some b.isSome
    | .move b,526 => b
    | .permission b _,846 => some (b.getD false)
    | .pause a,918 => some (a == .resume)
    | .pause a,974 => some (a != .invalid)
    | .pause a,931 => some (a != .resume)
    | .pause a,947 => some (a == .owner)
    | .pause a,990 => some (a == .guardian)
    | .initSeed a,156 => some (a == .assets)
    | .initSeed a,174 => some (a == .subjectOwner)
    | .initSeed a,347 => some (a == .factoryOwner)
    | .initSeed a,357 => some (a == .factorySubject)
    | .initSeed a,369 => some (a == .guardianOwner)
    | .initSeed a,379 => some (a == .guardianSubject)
    | .initSeed a,389 => some (a == .guardianFactory)
    | .seed a,569 => some (a != .paused)
    | .seed a,591 => some (a != .authority)
    | .seed a,602 => some (a != .base)
    | .seed a,806 => some (a != .quote)
    | .seed a,689 => some (a != .shares)
    | _,_ => none
  | _ => none

def enabled : Path → Bool
  | .permission _ b => b
  | _ => false

def nested (s : State) : Option State := do
  let .ptr base := s.reg 31 | none
  let .ptr dest := s.reg 14 | none
  let .raw count := s.reg 13 | none
  guard (s.reg 15 = .raw 1 ∧ dest % 8 = 0 ∧ 64 ≤ base ∧ base ≤ dest ∧ dest + 8 ≤ 512)
  let args ← if count = 0 then do
      guard (s.reg 12 = .raw 0)
      pure []
    else do
      guard (count = 2)
      let .ptr start := s.reg 12 | none
      guard (832 ≤ start ∧ start + 16 ≤ s.next)
      pure [← read s (.ptr start) 0,← read s (.ptr start) 8]
  let e := Event.nested (s.pc-1) (s.reg 10) (s.reg 11) args (dest-base)
  store ((s.record e).reply .missing) (.ptr dest) 0 (.out (s.pc-1))

def service (host : Host) (s : State) (w : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  let c := s.reg 12
  let op := w % 0x1000000
  match w with
  | 0x62010027 => return s.reply .subject
  | 0x62010021 => return s.reply .blockNumber
  | 0x62010101 =>
    guard (a = .blockNumber)
    return s.reply .height
  | 0x62010105 | 0x62010143 =>
    guard (c = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0)
    return s.reply (.binary op a b)
  | 0x600000a4 => return s.reply .authority
  | 0x600000e0 =>
    guard (a ≠ .missing)
    return s.record (.publish a)
  | 0x600000f0 =>
    guard (a = .raw 16)
    return {s.reply (.ptr s.next) with next := s.next+16}
  | 0x60000050 =>
    let .lit key := a | none
    let _ ← schema key
    return (s.record (.lookup key)).reply (.blob key)
  | 0x62010035 =>
    let .lit t := a | none
    let .ptr base := b | none
    guard (c = .raw 1 ∧ s.mem base ≠ .missing ∧ writable s base)
    return s.reply (.encoded t (s.mem base))
  | 0x62010036 =>
    let .blob k := b | none
    let t ← schema k
    guard (a = .lit t)
    return s.reply (.tuple k)
  | 0x60000051 =>
    let .lit key := a | none
    let .encoded t _ := b | none
    guard (schema key = some t)
    return (s.record (.write key b)).reply .missing
  | 0x6000005f | 0x6201014e | 0x6201010a =>
    let e := Event.test (s.pc-1) op a b
    let verdict ← host e
    return (s.record e).reply (.raw verdict.toNat)
  | 0x6000007a =>
    let e := Event.readName a b
    let found ← host e
    return (s.record e).reply (.jsonResult found)
  | 0x6000002c =>
    return (s.record (.payment (s.pc-1) op [a,b,c,s.reg 13,s.reg 14])).reply .missing
  | 0x60000034 | 0x60000035 =>
    return (s.record (.permission (s.pc-1) op a b)).reply .missing
  | 0x600000a9 => nested s
  | _ => none

end SoraSwap.CodeSeedMachine
