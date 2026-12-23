/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveMachine

/-!
Host interfaces in the private move programs. Publications retain the
origin of the published value. Service errors outside the explicit
option and status branches terminate the projection without a result.
-/
namespace SoraSwap.CodeMoveMachine
open CodeMoveSpec (Kind Flags)
open CodeMoveBlocks (site)

def lookup (c : Flags) (s : State) : Option State := do
  match s.reg 10 with
  | .lit 46 => return (s.record (.lookup 46)).reply (.blob 46)
  | .lit 50 => return (s.record (.lookup 50)).reply (.blob 50)
  | .path 33 =>
    let found := if s.prior then c.fetched else c.asset
    return ({s with prior := true}.record (.lookup 33)).reply (if found then .blob 33 else .raw 0)
  | .path 23 => return (s.record (.lookup 23)).reply (if c.vault then .blob 23 else .raw 0)
  | _ => none

def service (k : Kind) (c : Flags) (s : State) (w : Nat) : Option State := do
  match w with
  | 0x600000e0 =>
    guard (s.reg 10 ≠ .missing)
    return s.record (.publish (s.reg 10))
  | 0x6000005f =>
    guard (s.reg 10 = .dst ∧ s.reg 11 = .src)
    return s.reply (.raw (!c.different).toNat)
  | 0x6201014e =>
    guard (s.reg 10 = .quantity ∧ s.reg 11 = .lit (site k).zero)
    return s.reply (.raw c.positive.toNat)
  | 0x6201010e =>
    guard (s.reg 10 = .whole ∧ s.reg 11 = .lit 0)
    return s.reply (.raw c.positive.toNat)
  | 0x6201010f =>
    guard (s.reg 10 = .whole ∧ s.reg 11 = .lit 0 ∧ c.positive)
    return s.reply (.raw 1)
  | 0x62010140 =>
    guard (s.reg 10 = .whole ∧ s.reg 11 = .raw 0 ∧ s.reg 12 = .raw 0 ∧
      s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 1)
    let output := if c.converted then Cell.converted else .raw 0
    return ((s.record .convert).reply output).put 11 (if c.converted then .raw 0 else .badStatus)
  | 0x600000f0 =>
    guard (s.reg 10 = .raw 16 ∧ !s.fresh)
    return ({s with fresh := true}.record .allocate).reply .scratch
  | 0x62010035 =>
    guard (s.reg 10 = .lit 0 ∧ s.reg 11 = .stack 72 ∧ s.reg 12 = .raw 1 ∧ s.stack 72 = .market)
    return s.reply .index
  | 0x60000056 =>
    let .lit field := s.reg 10 | none
    guard ((field = 33 ∨ field = 23) ∧ s.reg 11 = .index)
    return s.reply (.path field)
  | 0x60000050 => lookup c s
  | 0x62010036 =>
    let .blob field := s.reg 11 | none
    guard (field ∈ [33,46,50] ∧ s.reg 10 = .lit (field + 1))
    return s.reply (.tuple field)
  | 0x6000002c => return s.record (.transfer (s.packet (s.pc-1)))
  | _ => none

end SoraSwap.CodeMoveMachine
