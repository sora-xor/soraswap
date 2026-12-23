/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanStep

/-!
Classify the planner's conditional paths. The initial scan distinguishes
a missing active price from a missing visited price. Only the former
permits a fallback. Exit codes, live output registers and the loop-carried
slots are checked at the corresponding instruction boundaries.
-/
namespace SoraSwap.CodePlanControl
open CodePlanMachine (Value Cell State Flags initial run reserve)
open CodePlanFetch (Table select entry visit sidesAt tail)

inductive Action where
  | reject (id : Nat)
  | allocate | finish | quoteBin | dry | price | continueLoop
  deriving DecidableEq, Repr

def action (code : Table) (ends : List Nat) (c : Flags) (s : State) : Option Action := do
  let t ← run (select code) ends c s 224
  guard (t.reg 31 = .addr 0)
  match t.pc with
  | 96 =>
    guard (t.reg 10 = .lit 4)
    let .raw id := t.reg 11 | none
    return .reject id
  | 7310 =>
    guard (t.mem 56 = .value .inputScale ∧ t.mem 64 = .value .outputScale ∧
      t.mem 72 = .value (.field 50) ∧
      t.mem 80 = .value (if c.indexed then .start else .field 64) ∧
      t.reg 23 = .value (if c.indexed then .active else .adjacent))
    return .allocate
  | 7383 => return .finish
  | 7388 =>
    let more := s.pc = 7822
    guard (t.reg 20 = .value (if more then .leftAfter else .left) ∧
      t.mem 136 = .value (if more then .paidAfter else .paid))
    return .finish
  | 7542 =>
    guard (t.reg 24 = .value .price ∧ t.mem 128 = .value .key)
    return .quoteBin
  | 7634 =>
    guard (t.mem 144 = .value (reserve c.base) ∧ t.mem 152 = .value (reserve (!c.base)) ∧
      t.mem 160 = .value .available ∧ t.reg 24 = .value .price ∧
      t.reg 4 = .value (if c.capped then .limit else .left))
    return .price
  | 7822 =>
    guard (t.reg 5 = .lit 37 ∧ t.reg 6 = .value .left ∧ t.reg 7 = .value .paid)
    return .dry
  | 7331 =>
    guard (t.mem 96 = .value .nextCount ∧ t.mem 104 = .value .paidAfter ∧
      t.mem 112 = .value .leftAfter ∧ t.mem 120 = .value .nextVisits ∧
      t.mem 128 = .value .nextKey)
    return .continueLoop
  | _ => none

def opening (code : Table) (base aligned indexed inside : Bool) :=
  action code [96,7310] {base,aligned,indexed,inRange := inside} (initial 7156)

def inspect (code : Table) (again price cap falling excess : Bool) :=
  action code [96,7383,7388,7542] {again,price,cap,falling,excess} (initial 7331)

def liquidity (code : Table) (base liquid capped : Bool) :=
  action code [7634,7822] {base,liquid,capped} ((initial 7542).put 24 (.value .price))

def advance (code : Table) (empty small reached outside : Bool) :=
  let s := (((initial 7822).put 5 (.value .out)).put 6 (.value .leftAfter)).put 7 (.value .paidAfter)
  action code [7331,7388] {empty,small,reached,outside} s

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

theorem beginPath : ∀ b a i k : Bool,
    opening entry b a i k = some (if !a then .reject 36 else if !k then .reject 13 else .allocate) := by decide +kernel

theorem guardPath : ∀ a p c f h : Bool,
    inspect visit a p c f h =
      some (if !a then .finish else if !p then .reject 12 else if c && h then .finish else .quoteBin) := by decide +kernel

theorem caps : ∀ b l c : Bool,
    liquidity sidesAt b l c = some (if l then .price else .dry) := by decide +kernel

theorem advanced : ∀ a b c d : Bool,
    advance tail a b c d = some (if a || b || c || d then .finish else .continueLoop) := by decide +kernel

end SoraSwap.CodePlanControl
