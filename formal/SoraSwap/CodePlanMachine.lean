/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanFetch

/-!
Symbolic execution between the planner's arithmetic and publication
blocks. A condition can influence a branch only through the instruction
that tests the corresponding symbolic operands. The option scratch
record is separate from the planner frame and external list.
-/
namespace SoraSwap.CodePlanMachine
open CodePlanFetch (Table Program select)
open FillPayments (relative)

inductive Value where
  | amount | direction | field (index : Nat) | inputScale | outputScale | rounded
  | active | adjacent | distance | key | start | price | difference | magnitude
  | ratio | bps | impact | base | quoteSide | available | room | limit
  | visits | count | left | paid | out | nextVisits | nextCount | nextKey
  | leftAfter | paidAfter | handle
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat) | lit (n : Nat) | addr (n : Nat) | value (v : Value)
  | blob (n : Nat) | tuple (v : Value) | index (v : Value) | path (v : Value)
  | found (v : Value) | missing
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  registers : Nat → Cell
  mem : Nat → Cell

structure Flags where
  base : Bool := false
  aligned : Bool := false
  indexed : Bool := false
  inRange : Bool := false
  again : Bool := false
  price : Bool := false
  cap : Bool := false
  falling : Bool := false
  excess : Bool := false
  liquid : Bool := false
  capped : Bool := false
  empty : Bool := false
  small : Bool := false
  reached : Bool := false
  outside : Bool := false

def initial (pc : Nat) : State :=
  ⟨pc,fun i => if i = 31 then .addr 0 else .missing,fun i =>
    if (pc = 7156 ∧ 56 ≤ i) ∨ (i = 160 ∧ pc ≠ 7822) then .missing else match i with
    | 24 => .value .amount
    | 48 => .value .direction
    | 56 => .value .inputScale
    | 64 => .value .outputScale
    | 72 => .value (.field 50)
    | 80 => .value .start
    | 88 => .value .handle
    | 96 => .value .count
    | 104 => .value .paid
    | 112 => .value .left
    | 120 => .value .visits
    | 128 => .value .key
    | 160 => .value .available
    | _ => .missing⟩

def State.reg (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.registers i

def State.put (s : State) (i : Nat) (a : Cell) :=
  {s with registers := fun r => if i = r then a else s.registers r}

def State.store (s : State) (i : Nat) (a : Cell) :=
  {s with mem := fun k => if i = k then a else s.mem k}

def State.host (s : State) (a : Cell) := s.put 10 a

def State.zero (s : State) :=
  decide (s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0)

def schema : Nat → Option Nat
  | 34 | 50 | 69 | 72 => some 6
  | 58 | 60 => some 59
  | 62 | 70 | 71 => some 19
  | 64 => some 28
  | _ => none

def read (c : Flags) (s : State) (id : Nat) : Option Cell := do
  match id,s.reg 10,s.reg 11 with
  | 0x50,.lit i,_ =>
    guard (schema i).isSome
    return .blob i
  | 0x10036,.lit tag,.blob i =>
    guard (schema i = some tag)
    return .tuple (if i = 34 then .active else .field i)
  | 0x10035,.lit 6,.addr 328 =>
    guard (s.reg 12 = .raw 1)
    let .value v := s.mem 328 | none
    return .index v
  | 0x56,.lit 7,.index v => return .path v
  | 0x50,.path .active,_ => return if c.indexed then .found .active else .raw 0
  | 0x50,.path .key,_ => return if c.price then .found .key else .raw 0
  | 0x10036,.lit 28,.found .active => return .tuple .start
  | 0x10036,.lit 28,.found .key => return .tuple .price
  | 0xf0,.raw 16,_ => return .addr 512
  | _,_,_ => none

def arithmetic (c : Flags) (s : State) (id : Nat) : Option Cell := do
  match id,s.reg 10,s.reg 11 with
  | 0x1010a,.value .direction,.lit 9 => return .raw c.base.toNat
  | 0x1014a,.value .rounded,.value .amount => return .raw c.aligned.toNat
  | 0x1010d,.value .distance,.lit 33 => return .raw c.inRange.toNat
  | 0x1010c,.value .count,.lit 24 => return .raw c.again.toNat
  | 0x1010e,.value (.field 69),.lit 0 => return .raw c.cap.toNat
  | 0x10123,.value .price,.value .start =>
    guard s.zero
    return .value .difference
  | 0x10129,.value .difference,.lit 63 => return .raw c.falling.toNat
  | 0x10123,.lit 63,.value .difference =>
    guard s.zero
    return .value .magnitude
  | 0x10126,.value v,.value .start =>
    guard (v = if c.falling then .magnitude else .difference)
    guard (s.reg 12 = .lit 79 ∧ s.reg 13 = .raw 3 ∧ s.reg 14 = .raw 0)
    return .value .ratio
  | 0x10124,.value .ratio,.lit 80 =>
    guard s.zero
    return .value .bps
  | 0xe0,.value .bps,_ => return .value .bps
  | 0x1010e,.value .impact,.value (.field 69) => return .raw c.excess.toNat
  | 0x1014e,.value .available,.lit 37 => return .raw c.liquid.toNat
  | 0x1014e,.value (.field 62),.lit 37 => return .raw c.capped.toNat
  | 0x10105,.value .visits,.lit 9 =>
    guard s.zero
    return .value .nextVisits
  | 0x10105,.value .count,.lit 9 =>
    guard s.zero
    return .value .nextCount
  | 0x1014a,.value .leftAfter,.lit 37 => return .raw c.empty.toNat
  | 0x1014c,.value .out,.value .available => return .raw c.small.toNat
  | 0x1010f,.value .nextVisits,.value (.field 72) => return .raw c.reached.toNat
  | 0x1010e,.value .distance,.lit 33 => return .raw c.outside.toNat
  | _,_,_ => none

def service (c : Flags) (s : State) (id : Nat) : Option State := do
  if id = 0x1012f then
    guard (s.reg 10 = .value .bps ∧ s.reg 11 = .raw 0 ∧ s.reg 12 = .raw 0 ∧
      s.reg 13 = .raw 3 ∧ s.reg 14 = .raw 0)
    return (s.host (.value .impact)).put 11 (.raw 0)
  return s.host (← read c s id <|> arithmetic c s id)

end SoraSwap.CodePlanMachine
