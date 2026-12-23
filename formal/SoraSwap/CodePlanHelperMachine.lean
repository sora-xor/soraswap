/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanFetch

/-!
Symbolic private calls for swap_plan. The frame window includes the
80-byte available_output frame and its nested 48-byte floor helper.
Caller arguments start at 128, the output at 152, option scratch at 160.
Host reads record the map index or the definition query discriminator.
-/
namespace SoraSwap.CodePlanHelper
open CodePlanFetch (Program)
open FillPayments (relative)

inductive Cell where
  | raw (n : Nat) | addr (n : Nat) | arg (n : Nat) | saved (n : Nat)
  | lit (i : Nat) | key | path (i : Nat) | blob (i : Nat) | tuple (i : Nat)
  | field (i : Nat) | definition | attributeAt (i : Nat) | precision | scale
  | negated | difference | rounded | payable | missing
  deriving DecidableEq, Repr

structure Flags where
  descending : Bool := false
  found : Bool := false
  valid : Bool := false
  negative : Bool := false
  bounded : Bool := false
  explicit : Bool := false

structure State where
  pc : Nat
  regs : Nat → Cell
  mem : Nat → Cell
  reads : List Nat := []
  allocated : Bool := false

inductive Answer where
  | success (v : Cell)
  | error (code : Nat)
  deriving DecidableEq, Repr

abbrev Result := Option (Answer × List Nat)

def initial (pc count : Nat) : State :=
  ⟨pc,fun i => match i with
    | 10 => .addr 128
    | 11 => .raw count
    | 12 => .addr 152
    | 13 => .raw 1
    | 31 => .addr 128
    | _ => .saved i,
   fun i => if 128 ≤ i ∧ i < 128+8*count then .arg ((i-128)/8) else .missing,[],false⟩

def State.reg (s : State) (i : Nat) : Cell := if i = 0 then .raw 0 else s.regs i
def State.put (s : State) (i : Nat) (v : Cell) :=
  {s with regs := fun j => if j = i then v else s.regs j}
def State.store (s : State) (i : Nat) (v : Cell) :=
  {s with mem := fun j => if j = i then v else s.mem j}

def address (s : State) (p : Cell) (z : Int) : Option Nat := do
  let .addr a := p | none
  let .addr sp := s.reg 31 | none
  let i ← relative a z
  guard (i % 8 = 0 ∧ sp ≤ i ∧ (i < 160 ∨ (s.allocated ∧ i < 176)))
  return i

def load (s : State) (c : Flags) (p : Cell) (z : Int) : Option Cell := do
  match p with
  | .tuple i => guard (z = 8); return .field i
  | .definition =>
    if z = 0 then return .raw c.found.toNat
    guard (c.found ∧ 0 ≤ z ∧ z % 8 = 0 ∧ z ≤ 56)
    return if z = 48 then .precision else .attributeAt z.toNat
  | .precision =>
    if z = 0 then return .raw c.explicit.toNat
    guard (c.explicit ∧ z = 8)
    return .scale
  | _ =>
    let v := s.mem (← address s p z)
    guard (v ≠ .missing)
    return v

def zeroes (s : State) :=
  s.reg 12 = .raw 0 ∧ s.reg 13 = .raw 0 ∧ s.reg 14 = .raw 0

instance (s : State) : Decidable (zeroes s) := by unfold zeroes; infer_instance

def host (s : State) (c : Flags) (id : Nat) : Option State := do
  match id,s.reg 10,s.reg 11 with
  | 0x10035,.lit 6,.addr a =>
    guard (s.reg 12 = .raw 1 ∧ s.mem a = .arg 0)
    return s.put 10 .key
  | 0x56,.lit i,.key =>
    guard (i ∈ [18,20,25,26])
    return s.put 10 (.path i)
  | 0x50,.path i,_ =>
    return {s.put 10 (if c.found then .blob i else .raw 0) with reads := s.reads ++ [i]}
  | 0x10036,.lit tag,.blob i =>
    guard (tag = if i = 18 ∨ i = 20 then 19 else 6)
    return s.put 10 (.tuple i)
  | 0xf0,.raw 16,_ =>
    guard (!s.allocated)
    return {s.put 10 (.addr 160) with allocated := true}
  | 0xe0,.arg 0,_ => return s
  | 0x10001,.raw 3,.arg 0 =>
    return {s.put 10 .definition with reads := s.reads ++ [3]}
  | 0x1010a,.arg 1,.lit 9 => return s.put 10 (.raw c.descending.toNat)
  | 0x1010c,.arg 0,.lit 0 => return s.put 10 (.raw c.negative.toNat)
  | 0x10106,.lit 0,.arg 0 =>
    guard (zeroes s)
    return s.put 10 .negated
  | 0x1010c,.field 25,.arg 0 | 0x1010c,.lit 30,.arg 0
  | 0x1010e,.field 26,.arg 0 | 0x1010e,.lit 29,.arg 0 =>
    return s.put 10 (.raw c.valid.toNat)
  | 0x1014d,.arg 0,.arg 1 => return s.put 10 (.raw c.bounded.toNat)
  | 0x10144,.arg 0,.arg 1 =>
    guard (zeroes s)
    return s.put 10 .difference
  | 0x10147,.arg 0,.lit 43 =>
    guard (s.reg 12 = .arg 1 ∧ s.reg 13 = .raw 2 ∧ s.reg 14 = .raw 0)
    return s.put 10 .rounded
  | 0x10147,.difference,.lit 43 =>
    guard (s.reg 12 = .arg 2 ∧ s.reg 13 = .raw 2 ∧ s.reg 14 = .raw 0)
    return s.put 10 .payable
  | _,_,_ => none

def step (s : State) (c : Flags) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .immediate 0x20 dst src z =>
    if z = 0 then return t.put dst (s.reg src)
    if src = 0 ∧ 0 ≤ z then return t.put dst (.raw z.toNat)
    let .addr p := s.reg src | none
    let j ← relative p z
    guard (j ≤ 128 ∧ j % 8 = 0)
    return t.put dst (.addr j)
  | .immediate 0x23 dst src 1 =>
    let .raw v := s.reg src | none
    return t.put dst (.raw (v ^^^ 1))
  | .three 0x0f dst src rhs =>
    guard (s.reg rhs = .raw 0)
    match s.reg src with
    | .blob _ => return t.put dst (.raw 1)
    | .raw 0 => return t.put dst (.raw 0)
    | _ => none
  | .immediate 0x30 dst src z => return t.put dst (← load s c (s.reg src) z)
  | .store src base z =>
    let i ← address s (s.reg base) z
    guard ((i < 128 ∨ 152 ≤ i) ∧ s.reg src ≠ .missing)
    return t.store i (s.reg src)
  | .literal 0x34 dst imm => return t.put dst (.lit imm)
  | .literal 0x35 dst imm => return t.put dst (.raw (← CodePlanImage.offsets.lookup imm))
  | .branch op x y z =>
    guard (op = 0x40 ∨ op = 0x41)
    let .raw left := s.reg x | none
    let .raw right := s.reg y | none
    if (left == right) == (op == 0x40) then return {t with pc := ← relative s.pc z}
    return t
  | .jal dst delta =>
    let pc ← relative s.pc delta
    if dst = 0 then return {t with pc}
    guard (dst = 1 ∧ pc = 3176 ∧ s.reg 10 = .addr 96 ∧ s.reg 11 = .raw 2 ∧
      s.reg 12 = .addr 112 ∧ s.reg 13 = .raw 1 ∧ s.reg 31 = .addr 48)
    return {t.put 1 (.raw t.pc) with pc}
  | .syscall id => host t c id
  | _ => none

def run (code : Program) (c : Flags) (s : State) : Nat → Result
  | 0 => none
  | fuel+1 => do
    if s.pc = 96 then
      guard (s.reg 10 = .lit 4 ∧ s.mem 152 = .missing)
      let .raw error := s.reg 11 | none
      return (.error error,s.reads)
    let w ← code s.pc
    if w = 0x48004000 then
      guard (s.reg 11 = .raw 1)
      if s.reg 1 = .raw 1334 then
        guard (s.reg 31 = .addr 48 ∧ s.reg 10 = .addr 112 ∧ s.mem 112 = .payable)
        run code c {s with pc := 1334} fuel
      else
        guard (s.reg 31 = .addr 128 ∧ s.reg 10 = .addr 152 ∧ s.mem 152 ≠ .missing)
        guard ([1,2,3,4,5,6,7,8,9,23,24].all fun i => s.reg i == .saved i)
        return (.success (s.mem 152),s.reads)
    else run code c (← step s c w) fuel

end SoraSwap.CodePlanHelper
