/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillPayments

/-!
Compiled acceptance and publication of one candidate fill. The entry
slots are typed symbolic inputs, after price and capacity calculation.
Signed length comparison assumes the live list invariant (0 through 64).
-/
namespace SoraSwap.FillPush

def checkCode : List Nat :=
  [0x34580025, 0x3057c0a8, 0x6001014e, 0x415000b5, 0x20a80000, 0x209d4000,
   0x409800cd, 0x30dfc0a8, 0x31dfc150, 0x30dfc048, 0x31dfc158, 0x2057c150,
   0x3558000d, 0x2067c168, 0x35680001, 0x460fed8b, 0x30efc168, 0x31efc0b8]
def updateCode : List Nat :=
  [0x3057c090, 0x305fc0b8, 0x20600000, 0x20680000, 0x20700000, 0x60010143,
   0x20ea8000, 0x31efc0c0, 0x3057c098, 0x305fc0b0, 0x60010144, 0x20ea8000,
   0x31efc0c8, 0x34580009, 0x3057c030, 0x6001010a, 0x4050009b, 0x30dfc0c0,
   0x20eec000, 0x31efc0d0, 0x34580009, 0x3057c030, 0x6001010a, 0x40500098,
   0x30dfc0c8, 0x20eec000, 0x31efc0d8, 0x3057c0a8, 0x305fc0b8, 0x20600000,
   0x20680000, 0x20700000, 0x60010144, 0x20aa8000]
def appendCode : List Nat :=
  [0x30dfc058, 0x3096c000, 0x20880040, 0x4394408e, 0x20880020, 0x1084a200,
   0x30dfc058, 0x018ee000, 0x20800010, 0x017c6000, 0x30e7c080, 0x31e3c000,
   0x20800018, 0x017c6000, 0x30e7c0d0, 0x31e3c000, 0x20800020, 0x017c6000,
   0x30e7c0d8, 0x31e3c000, 0x20800028, 0x017c6000, 0x31abc000, 0x20a80001,
   0x018caa00, 0x30dfc058, 0x318ec000, 0x20a80001, 0x20954000]
def unwrapCode : List Nat :=
  [0x20e80002, 0x31efc0e0, 0x20300000, 0x40900074, 0x20280010, 0x20514000,
   0x600000f0, 0x20aa8000, 0x20880001, 0x318d4000, 0x31354008, 0x20ed4000,
   0x31efc0e8, 0x30dfc0e8, 0x30aec000, 0x41a80007, 0x2028000c, 0x20380001,
   0x40380004, 0x20594000, 0x34500004, 0x4607e1e5, 0x30dfc0e8, 0x30aec008]
def totalCode : List Nat :=
  [0x3057c070, 0x305fc0a8, 0x20600000, 0x20680000, 0x20700000, 0x60010144,
   0x203a8000, 0x3057c068, 0x305fc0b0, 0x60010143, 0x208a8000, 0x20a9c000,
   0x203c4000, 0x20354000, 0x30dfc0b0, 0x202ec000]
def elseCode : List Nat :=
  [0x34580025, 0x3057c0b0, 0x6001014e, 0x209a8000, 0x4607ff4a, 0x30dfc0c8,
   0x20eec000, 0x31efc0d0, 0x4607ff66, 0x30dfc0c0, 0x20eec000, 0x31efc0d8,
   0x4607ff69, 0x20b00000, 0x20958000, 0x4607ff8a, 0x20c00010, 0x20560000,
   0x600000f0, 0x20b28000, 0x20980000, 0x319d8000, 0x30e7c0e0, 0x31e58008,
   0x20ed8000, 0x31efc0e8, 0x4607ff8c, 0x30dfc068, 0x208ec000, 0x30dfc070,
   0x20aec000, 0x4607ff9e]
def adjustCode : List Nat :=
  [0x20ffffc0, 0x310fc000, 0x3167c010, 0x314fc018, 0x31bfc020, 0x31c7c028,
   0x20da8000, 0x30c6c000, 0x30b6c008, 0x31b7c030, 0x2057c030, 0x35580001,
   0x2067c038, 0x35680001, 0x46080014, 0x30bfc038, 0x20480002, 0x20560000,
   0x205dc000, 0x20724000, 0x3460002b, 0x34680029, 0x20780000, 0x60010150,
   0x30efc010, 0x31574000, 0x20574000, 0x35580001, 0x304fc018, 0x30bfc020,
   0x30c7c028, 0x300fc000, 0x20ffc040, 0x48004000]
def multiplierCode : List Nat :=
  [0x20ffffe0, 0x3167c008, 0x31c7c010, 0x20da8000, 0x30c6c000, 0x20560000,
   0x600000e0, 0x20580000, 0x20600000, 0x20680000, 0x20700000, 0x60010120,
   0x205a8000, 0x3450002a, 0x20600000, 0x20680000, 0x20700000, 0x60010123,
   0x3458002a, 0x60010125, 0x30efc008, 0x31574000, 0x20574000, 0x35580001,
   0x30c7c010, 0x20ffc020, 0x48004000]

def program (pc : Nat) : Option Nat :=
  if pc < 2991 then none else if pc < 3025 then adjustCode[pc-2991]?
  else if pc < 3052 then multiplierCode[pc-3025]?
  else if pc < 7701 then none else if pc < 7719 then checkCode[pc-7701]?
  else if pc < 7753 then updateCode[pc-7719]?
  else if pc < 7782 then appendCode[pc-7753]?
  else if pc < 7806 then unwrapCode[pc-7782]?
  else if pc < 7822 then totalCode[pc-7806]?
  else if pc < 7885 then none else elseCode[pc-7885]?

inductive Data where
  | key | direction | priorLeft | priorPaid | gross | output | pips | reserveIn | reserveOut
  | suppliedAmount | minimumOut | requireFull | debit
  | decimalFee | difference | factor | net | newIn | newOut | fee | less | more
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat)
  | stack (offset : Nat)
  | lit (i : Nat)
  | value (v : Data)
  | saved (i : Nat)
  | list | count | stride | row | field (offset : Nat) | next
  | arguments | resultTable | decreaseSP | missing
  deriving DecidableEq, Repr

structure Tests where
  gross : Bool
  output : Bool
  baseInput : Bool
  room : Bool

structure State where
  pc : Nat
  regs : Nat → Cell
  memory : Nat → Cell
  stores : List (Cell × Cell) := []
  allocated : Bool := false

inductive Result where
  | trap
  | accepted (writes : List (Cell × Cell)) (left paid : Data)
  deriving DecidableEq, Repr

def literal : Nat → Option Nat
  | 1 => some 1
  | 13 => some 2
  | _ => none

/-- 32-byte multiplier frame, 64-byte adjustment frame, 368-byte
    planner frame and a separate 16-byte transient result record. -/
def initial : State :=
  ⟨7701,fun i => if i = 31 then .stack 96 else .saved i,
   fun i => match i with
     | 144 => .value .direction
     | 168 => .value .pips
     | 184 => .list
     | 200 => .value .priorPaid
     | 208 => .value .priorLeft
     | 224 => .value .key
     | 240 => .value .reserveIn
     | 248 => .value .reserveOut
     | 264 => .value .gross
     | 272 => .value .output
     | _ => .missing,[],false⟩

def reg (s : State) (r : Nat) := if r = 0 then Cell.raw 0 else s.regs r

def put (s : State) (r : Nat) (v : Cell) : State :=
  {s with regs := fun i => if i = r then v else s.regs i}

def address (s : State) (c : Cell) (byte : Int) : Option Nat := do
  let .stack p := c | none
  let i ← FillPayments.relative p byte
  if i % 8 = 0 ∧ (i < 464 ∨ (s.allocated ∧ i < 480)) then some i else none

def zeroes (s : State) (indices : List Nat) : Bool :=
  indices.all fun i => reg s i == .raw 0

/-- Primitives are interpreted on typed origins. Fail on unrecognized
    operands, scales, rounding modes or register combinations. -/
def host (s : State) (number : Nat) (t : Tests) : Option State := do
  let a := reg s 10
  let b := reg s 11
  match number with
  | 0x1014e =>
    if b ≠ .lit 37 then none
    match a with
    | .value .gross => return put s 10 (.raw t.gross.toNat)
    | .value .output => return put s 10 (.raw t.output.toNat)
    | _ => none
  | 0x1010a =>
    if a = .value .direction ∧ b = .lit 9 then return put s 10 (.raw t.baseInput.toNat)
    none
  | 0xe0 =>
    if a = .value .pips then return s
    none
  | 0x10120 =>
    if a = .value .pips ∧ zeroes s [11,12,13,14] then return put s 10 (.value .decimalFee)
    none
  | 0x10123 =>
    if a = .lit 42 ∧ b = .value .decimalFee ∧ zeroes s [12,13,14] then
      return put s 10 (.value .difference)
    none
  | 0x10125 =>
    if a = .value .difference ∧ b = .lit 42 then return put s 10 (.value .factor)
    none
  | 0x10150 =>
    if a = .value .gross ∧ b = .value .factor ∧ reg s 12 = .lit 43 ∧
        reg s 13 = .lit 41 ∧ reg s 14 = .raw 2 ∧ reg s 15 = .raw 0 then
      return put s 10 (.value .net)
    none
  | 0x10143 =>
    match a,b with
    | .value .reserveIn,.value .net => return put s 10 (.value .newIn)
    | .value .priorPaid,.value .output => return put s 10 (.value .more)
    | _,_ => none
  | 0x10144 =>
    match a,b with
    | .value .reserveOut,.value .output => return put s 10 (.value .newOut)
    | .value .gross,.value .net => return put s 10 (.value .fee)
    | .value .priorLeft,.value .gross => return put s 10 (.value .less)
    | _,_ => none
  | 0xf0 =>
    if a = .raw 16 ∧ !s.allocated then return put {s with allocated := true} 10 (.stack 464)
    none
  | _ => none

def plus : Cell → Cell → Option Cell
  | .stack p,.raw n => some (.stack (p+n))
  | .list,.stride => some .row
  | .row,.raw n => some (.field n)
  | .count,.raw 1 => some .next
  | _,_ => none

def step (s : State) (w : Nat) (c : Tests) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .three 0x01 x y z => return put t x (← plus (reg s y) (reg s z))
  | .three 0x10 x y z =>
    if reg s y = .count ∧ reg s z = .raw 32 then return put t x .stride
    none
  | .immediate 0x20 x y z =>
    if z = 0 then return put t x (reg s y)
    if y = 0 ∧ 0 ≤ z then return put t x (.raw z.toNat)
    let .stack p := reg s y | none
    return put t x (.stack (← FillPayments.relative p z))
  | .immediate 0x30 x y z =>
    if reg s y = .list ∧ z = 0 ∧ s.stores = [] then return put t x .count
    let v := s.memory (← address s (reg s y) z)
    if v = .missing then none else return put t x v
  | .store y x z =>
    let p := reg s x
    match p with
    | .field _ | .list =>
      if z = 0 then return {t with stores := t.stores ++ [(p,reg s y)]}
      none
    | _ =>
      let i ← address s p z
      return {t with memory := fun j => if j = i then reg s y else s.memory j}
  | .literal 0x34 x imm => return put t x (.lit imm)
  | .literal 0x35 x imm => return put t x (.raw (← literal imm))
  | .branch 0x43 x y z =>
    if reg s x ≠ .count ∨ reg s y ≠ .raw 64 then none
    if !c.room then return {t with pc := ← FillPayments.relative s.pc z}
    return t
  | .branch opcode x y z =>
    if opcode ≠ 0x40 ∧ opcode ≠ 0x41 then none
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if (a == b) == (opcode == 0x40) then return {t with pc := ← FillPayments.relative s.pc z}
    return t
  | .jal x delta =>
    let target ← FillPayments.relative s.pc delta
    let u := {t with pc := target}
    if x = 0 then return u
    if x ≠ 1 then none
    if target = 2991 ∧ reg s 10 = .stack 432 ∧ reg s 11 = .raw 2 ∧
        reg s 12 = .stack 456 ∧ reg s 13 = .raw 1 then return put u 1 (.raw t.pc)
    if target = 3025 ∧ reg s 10 = .stack 80 ∧ reg s 11 = .raw 1 ∧
        reg s 12 = .stack 88 ∧ reg s 13 = .raw 1 then return put u 1 (.raw t.pc)
    none
  | .immediate 0x48 0 1 0 =>
    let .raw target := reg s 1 | none
    if reg s 11 ≠ .raw 1 then none
    if target = 3006 ∧ reg s 31 = .stack 32 ∧ reg s 10 = .stack 88 then
      return {t with pc := target}
    if target = 7717 ∧ reg s 31 = .stack 96 ∧ reg s 10 = .stack 456 ∧
        [9,23,24].all (fun i => reg s i == .saved i) then return {t with pc := target}
    none
  | .syscall id => host t id c
  | _ => none

def run (code : Nat → Option Nat) (c : Tests) (s : State) : Nat → Option Result
  | 0 => none
  | fuel+1 => do
    if s.pc = 96 then
      if reg s 10 = .lit 4 ∧ reg s 11 = .raw 12 ∧ s.stores = [] then return .trap
      none
    if s.pc = 7822 then
      let .value left := reg s 6 | none
      let .value paid := reg s 7 | none
      if reg s 31 = .stack 96 ∧ s.memory 184 = .list ∧ reg s 5 = .value .output then
        return .accepted s.stores left paid
      none
    run code c (← step s (← code s.pc) c) fuel

def writes (base : Bool) : List (Cell × Cell) :=
  [(.field 16,.value .key),(.field 24,.value (if base then .newIn else .newOut)),
   (.field 32,.value (if base then .newOut else .newIn)),(.field 40,.value .fee),
   (.list,.next)]

def expected (t : Tests) : Result :=
  if t.gross && t.output then
    if t.room then .accepted (writes t.baseInput) .less .more else .trap
  else .accepted [] .priorLeft .priorPaid

set_option maxRecDepth 36000 in
set_option maxHeartbeats 18000000 in
theorem trace (t : Tests) : run program t initial 320 = some (expected t) := by
  obtain ⟨a,b,c,d⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end SoraSwap.FillPush
