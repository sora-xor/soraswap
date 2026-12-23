/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanMachine

namespace SoraSwap.CodePlanMachine
open CodePlanFetch (Table Program select)
open FillPayments (relative)

def reserve (base : Bool) : Value := if base then .base else .quoteSide

def result (c : Flags) (dst : Nat) : List Cell → Option Value
  | [.value a] =>
    match dst,a with
    | 1255,.field i =>
      if i = (if c.base then 58 else 60) then some .inputScale
      else if i = (if c.base then 60 else 58) then some .outputScale else none
    | 1,.active | 1,.adjacent | 1,.nextKey => some .distance
    | 1534,.key => some .base
    | 1589,.key => some .quoteSide
    | _,_ => none
  | [.value a,.value b] =>
    match dst,a,b with
    | 985,.active,.direction => some .adjacent
    | 985,.key,.direction => some .nextKey
    | 3176,.amount,.inputScale => some .rounded
    | 3731,.left,.room => some .limit
    | _,_,_ => none
  | [.value a,.value b,.value scale] =>
    if dst ≠ 1300 then none
    else if a = reserve (!c.base) ∧ b = .field (if c.base then 71 else 70) ∧
        scale = .outputScale then some .available
    else if a = .field 62 ∧ b = reserve c.base ∧ scale = .inputScale then some .room
    else none
  | _ => none

def call (c : Flags) (s : State) (dst : Nat) : Option State := do
  guard (s.reg 31 = .addr 0 ∧ s.reg 10 = .addr 336 ∧ s.reg 12 = .addr 360 ∧ s.reg 13 = .raw 1)
  let .raw n := s.reg 11 | none
  guard (n ≤ 3)
  let v ← result c dst ((List.range n).map fun i => s.mem (336+8*i))
  let returned := s.store 360 (.value v)
  return {returned with registers := fun i =>
    if (2 ≤ i ∧ i ≤ 9) ∨ i = 23 ∨ i = 24 ∨ i = 31 then s.reg i else .missing}

def allow (pc a : Nat) :=
  a = 328 ∨ a = 336 ∨ a = 344 ∨ a = 352 ∨ a = 512 ∨ a = 520 ∨
  (pc < 7310 ∧ a ∈ [56,64,72,80]) ∨ (pc = 7475 ∧ a = 80) ∨
  (7542 ≤ pc ∧ pc ≤ 7857 ∧ a ∈ [136,144,152,160,240]) ∨
  (7939 ≤ pc ∧ a ∈ [96,104,112,120,128,136])

instance (pc a : Nat) : Decidable (allow pc a) := by unfold allow; infer_instance

def address (p : Cell) (z : Int) : Option Nat := do
  let .addr i := p | none
  let a ← relative i z
  guard (a % 8 = 0 ∧ (a < 368 ∨ a = 512 ∨ a = 520))
  return a

def step (c : Flags) (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .immediate 0x20 dst src z =>
    if z = 0 then return t.put dst (s.reg src)
    if src = 0 ∧ 0 ≤ z then return t.put dst (.raw z.toNat)
    let .addr i := s.reg src | none
    return t.put dst (.addr (← relative i z))
  | .immediate 0x23 dst src 1 =>
    let .raw v := s.reg src | none
    return t.put dst (.raw (v ^^^ 1))
  | .three 0x0f dst src rhs =>
    guard (s.reg rhs = .raw 0)
    match s.reg src with
    | .found _ => return t.put dst (.raw 1)
    | .raw 0 => return t.put dst (.raw 0)
    | _ => none
  | .immediate 0x30 dst src z =>
    if let .tuple v := s.reg src then
      guard (z = 8)
      return t.put dst (.value v)
    let v := s.mem (← address (s.reg src) z)
    guard (v ≠ .missing)
    return t.put dst v
  | .store src base z =>
    let i ← address (s.reg base) z
    guard (allow s.pc i ∧ s.reg src ≠ .missing)
    return t.store i (s.reg src)
  | .literal 0x34 dst imm => return t.put dst (.lit imm)
  | .literal 0x35 dst imm => return t.put dst (.raw (← CodePlanImage.offsets.lookup imm))
  | .branch op x y z =>
    guard (op = 0x40 ∨ op = 0x41)
    let .raw i := s.reg x | none
    let .raw j := s.reg y | none
    if (i == j) == (op == 0x40) then return {t with pc := ← relative s.pc z}
    return t
  | .jal dst delta =>
    let target ← relative s.pc delta
    if dst = 1 then return ← call c t target
    guard (dst = 0)
    return {t with pc := target}
  | .syscall id => service c t id
  | _ => none

def run (code : Program) (ends : List Nat) (c : Flags) (s : State) : Nat → Option State
  | 0 => none
  | fuel+1 => do
    if ends.contains s.pc then return s
    let w ← code s.pc
    run code ends c (← step c s w) fuel

end SoraSwap.CodePlanMachine
