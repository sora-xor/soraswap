/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillPublish
import SoraSwap.FillRoute

/-!
Check the private planner's frame, allocation request, result guards
and return. Separate projections supply the intervening loop totals.
-/
namespace SoraSwap.FillExit

open FillPush (Cell State put reg)

def frameCode : List Nat :=
  [0x20fffe90, 0x310fc000, 0x3167c010, 0x3117c0f8, 0x311fc100, 0x3127c108,
   0x312fc110, 0x3137c118, 0x313fc120, 0x3147c128, 0x314fc130, 0x31bfc138,
   0x31c7c140, 0x20da8000, 0x30eec000, 0x31efc018, 0x30eec008, 0x31efc020,
   0x30eec010, 0x31efc028, 0x30eec018, 0x31efc030]
def allocateCode : List Nat :=
  [0x20c00810, 0x20560000, 0x600000f0, 0x20ea8000, 0x31efc058, 0x20a00000,
   0x3097c058, 0x31a48000, 0x20a00040, 0x31a48008, 0x34e80000, 0x31efc060,
   0x34e80025, 0x31efc068, 0x30dfc018, 0x20eec000, 0x31efc070, 0x34e80000,
   0x31efc078, 0x20edc000, 0x31efc080]
def exitCode : List Nat :=
  [0x30dfc068, 0x20eec000, 0x31efc088, 0x30dfc070, 0x20a6c000, 0x205d0000,
   0x3057c018, 0x20600000, 0x20680000, 0x20700000, 0x60010144, 0x20128000,
   0x20508000, 0x34580025, 0x6001014e, 0x208a8000, 0x2028001d, 0x233c4001,
   0x40380004, 0x20594000, 0x34500004, 0x4607e374, 0x34580009, 0x3057c028,
   0x6001010a, 0x4050000b, 0x20508000, 0x305fc018, 0x6001014a, 0x208a8000,
   0x2038001e, 0x232c4001, 0x40280004, 0x2059c000, 0x34500004, 0x4607e366,
   0x3057c088, 0x305fc020, 0x6001014f, 0x208a8000, 0x2038001f, 0x232c4001,
   0x40280004, 0x2059c000, 0x34500004, 0x4607e35c, 0x30efc010, 0x31174000,
   0x30dfc088, 0x31df4008, 0x30dfc058, 0x31df4010, 0x20574000, 0x35580008,
   0x3017c0f8, 0x301fc100, 0x3027c108, 0x302fc110, 0x3037c118, 0x303fc120,
   0x3047c128, 0x304fc130, 0x30bfc138, 0x30c7c140, 0x300fc000, 0x20ffc170,
   0x48004000]

structure Checks where
  positive : Bool
  full : Bool
  complete : Bool
  enough : Bool

inductive Result where
  | success
  | rejected (code : Nat)
  deriving DecidableEq, Repr

def start : State :=
  ⟨7134,fun i => match i with
    | 10 => .arguments
    | 12 => .resultTable
    | 31 => .stack 464
    | _ => .saved i,fun _ => .missing,[],false⟩

def store (s : State) (i : Nat) (v : Cell) : State :=
  {s with memory := fun j => if i = j then v else s.memory j}

def step (s : State) (w : Nat) (c : Checks) : Option State := do
  let t := {s with pc := s.pc+1}
  let a := reg s 10
  let b := reg s 11
  match ← CodeC10Word.decode w with
  | .literal 0x35 x 8 => return put t x (.raw 3)
  | .immediate 0x30 x y z =>
    if reg s y ≠ .arguments then return ← FillPush.step s w ⟨false,false,false,false⟩
    let v ← match z with
      | 0 => some FillPush.Data.suppliedAmount
      | 8 => some .minimumOut
      | 16 => some .requireFull
      | 24 => some .direction
      | _ => none
    return put t x (.value v)
  | .store y x z =>
    if reg s x = .resultTable ∧ (z = 0 ∨ z = 8 ∨ z = 16) then
      return store t (480+z.toNat) (reg s y)
    if reg s x = .list ∧ s.allocated ∧ (z = 0 ∨ z = 8) then
      return store t (504+z.toNat) (reg s y)
    FillPush.step s w ⟨false,false,false,false⟩
  | .immediate 0x23 x y z =>
    let .raw i := reg s y | none
    if i < 2 ∧ z = 1 then return put t x (.raw (1-i))
    none
  | .syscall 0xf0 =>
    if a = .raw 2064 ∧ !s.allocated then return put {t with allocated := true} 10 .list
    none
  | .syscall 0x10144 =>
    if a = .value .suppliedAmount ∧ b = .value .priorLeft ∧ FillPush.zeroes s [12,13,14] then
      return put t 10 (.value .debit)
    none
  | .syscall 0x1014e =>
    if a = .value .debit ∧ b = .lit 37 then return put t 10 (.raw c.positive.toNat)
    none
  | .syscall 0x1010a =>
    if a = .value .requireFull ∧ b = .lit 9 then return put t 10 (.raw c.full.toNat)
    none
  | .syscall 0x1014a =>
    if a = .value .debit ∧ b = .value .suppliedAmount then return put t 10 (.raw c.complete.toNat)
    none
  | .syscall 0x1014f =>
    if a = .value .priorPaid ∧ b = .value .minimumOut then return put t 10 (.raw c.enough.toNat)
    none
  | _ => FillPush.step s w ⟨false,false,false,false⟩

/-- The intervening lookup projection supplies the first bin, while
    retaining the planner arguments, saved registers and return address. -/
def allocate (c : Checks) : Option State := do
  let a ← frameCode.foldlM (fun s w => step s w c) start
  if a.pc ≠ 7156 then none
  let ready : State := {a with pc := 7310, regs := fun i =>
    if i = 23 then (Cell.value .key) else if i = 31 then reg a i else .missing}
  allocateCode.foldlM (fun s w => step s w c) ready

def prepared (s : State) : Bool :=
  s.pc == 7331 && s.allocated && s.stores.isEmpty && reg s 31 == .stack 96 &&
  s.memory 120 == .value .suppliedAmount && s.memory 128 == .value .minimumOut &&
  s.memory 136 == .value .requireFull && s.memory 144 == .value .direction &&
  s.memory 184 == .list && s.memory 192 == .lit 0 && s.memory 200 == .lit 37 &&
  s.memory 208 == .value .suppliedAmount && s.memory 216 == .lit 0 &&
  s.memory 224 == .value .key && s.memory 504 == .raw 0 && s.memory 512 == .raw 64

/-- On exit, discard volatile registers and install exactly two loop
    results. The original fill handle remains in the caller's frame. -/
def resume (s : State) : State :=
  let t := store (store s 200 (.value .priorPaid)) 208 (.value .priorLeft)
  {t with pc := 7383, regs := fun i => if i = 31 then reg s i else .missing}

def execute (code : List Nat) (c : Checks) (s : State) : Nat → Option Result
  | 0 => none
  | fuel+1 => do
    if s.pc = 96 then
      let .raw err := reg s 11 | none
      if reg s 10 = .lit 4 ∧
          [480,488,496].all (fun i => s.memory i == .missing) then return .rejected err
      none
    if s.pc < 7383 then none
    let w ← code[s.pc-7383]?
    if w = 0x48004000 then
      if reg s 31 = .stack 464 ∧ reg s 1 = .saved 1 ∧ reg s 10 = .resultTable ∧
          reg s 11 = .raw 3 ∧ s.memory 480 = .value .debit ∧
          s.memory 488 = .value .priorPaid ∧ s.memory 496 = .list ∧
          [2,3,4,5,6,7,8,9,23,24].all (fun i => reg s i == .saved i) then return .success
      none
    execute code c (← step s w c) fuel

def run (code : List Nat) (c : Checks) : Option Result := do
  let s ← allocate c
  if prepared s then execute code c (resume s) 96 else none

def expected (c : Checks) : Result :=
  if !c.positive then .rejected 29 else
  if c.full && !c.complete then .rejected 30 else
  if !c.enough then .rejected 31 else .success

set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
theorem trace (c : Checks) : run exitCode c = some (expected c) := by
  obtain ⟨a,b,d,e⟩ := c
  cases a <;> cases b <;> cases d <;> cases e <;> decide

end SoraSwap.FillExit
