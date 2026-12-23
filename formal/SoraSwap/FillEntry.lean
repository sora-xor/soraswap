/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillSettlement

/-!
Argument provenance for all three public swap entrypoints and the call
to swap_plan. The private calls record their actual argument words. On
success they supply symbolic result words and clobber volatile registers.
-/
namespace SoraSwap.FillEntry

open FillPayments (State Cell reg put replace move Input)

def directionCode : List Nat :=
  [0x20ffff20, 0x310fc000, 0x3167c010, 0x3117c048, 0x311fc050, 0x3127c058,
   0x312fc060, 0x3137c068, 0x313fc070, 0x3147c078, 0x314fc080, 0x31bfc088,
   0x31c7c090, 0x20da8000, 0x30eec000, 0x31efc018, 0x30eec008, 0x31efc020,
   0x30b6c010, 0x30aec018, 0x30a6c020, 0x30eec028, 0x31efc028, 0x31b7c0a0,
   0x31afc0a8, 0x31a7c0b0, 0x30dfc028, 0x31dfc0b8, 0x2057c0a0, 0x35580011,
   0x2067c0c0, 0x35680008, 0x46080158, 0x30efc0c0, 0x31efc030, 0x30efc0c8,
   0x31efc038, 0x3037c0d0, 0x34500022, 0x60000050, 0x205a8000, 0x34500006,
   0x60010036, 0x30aa8008]

def genericCode : List Nat :=
  [0x20ffff60, 0x310fc000, 0x3167c010, 0x311fc018, 0x3127c020, 0x312fc028,
   0x3137c030, 0x313fc038, 0x3147c040, 0x314fc048, 0x31bfc050, 0x31c7c058,
   0x20da8000, 0x30c6c000, 0x30bec008, 0x304ec010, 0x600000a4, 0x20428000,
   0x600000a4, 0x203a8000, 0x3450003a, 0x60000050, 0x205a8000, 0x3450003b,
   0x60010036, 0x30328008, 0x20560000, 0x600000e0, 0x205a8000, 0x20518000,
   0x600000e0, 0x6000005f, 0x20b28000, 0x40b00036, 0x34300009, 0x20518000,
   0x34580000, 0x6001010a, 0x40500014, 0x3450003c, 0x60000050, 0x205a8000,
   0x3450003b, 0x60010036, 0x302a8008, 0x20560000, 0x600000e0, 0x205a8000,
   0x20514000, 0x600000e0, 0x6000005f, 0x20b28000, 0x2028001c, 0x231d8001,
   0x40180004, 0x20594000, 0x34500004, 0x4607e4ec, 0x3147c060, 0x313fc068,
   0x31bfc070, 0x314fc078, 0x34d80000, 0x31dfc080, 0x3137c088, 0x2057c060,
   0x35580005, 0x2067c090, 0x35680001, 0x460ffee6, 0x30b7c090, 0x30efc010,
   0x31b74000, 0x20574000, 0x35580001, 0x301fc018, 0x3027c020, 0x302fc028,
   0x3037c030, 0x303fc038, 0x3047c040, 0x304fc048, 0x30bfc050, 0x30c7c058,
   0x300fc000, 0x20ffc0a0, 0x48004000, 0x34300000, 0x4607ffcb]

def directBase : List Nat :=
  [0x20ffff90, 0x310fc000, 0x3167c010, 0x314fc018, 0x31bfc020, 0x31c7c028,
   0x20da8000, 0x30c6c000, 0x30bec008, 0x600000a4, 0x204a8000, 0x600000a4,
   0x20b28000, 0x314fc030, 0x31b7c038, 0x31c7c040, 0x31bfc048, 0x34d80009,
   0x31dfc050, 0x34d80009, 0x31dfc058, 0x2057c030, 0x35580005, 0x2067c060,
   0x35680001, 0x460ffeb9, 0x30afc060, 0x30efc010, 0x31af4000, 0x20574000,
   0x35580001, 0x304fc018, 0x30bfc020, 0x30c7c028, 0x300fc000, 0x20ffc070,
   0x48004000]

def directQuote : List Nat :=
  [0x20ffff90, 0x310fc000, 0x3167c010, 0x314fc018, 0x31bfc020, 0x31c7c028,
   0x20da8000, 0x30c6c000, 0x30bec008, 0x600000a4, 0x204a8000, 0x600000a4,
   0x20b28000, 0x314fc030, 0x31b7c038, 0x31c7c040, 0x31bfc048, 0x34d80009,
   0x31dfc050, 0x34d80000, 0x31dfc058, 0x2057c030, 0x35580005, 0x2067c060,
   0x35680001, 0x460ffe94, 0x30afc060, 0x30efc010, 0x31af4000, 0x20574000,
   0x35580001, 0x304fc018, 0x30bfc020, 0x30c7c028, 0x300fc000, 0x20ffc070,
   0x48004000]

def program (pc : Nat) : Option Nat :=
  if pc < 6758 then FillPayments.program pc
  else if pc < 6802 then directionCode[pc-6758]?
  else if pc < 6971 then none
  else if pc < 7060 then genericCode[pc-6971]?
  else if pc < 7097 then directBase[pc-7060]?
  else directQuote[pc-7097]?

def start (pc : Nat) : State := ⟨pc,fun i =>
    match i with
    | 1 => .link
    | 10 => .arguments
    | 12 => .external
    | 31 => .addr 304
    | _ => if [2,3,4,5,6,7,8,9,23,24].contains i then .saved i else .missing,
  fun _ => .missing,[],false⟩

structure Request where
  target : Nat
  args : List Cell
  deriving DecidableEq, Repr

inductive Result where
  | refused (code : Nat)
  | called (req : Request) (answer : Cell)
  | ready (req : Request) (handle cursor : Cell)
  deriving DecidableEq, Repr

structure Frame where
  vm : State
  request : Option Request := none

/-- The input and output tables must fit the frame and be disjoint.
    Drop every register whose preservation the caller cannot rely on. -/
def call (s : State) (target : Nat) : Option Frame := do
  let .addr a := reg s 10 | none
  let .raw count := reg s 11 | none
  let .addr b := reg s 12 | none
  let .raw slots := reg s 13 | none
  let .addr sp := reg s 31 | none
  let result ← match target,count,slots with
    | 6758,6,1 => some [Input.paid]
    | 7134,4,3 => some [Input.used,.paid,.fills]
    | _,_,_ => none
  if sp > a || a % 8 != 0 || a+8*count > b || b % 8 != 0 || b+8*slots > 304 then none
  let req := Request.mk target ((List.range count).map fun i => s.memory (a+8*i))
  let m := result.zipIdx.foldl (fun mem (v,i) => replace mem (b+8*i) (.data v)) s.memory
  let r := fun i => if [2,3,4,5,6,7,8,9,23,24,31].contains i then reg s i else Cell.missing
  return ⟨{s with regs := r, memory := m},some req⟩

def plain (s : State) (w : Nat) (args : List Input) (base quote : Bool) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .immediate 0x30 x y z =>
    if reg s y = .arguments then
      if z < 0 ∨ z.toNat % 8 ≠ 0 then none
      return put t x (.data (← args[z.toNat/8]?))
  | .literal 0x35 x 5 => return put t x (.raw 6)
  | .syscall 0xa4 => return put t 10 (.data .actor)
  | .syscall 0x50 =>
    if reg s 10 = .lit 34 then return put t 10 (.recVal .active)
  | .syscall 0x10036 =>
    if reg s 10 = .lit 6 ∧ reg s 11 = .recVal .active then
      return put t 10 (.decoded .active)
  | .syscall 0x5f =>
    if reg s 11 ≠ .data .suppliedAsset then none
    let same ← match reg s 10 with
      | .data .base => some base
      | .data .quote => some quote
      | _ => none
    return put t 10 (.raw same.toNat)
  | .syscall 0x1010a =>
    if reg s 11 ≠ .lit 0 then none
    match reg s 10 with
    | .lit 0 => return put t 10 (.raw 1)
    | .lit 9 => return put t 10 (.raw 0)
    | _ => none
  | _ => pure ()
  move s w ⟨false,false,false,false,false⟩

def step (f : Frame) (w : Nat) (args : List Input) (base quote : Bool) : Option Frame := do
  let s := f.vm
  if let some (.jal 1 d) := CodeC10Word.decode w then
    if f.request.isSome then none
    let target ← FillPayments.relative s.pc d
    return ← call {s with pc := s.pc + 1} target
  return {f with vm := ← plain s w args base quote}

/-- All locations required at payment entry except the cursor, which
    the posting loop initializes at 144. Other memory is unconstrained. -/
def saved (s : State) : Bool :=
  [80,96,104,112,120,128,136,152,160,168,176,184,192,200,208,216,224].all
    (fun i => s.memory i == FillPayments.initial.memory i)

def execute (programAt : Nat → Option Nat) (args : List Input)
    (base quote : Bool) (f : Frame) : Nat → Option Result
  | 0 => none
  | n+1 => do
    let s := f.vm
    if s.effects ≠ [] ∨ s.savedCursor then none
    if s.pc = 6802 then
      if reg s 31 ≠ .addr 80 ∨ !saved s then none
      return .ready (← f.request) (reg s 6) (reg s 21)
    let w ← programAt s.pc
    if w = 0x60000004 then
      let .raw code := reg s 11 | none
      if f.request.isSome ∨ reg s 10 ≠ .lit 4 ∨
          ![12,13,14,15].all (fun i => reg s i == .raw 0) then none
      return .refused code
    if w = 0x48004000 then
      if reg s 31 ≠ .addr 304 ∨ reg s 1 ≠ .link ∨ reg s 10 ≠ .external ∨
          reg s 11 ≠ .raw 1 ∨
          ![2,3,4,5,6,7,8,9,23,24].all (fun i => reg s i == .saved i) then none
      return .called (← f.request) (s.memory 304)
    execute programAt args base quote (← step f w args base quote) n

def directionArgs : List Input := [.trader,.recipient,.suppliedAmount,.minimum,.requireFull,.direction]

def run (code : Nat → Option Nat) (pc : Nat) (base quote : Bool) :=
  let args := match pc with
    | 6758 => directionArgs
    | 6971 => [.suppliedAsset,.suppliedAmount,.minimum]
    | _ => [.suppliedAmount,.minimum]
  execute code args base quote ⟨start pc,none⟩ 128

def select (full base : Bool) : Result :=
  .called ⟨6758,[.data .actor,.data .actor,.data .suppliedAmount,.data .minimum,
    .lit (if full then 9 else 0),.lit (if base then 9 else 0)]⟩ (.data .paid)

def request : Request :=
  ⟨7134,[.data .suppliedAmount,.data .minimum,.data .requireFull,.data .direction]⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

theorem prologue :
    run program 6758 false false = some (.ready request (.data .fills) (.data .active)) := by
  decide

theorem directional (b : Bool) :
    run program (if b then 7060 else 7097) false false = some (select true b) := by
  cases b <;> decide

theorem generic (base quote : Bool) :
    run program 6971 base quote =
      some (if base || quote then select false base else .refused 28) := by
  cases base <;> cases quote <;> decide

end SoraSwap.FillEntry
