/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillPosting

/-!
The DLMM swap's two asset calls and the compiled move_asset_if_needed
guard. Model the admitted C10 image with fixed frame inputs.
-/
namespace SoraSwap.FillPayments

def debitCode : List Nat :=
  [0x30e7c040, 0x31e7c098, 0x34500006, 0x205fc098, 0x20600001, 0x60010035,
   0x205a8000, 0x34500022, 0x60000051, 0x34580009, 0x3057c028, 0x6001010a,
   0x40500047, 0x3450003a, 0x60000050, 0x205a8000, 0x3450003b, 0x60010036,
   0x30aa8008, 0x20c54000, 0x34580009, 0x3057c028, 0x6001010a, 0x40500044,
   0x3450003c, 0x60000050, 0x205a8000, 0x3450003b, 0x60010036, 0x30aa8008,
   0x20bd4000, 0x3450000f, 0x60000050, 0x205a8000, 0x34500010, 0x60010036,
   0x30aa8008, 0x30dfc018, 0x31dfc0a0, 0x31afc0a8, 0x31c7c0b0, 0x30dfc030,
   0x31dfc0b8, 0x2057c0a0, 0x35580011, 0x2067c0c0, 0x35680001, 0x460ff59a,
   0x3450000f, 0x60000050, 0x205a8000, 0x34500010, 0x60010036, 0x30aa8008,
   0x31afc0a0, 0x30dfc020, 0x31dfc0a8, 0x31bfc0b0, 0x30dfc038, 0x31dfc0b8,
   0x2057c0a0, 0x35580011, 0x2067c0c0, 0x35680001, 0x460ff589, 0x30efc010,
   0x30dfc038, 0x31df4000, 0x20574000, 0x35580001]
def alternatives : List Nat :=
  [0x3450003c, 0x60000050, 0x205a8000, 0x3450003b, 0x60010036, 0x30aa8008,
   0x20c54000, 0x4607ffba, 0x3450003a, 0x60000050, 0x205a8000, 0x3450003b,
   0x60010036, 0x30aa8008, 0x20bd4000, 0x4607ffbd]
def moveCode : List Nat :=
  [0x20ffffb0, 0x3167c008, 0x312fc010, 0x3137c018, 0x313fc020, 0x3147c028,
   0x314fc030, 0x31bfc038, 0x31c7c040, 0x20da8000, 0x30c6c000, 0x30bec008,
   0x304ec010, 0x3046c018, 0x20520000, 0x34580025, 0x6001014e, 0x40500025,
   0x20560000, 0x600000e0, 0x205a8000, 0x2055c000, 0x600000e0, 0x6000005f,
   0x20b28000, 0x23ad8001, 0x2038002c, 0x232d4001, 0x40280004, 0x2059c000,
   0x34500004, 0x4607efa0, 0x20380000, 0x20560000, 0x205dc000, 0x20624000,
   0x206a0000, 0x2071c000, 0x600000e0, 0x207a8000, 0x2052c000, 0x600000e0,
   0x205a8000, 0x20530000, 0x600000e0, 0x20628000, 0x20534000, 0x600000e0,
   0x206a8000, 0x20538000, 0x600000e0, 0x20728000, 0x2053c000, 0x6000002c,
   0x20b00000, 0x30efc008, 0x31b74000, 0x20574000, 0x35580001]

def abortCode : List Nat :=
  [0x600000e0, 0x20600000, 0x20680000, 0x20700000, 0x20780000, 0x60000004]
def moveReturn : List Nat :=
  [0x302fc010, 0x3037c018, 0x303fc020, 0x3047c028, 0x304fc030, 0x30bfc038,
   0x30c7c040, 0x20ffc050, 0x48004000]
def debitReturn : List Nat :=
  [0x3017c048, 0x301fc050, 0x3027c058, 0x302fc060, 0x3037c068, 0x303fc070,
   0x3047c078, 0x304fc080, 0x30bfc088, 0x30c7c090, 0x300fc000, 0x20ffc0e0,
   0x48004000]

inductive Input where
  | trader | vault | recipient | base | quote | used | paid | direction | cursor
  | suppliedAsset | suppliedAmount | minimum | requireFull | actor | fills | active
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat)
  | addr (offset : Nat)
  | data (x : Input)
  | lit (i : Nat)
  | recVal (x : Input)
  | decoded (x : Input)
  | saved (register : Nat)
  | arguments | negative (n : Nat)
  | external
  | link
  | missing
  deriving DecidableEq, Repr

structure Leg where
  src : Input
  dst : Input
  asset : Input
  units : Input
  deriving DecidableEq, Repr

structure Conditions where
  baseInput : Bool
  debit : Bool
  payout : Bool
  sameIn : Bool
  sameOut : Bool

inductive Outcome where
  | returned (legs : List Leg) (result : Input)
  | refused (prior : List Leg)
  deriving DecidableEq, Repr

/-- Coordinates relative to the bottom of the private helper's frame.
    The parent starts at 80. The 224-byte frame ends at 304. -/
structure State where
  pc : Nat
  regs : Nat → Cell
  memory : Nat → Cell
  effects : List Leg := []
  savedCursor : Bool := false

def initial : State :=
  ⟨6872,(fun i => if i = 31 then .addr 80 else .missing),fun i =>
     match i with
     | 80 => .link
     | 96 => .external
     | 104 => .data .trader
     | 112 => .data .recipient
     | 120 => .data .direction
     | 128 => .data .used
     | 136 => .data .paid
     | 144 => .data .cursor
     | 152 => .saved 2
     | 160 => .saved 3
     | 168 => .saved 4
     | 176 => .saved 5
     | 184 => .saved 6
     | 192 => .saved 7
     | 200 => .saved 8
     | 208 => .saved 9
     | 216 => .saved 23
     | 224 => .saved 24
     | _ => .missing,[],false⟩

def reg (s : State) (k : Nat) : Cell := if k = 0 then .raw 0 else s.regs k
def replace (m : Nat → Cell) (k : Nat) (v : Cell) := fun i => if i = k then v else m i
def put (s : State) (k : Nat) (v : Cell) : State :=
  {s with regs := replace s.regs k v}

def literal (i : Nat) : Option Nat :=
  match i with
  | 17 => some 4
  | _ => FillPosting.word i

def relative (p : Nat) (delta : Int) : Option Nat :=
  let z := Int.ofNat p + delta
  if z < 0 then none else some z.toNat

def effective (c : Cell) (delta : Int) : Option Nat := do
  let .addr p := c | none
  let q ← relative p delta
  if q % 8 = 0 ∧ q < 304 then some q else none

def dispatch (s : State) (number : Nat) (c : Conditions) : Option State := do
  let a := reg s 10
  let b := reg s 11
  match number with
  | 0x10035 =>
    if a = .lit 6 ∧ b = .addr 232 ∧ reg s 12 = .raw 1 ∧ s.memory 232 = .data .cursor then
      return put s 10 (.recVal .cursor)
    none
  | 0x51 =>
    if a = .lit 34 ∧ b = .recVal .cursor then return {s with savedCursor := true}
    none
  | 0x1010a =>
    if a = .data .direction ∧ b = .lit 9 then return put s 10 (.raw (c.baseInput.toNat))
    none
  | 0x50 =>
    let x ← match a with
      | .lit 58 => some Input.base
      | .lit 60 => some Input.quote
      | .lit 15 => some Input.vault
      | _ => none
    return put s 10 (.recVal x)
  | 0x10036 =>
    let .recVal x := b | none
    if a = .lit (if x = .vault then 16 else 59) then return put s 10 (.decoded x)
    none
  | 0x1014e =>
    let flag ← match a,b with
      | .data .used,.lit 37 => some c.debit
      | .data .paid,.lit 37 => some c.payout
      | _,_ => none
    return put s 10 (.raw flag.toNat)
  | 0xe0 =>
    match a with
    | .raw 0 | .data _ | .lit 4 => some s
    | _ => none
  | 0x5f =>
    let same ← match a,b with
      | .data .vault,.data .trader => some c.sameIn
      | .data .recipient,.data .vault => some c.sameOut
      | _,_ => none
    return put s 10 (.raw same.toNat)
  | 0x2c =>
    let .data src := a | none
    let .data dst := b | none
    let .data asset := reg s 12 | none
    let .data units := reg s 13 | none
    let .raw 0 := reg s 14 | none
    return {s with effects := s.effects ++ [⟨src,dst,asset,units⟩]}
  | _ => none

def program (pc : Nat) : Option Nat :=
  if pc < 96 then none else if pc < 102 then abortCode[pc-96]?
  else if pc < 4257 then none else if pc < 4316 then moveCode[pc-4257]?
  else if pc < 4325 then moveReturn[pc-4316]?
  else if pc < 6872 then none else if pc < 6942 then debitCode[pc-6872]?
  else if pc < 6955 then debitReturn[pc-6942]? else alternatives[pc-6955]?

def move (s : State) (w : Nat) (c : Conditions) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .immediate 0x20 x y z =>
    if z = 0 then return put t x (reg s y)
    if y = 0 ∧ 0 ≤ z then return put t x (.raw z.toNat)
    let .addr p := reg s y | none
    return put t x (.addr (← relative p z))
  | .immediate 0x23 x y 1 =>
    let .raw n := reg s y | none
    if n < 2 then return put t x (.raw (1-n))
    none
  | .immediate 0x30 x y z =>
    match reg s y with
    | .decoded v => if z = 8 then some (put t x (.data v)) else none
    | p => return put t x (s.memory (← effective p z))
  | .store value base z =>
    let i ← match reg s base with
      | .external => if z = 0 then some 304 else none
      | p => effective p z
    return {t with memory := replace s.memory i (reg s value)}
  | .literal 0x34 x imm => return put t x (.lit imm)
  | .literal 0x35 x imm => return put t x (.raw (← literal imm))
  | .branch opcode x y z =>
    if opcode ≠ 0x40 ∧ opcode ≠ 0x41 then none else
      let .raw a := reg s x | none
      let .raw b := reg s y | none
      if (a == b) == (opcode == 0x40) then return {t with pc := ← relative s.pc z}
      return t
  | .jal x delta =>
    let target ← relative s.pc delta
    let u := {t with pc := target}
    if x = 0 then return u
    if x = 1 ∧ target = 4257 ∧ reg s 10 = .addr 240 ∧ reg s 11 = .raw 4 ∧
        reg s 12 = .addr 272 ∧ reg s 13 = .raw 1 then return put u 1 (.raw t.pc)
    none
  | .immediate 0x48 0 1 0 =>
    let .raw target := reg s 1 | none
    if reg s 31 = .addr 80 ∧ reg s 10 = .addr 272 ∧
        reg s 11 = .raw 1 ∧ s.memory 272 = .raw 0 then return {t with pc := target}
    none
  | .syscall id => dispatch t id c
  | _ => none

def finish (s : State) : Option Outcome := do
  let .data result := s.memory 304 | none
  if s.savedCursor ∧ reg s 31 = .addr 304 ∧ reg s 1 = .link ∧
      reg s 10 = .external ∧ reg s 11 = .raw 1 ∧
      [2,3,4,5,6,7,8,9,23,24].all (fun i => reg s i == .saved i) then
    some (.returned s.effects result) else none

def refuse (s : State) : Option Outcome :=
  if s.savedCursor ∧ reg s 10 = .lit 4 ∧ reg s 11 = .raw 44 ∧
      [12,13,14,15].all (fun i => reg s i == .raw 0) then
    some (.refused s.effects) else none

def run (c : Conditions) (code : Nat → Option Nat) (s : State) :
    Nat → Option Outcome
  | 0 => none
  | fuel+1 => do
    let w ← code s.pc
    if w = 0x60000004 then refuse s
    else if w = 0x48004000 ∧ reg s 1 = .link then finish s
    else run c code (← move s w c) fuel

def inputLeg (baseIn : Bool) : Leg :=
  ⟨.trader,.vault,if baseIn then .base else .quote,.used⟩

def outputLeg (baseIn : Bool) : Leg :=
  ⟨.vault,.recipient,if baseIn then .quote else .base,.paid⟩

def expected (c : Conditions) : Outcome :=
  if c.debit && c.sameIn then .refused [] else
    let prior := if c.debit then [inputLeg c.baseInput] else []
    if c.payout && c.sameOut then .refused prior else
    .returned (prior ++ if c.payout then [outputLeg c.baseInput] else []) .paid

/- Finite control is exhaustive. The inputs are predicates on the caller
    values, not a bound on the magnitudes or on the possible identities. -/
set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem trace (c : Conditions) :
    run c program initial 256 = some (expected c) := by
  obtain ⟨a,b,d,e,f⟩ := c
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> decide

end SoraSwap.FillPayments
