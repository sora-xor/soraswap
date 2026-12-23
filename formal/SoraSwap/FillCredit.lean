/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillPosting

/-!
Baseline credit_bin_fee and its three private getters. Symbols identify
the original key, fee, side and the exact source slots of stored values.
The numeric, state codec, path and heap primitives remain host assumptions.
-/
namespace SoraSwap.FillCredit

def creditCode : List Nat :=
  [0x20ffff80, 0x310fc000, 0x3167c010, 0x312fc018, 0x3137c020, 0x313fc028,
   0x3147c030, 0x314fc038, 0x31bfc040, 0x31c7c048, 0x20da8000, 0x30c6c000,
   0x30bec008, 0x304ec010, 0x2055c000, 0x34580025, 0x6001014a, 0x40500007,
   0x20b00000, 0x30efc010, 0x31b74000, 0x20574000, 0x35580001, 0x46000065,
   0x31c7c060, 0x2057c060, 0x35580001, 0x2067c068, 0x35680001, 0x460ffd4f,
   0x3047c068, 0x20380002, 0x2055c000, 0x205a0000, 0x2069c000, 0x34600029,
   0x20700000, 0x60010149, 0x20328000, 0x20524000, 0x34580009, 0x6001010a,
   0x4050002c, 0x31c7c060, 0x2057c060, 0x35580001, 0x2067c068, 0x3568000d,
   0x460802bc, 0x30b7c068, 0x304fc070, 0x20558000, 0x205dc000, 0x20600000,
   0x20680000, 0x20700000, 0x60010143, 0x20428000, 0x20524000, 0x20598000,
   0x60010122, 0x203a8000, 0x31c7c050, 0x34500006, 0x205fc050, 0x20600001,
   0x60010035, 0x205a8000, 0x3450002f, 0x60000056, 0x202a8000, 0x3147c050,
   0x313fc058, 0x34500030, 0x205fc050, 0x20600002, 0x60010035, 0x205a8000,
   0x20514000, 0x60000051, 0x20b00000, 0x30efc010, 0x31b74000, 0x20574000,
   0x35580001, 0x46000027, 0x31c7c060, 0x2057c060, 0x35580001, 0x2067c068,
   0x3568000d, 0x460802cf, 0x30b7c068, 0x304fc070, 0x20558000, 0x205dc000,
   0x20600000, 0x20680000, 0x20700000, 0x60010143, 0x20428000, 0x20524000,
   0x20598000, 0x60010122, 0x20ba8000, 0x31c7c050, 0x34500006, 0x205fc050,
   0x20600001, 0x60010035, 0x205a8000, 0x34500031, 0x60000056, 0x20c28000,
   0x3147c050, 0x31bfc058, 0x34500030, 0x205fc050, 0x20600002, 0x60010035,
   0x205a8000, 0x20560000, 0x60000051, 0x4607ffd5, 0x302fc018, 0x3037c020,
   0x303fc028, 0x3047c030, 0x304fc038, 0x30bfc040, 0x30c7c048, 0x300fc000,
   0x20ffc080, 0x48004000]
def supplyCode : List Nat :=
  [0x20ffffd0, 0x3167c008, 0x314fc010, 0x31bfc018, 0x31c7c020, 0x20da8000,
   0x30c6c000, 0x31c7c028, 0x34500006, 0x205fc028, 0x20600001, 0x60010035,
   0x205a8000, 0x34500015, 0x60000056, 0x60000050, 0x20c28000, 0x20b00000,
   0x0fae2c00, 0x40a8001a, 0x205e0000, 0x34500013, 0x60010036, 0x30c28008,
   0x20b80010, 0x2055c000, 0x600000f0, 0x20b28000, 0x20a80001, 0x31ad8000,
   0x31c58008, 0x20ad8000, 0x30b54000, 0x40b00014, 0x30b54008, 0x20a58000,
   0x30efc008, 0x31a74000, 0x20574000, 0x35580001, 0x304fc010, 0x30bfc018,
   0x30c7c020, 0x20ffc030, 0x48004000, 0x20c00010, 0x20560000, 0x600000f0,
   0x20b28000, 0x20980000, 0x319d8000, 0x20ad8000, 0x4607ffec, 0x34a00025,
   0x4607ffee]
def baseGetter : List Nat :=
  [0x20ffffd0, 0x3167c008, 0x314fc010, 0x31bfc018, 0x31c7c020, 0x20da8000,
   0x30c6c000, 0x31c7c028, 0x34500006, 0x205fc028, 0x20600001, 0x60010035,
   0x205a8000, 0x3450002f, 0x60000056, 0x60000050, 0x20c28000, 0x20b00000,
   0x0fae2c00, 0x40a80020, 0x205e0000, 0x34500030, 0x60010036, 0x20b28000,
   0x30c58008, 0x30bd8010, 0x20480018, 0x20524000, 0x600000f0, 0x20b28000,
   0x20a80001, 0x31ad8000, 0x31c58008, 0x31bd8010, 0x20ad8000, 0x30b54000,
   0x40b00017, 0x30b54008, 0x30a54010, 0x209d8000, 0x20b50000, 0x30efc008,
   0x319f4000, 0x31b74008, 0x20574000, 0x3558000d, 0x304fc010, 0x30bfc018,
   0x30c7c020, 0x20ffc030, 0x48004000, 0x20c00018, 0x20560000, 0x600000f0,
   0x20a28000, 0x20900000, 0x31950000, 0x20ad0000, 0x4607ffe9, 0x34980025,
   0x34b0003f, 0x4607ffec]
def quoteGetter : List Nat :=
  [0x20ffffd0, 0x3167c008, 0x314fc010, 0x31bfc018, 0x31c7c020, 0x20da8000,
   0x30c6c000, 0x31c7c028, 0x34500006, 0x205fc028, 0x20600001, 0x60010035,
   0x205a8000, 0x34500031, 0x60000056, 0x60000050, 0x20c28000, 0x20b00000,
   0x0fae2c00, 0x40a80020, 0x205e0000, 0x34500030, 0x60010036, 0x20b28000,
   0x30c58008, 0x30bd8010, 0x20480018, 0x20524000, 0x600000f0, 0x20b28000,
   0x20a80001, 0x31ad8000, 0x31c58008, 0x31bd8010, 0x20ad8000, 0x30b54000,
   0x40b00017, 0x30b54008, 0x30a54010, 0x209d8000, 0x20b50000, 0x30efc008,
   0x319f4000, 0x31b74008, 0x20574000, 0x3558000d, 0x304fc010, 0x30bfc018,
   0x30c7c020, 0x20ffc030, 0x48004000, 0x20c00018, 0x20560000, 0x600000f0,
   0x20a28000, 0x20900000, 0x31950000, 0x20ad0000, 0x4607ffe9, 0x34980025,
   0x34b0003f, 0x4607ffec]

inductive Supply where
  | absent | zero | positive
  deriving DecidableEq

structure Conditions where
  feeZero : Bool
  baseInput : Bool
  shares : Supply
  potPresent : Bool

inductive Table where
  | shares | base | quote
  deriving DecidableEq, Repr

def selected (baseInput : Bool) : Table := if baseInput then .base else .quote

/-- Every path requires the caller's encoded key. In a store, each source
    is the old value's table, or none for the corresponding typed zero.
    The two increases have separate provenance checks before encoding. -/
inductive Access where
  | read (t : Table)
  | store (t : Table) (pot growth : Option Table)
  deriving DecidableEq, Repr

inductive Outcome where
  | returned (log : List Access)
  | zeroDivisor (log : List Access)
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat)
  | addr (p : Nat)
  | heap (size : Nat)
  | saved (i : Nat)
  | lit (i : Nat)
  | name (t : Table)
  | key | fee | direction | encodedKey
  | path (t : Table)
  | record (t : Table)
  | decoded (t : Table)
  | quantity (src : Option Table)
  | growth (src : Option Table)
  | increment
  | increased (src : Option Table)
  | accrued (src : Option Table)
  | pair (pot growth : Option Table)
  | missing
  deriving DecidableEq

structure State where
  pc : Nat
  regs : Nat → Cell
  memory : Nat → Cell
  log : List Access := []
  fault : Bool := false

/-- Offsets from the deepest stack frame. The getter uses 48 bytes,
    credit_bin_fee 128, then swap_direction 224. The ABI arguments at
    160 and result at 192 in the caller are exactly those in FillPosting. -/
def initial : State :=
  { pc := 2304
    regs := fun i => match i with
      | 1 => .raw 6867
      | 10 => .addr 336
      | 11 => .raw 3
      | 12 => .addr 368
      | 13 => .raw 1
      | 31 => .addr 176
      | _ => .saved i
    memory := fun i => match i with
      | 336 => .key
      | 344 => .fee
      | 352 => .direction
      | _ => .missing }

def reg (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.regs i

def put (s : State) (i : Nat) (v : Cell) : State :=
  {s with regs := fun j => if j = i then v else s.regs j}

def word : Nat → Option Nat
  | 1 => some 1
  | 13 => some 2
  | _ => none

def literal : Nat → Option Cell
  | 6 => some (.lit 6)
  | 9 => some (.lit 9)
  | 19 => some (.lit 19)
  | 21 => some (.name .shares)
  | 41 => some (.lit 41)
  | 37 => some (.quantity none)
  | 47 => some (.name .base)
  | 48 => some (.lit 48)
  | 49 => some (.name .quote)
  | 63 => some (.growth none)
  | _ => none

def numeric (s : State) (v : Cell) := put (put s 10 v) 11 (.raw 0)

def dispatch (s : State) (number : Nat) (c : Conditions) : Option State := do
  let a := reg s 10
  let b := reg s 11
  match number with
  | 0x1014a =>
    if a = .fee ∧ b = .quantity none then return put s 10 (.raw c.feeZero.toNat)
    none
  | 0x1010a =>
    if a = .direction ∧ b = .lit 9 then return put s 10 (.raw c.baseInput.toNat)
    none
  | 0x10149 =>
    -- Quantity ratio, Int scale 28, Floor tag 2, trap on domain failure.
    if a ≠ .fee ∨ reg s 12 ≠ .lit 41 ∨ reg s 13 ≠ .raw 2 ∨ reg s 14 ≠ .raw 0 then none
    else match b with
      | .quantity none => return {s with fault := true}
      | .quantity (some .shares) =>
        if c.shares = .positive then return numeric s .increment
        else return {s with fault := true}
      | _ => none
  | 0x10143 =>
    let .quantity src := a | none
    if b = .fee ∧ reg s 12 = .raw 0 ∧ reg s 13 = .raw 0 ∧ reg s 14 = .raw 0 then
      return numeric s (.increased src)
    none
  | 0x10122 =>
    let .growth src := a | none
    if b = .increment ∧ reg s 12 = .raw 0 ∧ reg s 13 = .raw 0 ∧ reg s 14 = .raw 0 then
      return numeric s (.accrued src)
    none
  | 0x10035 =>
    let .addr p := b | none
    if a = .lit 6 ∧ reg s 12 = .raw 1 ∧ s.memory p = .key then return put s 10 .encodedKey
    if a = .lit 48 ∧ reg s 12 = .raw 2 then
      let .increased i := s.memory p | none
      let .accrued j := s.memory (p+8) | none
      return put s 10 (.pair i j)
    none
  | 0x56 =>
    let .name t := a | none
    if b = .encodedKey then return put s 10 (.path t)
    none
  | 0x50 =>
    let .path t := a | none
    let present := if t = .shares then decide (c.shares ≠ .absent) else c.potPresent
    let v := if present then Cell.record t else Cell.raw 0
    return put {s with log := s.log ++ [.read t]} 10 v
  | 0x10036 =>
    let .record t := b | none
    if a = .lit (if t = .shares then 19 else 48) then return put s 10 (.decoded t)
    none
  | 0x51 =>
    let .path t := a | none
    let .pair i j := b | none
    if t ≠ .shares then return {s with log := s.log ++ [.store t i j]}
    none
  | 0xf0 =>
    let .raw size := a | none
    if (size = 16 ∨ size = 24) ∧ s.memory (400+2*size) = .missing then
      return put s 10 (.heap size)
    none
  | _ => none

/-- The disjoint option records use abstract addresses 432,440 and
    448,456,464 in distinct allocations. -/
def effective (v : Cell) (d : Nat) : Option Nat := do
  if d % 8 ≠ 0 ∨ 128 ≤ d then none
  else match v with
    | .addr p => if p % 8 = 0 ∧ p+d < 400 then some (p+d) else none
    | .heap n => if d < n then some (400+2*n+d) else none
    | _ => none

def relative (p : Nat) (delta : Int) : Option Nat :=
  let z := Int.ofNat p + delta
  if z < 0 then none else some z.toNat

def program (pc : Nat) : Option Nat :=
  if pc < 1644 then none else if pc < 1699 then supplyCode[pc-1644]?
  else if pc < 2304 then none else if pc < 2438 then creditCode[pc-2304]?
  else if pc < 3052 then none else if pc < 3114 then baseGetter[pc-3052]?
  else quoteGetter[pc-3114]?

def move (s : State) (w : Nat) (c : Conditions) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .three 0x0f x y z =>
    let .raw 0 := reg s z | none
    match reg s y with
    | .record _ => return put t x (.raw 1)
    | .raw 0 => return put t x (.raw 0)
    | _ => none
  | .immediate 0x20 x y z =>
    if z = 0 then return put t x (reg s y)
    if y = 0 ∧ 0 ≤ z then return put t x (.raw z.toNat)
    let .addr p := reg s y | none
    return put t x (.addr (← relative p z))
  | .immediate 0x30 x y z =>
    if z < 0 then none else
    match reg s y with
    | .decoded u =>
      if z = 8 then return put t x (.quantity (some u))
      if z = 16 ∧ u ≠ .shares then return put t x (.growth (some u))
      none
    | p =>
      let v := s.memory (← effective p z.toNat)
      if v = .missing then none else some (put t x v)
  | .store y x z =>
    if z < 0 then none else
    let i ← effective (reg s x) z.toNat
    -- Exclude all writes to the caller frame except its result word.
    if 176 ≤ i ∧ i < 400 ∧ i ≠ 368 then none
    else return {t with memory := fun j => if i = j then reg s y else s.memory j}
  | .literal 0x34 x imm => return put t x (← literal imm)
  | .literal 0x35 x imm => return put t x (.raw (← word imm))
  | .branch 0x40 x y z =>
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if a = b then return {t with pc := ← relative s.pc z}
    return t
  | .jal x delta =>
    let target ← relative s.pc delta
    let u := {t with pc := target}
    if x = 0 then return u
    if x = 1 ∧ (target = 1644 ∨ target = 3052 ∨ target = 3114) ∧
        reg s 31 = .addr 48 ∧ reg s 10 = .addr 144 ∧ reg s 11 = .raw 1 ∧
        reg s 12 = .addr 152 ∧ reg s 13 = .raw (if target = 1644 then 1 else 2) ∧
        s.memory 144 = .key then return put u 1 (.raw t.pc)
    none
  | .immediate 0x48 0 1 0 =>
    let .raw target := reg s 1 | none
    if (target = 2334 ∨ target = 2353 ∨ target = 2396) ∧
        reg s 31 = .addr 48 ∧ reg s 10 = .addr 152 ∧
        reg s 11 = .raw (if target = 2334 then 1 else 2) then return {t with pc := target}
    none
  | .syscall id => dispatch t id c
  | _ => none

def finish (s : State) : Option Outcome :=
  if reg s 31 = .addr 176 ∧ reg s 1 = .raw 6867 ∧
      reg s 10 = .addr 368 ∧ reg s 11 = .raw 1 ∧ s.memory 368 = .raw 0 ∧
      [2,3,4,5,6,7,8,9,23,24].all (fun i => reg s i == .saved i) then
    some (.returned s.log) else none

def run (c : Conditions) (code : Nat → Option Nat) (s : State) :
    Nat → Option Outcome
  | 0 => none
  | fuel+1 => do
    if s.fault then return .zeroDivisor s.log
    let w ← code s.pc
    if w = 0x48004000 ∧ reg s 1 = .raw 6867 then finish s
    else run c code (← move s w c) fuel

def expected (c : Conditions) : Outcome :=
  if c.feeZero then .returned []
  else if c.shares ≠ .positive then .zeroDivisor [.read .shares]
  else
    let side := selected c.baseInput
    let src := if c.potPresent then some side else none
    .returned [.read .shares,.read side,.store side src src]

set_option maxRecDepth 70000 in
set_option maxHeartbeats 12000000 in
theorem trace (c : Conditions) :
    run c program initial 256 = some (expected c) := by
  obtain ⟨a,b,d,e⟩ := c
  cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel

open SwapExecution (Write)
open SwapFees (Inventory Sides)

def supply (b : BinLedger.Bin) (present : Bool) : Supply :=
  if present then if b.total = 0 then .zero else .positive else .absent

def conditions (w : Write) (dir : Bool) (s : Inventory)
    (hasShares hasPot : Bool) : Conditions :=
  ⟨decide (w.fee = 0),dir,supply (s w.key dir) hasShares,hasPot⟩

theorem free (w : Write) (dir : Bool) (s : Inventory) (shares pot : Bool)
    (zero : w.fee = 0) :
    run (conditions w dir s shares pot) program initial 256 = some (.returned []) := by
  rw [trace]
  simp [expected, conditions, zero]

theorem rejected (w : Write) (dir : Bool) (s : Inventory) (shares pot : Bool)
    (fee : w.fee ≠ 0) (empty : shares = false ∨ (s w.key dir).total = 0) :
    run (conditions w dir s shares pot) program initial 256 =
      some (.zeroDivisor [.read .shares]) := by
  rw [trace]
  rcases empty with rfl | h
  · simp [expected, conditions, supply, fee]
  · cases shares <;> simp [expected, conditions, supply, fee, h]

def side : Table → Option Bool
  | .base => some true
  | .quote => some false
  | .shares => none

def old (s : Sides) (field : BinLedger.Bin → Nat) : Option Table → Option Nat
  | none => some 0
  | some t => do return field (s (← side t))

/-- Evaluate the store operands in the fee model's units at any observed
    key. Only the two successful numeric add instructions can supply the
    pair to the encoder, with one scale-28 floor per credit. -/
def applyAt (w : Write) (k : Int) (s : Sides) : Access → Option Sides
  | .read _ => some s
  | .store t p g => do
    let dst ← side t
    let pot ← old s BinLedger.Bin.pot p
    let growth ← old s BinLedger.Bin.growth g
    return fun a => if w.key = k ∧ a = dst then
        { s a with pot := pot + w.fee, growth := growth + w.fee * 10^28 / (s dst).total }
      else s a

def project (w : Write) (dir : Bool) (k : Int) (s : Inventory)
    (hasShares hasPot : Bool) : Option Sides := do
  let .returned log ← run (conditions w dir s hasShares hasPot) program initial 256 | none
  log.foldlM (applyAt w k) (s k)

def faithful (b : BinLedger.Bin) (hasPot : Bool) : Prop :=
  hasPot = false → b.pot = 0 ∧ b.growth = 0

/-- Discharge the private-call action in the posting model. For a zero
    fee neither a share record nor a pot record is needed. -/
theorem refines (w : Write) (dir : Bool) (k : Int) (s : Inventory)
    (shares pot : Bool)
    (ok : w.fee = 0 ∨ (shares = true ∧ 0 < (s w.key dir).total ∧ faithful (s w.key dir) pot)) :
    project w dir k s shares pot =
      FillPosting.applyAt w dir k (s k) (.call 2304 .key .fee .direction) := by
  unfold project
  rw [trace]
  by_cases fee : w.fee = 0
  · simp [expected,conditions,fee,FillPosting.applyAt,FillPosting.value,
      SwapFees.Allocation.credit,List.foldlM]
  obtain ⟨rfl,live,read⟩ := ok.resolve_left fee
  have positive := Nat.ne_of_gt live
  simp [expected,conditions,fee,supply,positive,FillPosting.applyAt,FillPosting.value,
    SwapFees.Allocation.credit,List.foldlM,applyAt]
  by_cases same : w.key = k
  · subst k
    cases pot
    · obtain ⟨hp,hg⟩ := read rfl
      cases dir <;> simp [selected,side,old] at hp hg ⊢ <;>
        funext a <;> cases a <;> simp [hp,hg]
    · cases dir <;> simp [selected,side,old] <;> funext a <;> cases a <;> simp
  · cases dir <;> cases pot <;> simp [selected,side,old,same]


def reserved (w : Write) (s : Inventory) : Inventory :=
  fun k a => if w.key = k then {s k a with reserve := if a then w.base else w.quoteReserve}
             else s k a

/-- Observe the compiled fee slice after the preceding two reserve stores. -/
theorem row (w : Write) (dir : Bool) (k : Int) (s : Inventory) (pot : Bool)
    (live : 0 < (s w.key dir).total) (read : faithful (s w.key dir) pot) :
    project w dir k (reserved w s) true pot =
      (FillPosting.row w dir k (s k)).map Prod.snd := by
  have eq : reserved w s w.key dir =
      {s w.key dir with reserve := if dir then w.base else w.quoteReserve} := by simp [reserved]
  rw [refines, FillPosting.posting]
  · simp [FillPosting.applyAt,FillPosting.value]
    funext a
    by_cases h : w.key = k <;> cases dir <;> cases a <;>
      simp [h,reserved,SwapFees.Allocation.write]
  · rw [eq]
    exact Or.inr ⟨rfl,live,read⟩

/-- For an actual modeled fill, the linked books and swap report supply
    the positivity premise. The observed result has the exact pot and
    growth, retained remainder, solvency and frame in SwapFees.Credited. -/
theorem funded {p : SwapExecution.Pool} {amount minOut used paid : Nat}
    {full : Bool} {s : Inventory} (linked : SwapFees.Linked p s)
    (report : SwapExecution.Report p amount minOut used paid full)
    (w : Write) (mem : w ∈ SwapExecution.posted p amount)
    (pot : Bool) (read : faithful (s w.key p.cfg.baseInput) pot) :
    let dir := p.cfg.baseInput
    ∃ after, project w dir w.key (reserved w s) true pot = some after ∧
      after = SwapFees.post p amount s w.key ∧
      SwapFees.Credited (s w.key dir) (s w.key (!dir)) (after dir) (after (!dir)) w.fee := by
  have credit := SwapFees.credited linked report w mem
  refine ⟨SwapFees.post p amount s w.key, ?_, rfl, credit⟩
  rw [row w _ _ _ _ credit.live read,FillPosting.posting]
  simp [SwapFees.post,SwapFees.once report.unique mem]

end SoraSwap.FillCredit
