/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionGrid

/-!
EpochAuction.totals_at_tick from the three inputs through the first-index
option at 5925. Execute the nested unit and tick-price calls on symbolic
handles and interpret their ceiling operations in ledger units. Also check
the return from the published three-word output with preserved save slots.
-/
namespace SoraSwap.AuctionEntry

open AuctionClose.Projection (Grid blank)
open AuctionScan (Table)
open AuctionSettlement (Epoch)
open AuctionSettlement.Projection (unit lot)
open AuctionErrors.Projection (Cause totals clearing)
open AuctionGrid (Image spec)

def unitWords : List Nat :=
  [0x201f1fe0, 0x311f0c08, 0x311f1710, 0x311f1818, 0x201b0a00, 0x30181b00,
   0x20170003, 0x200c1800, 0x200d1700, 0x340a000d, 0x340b000e, 0x200e0000,
   0x62010147, 0x301d1f08, 0x311d0a00, 0x200a1d00, 0x350b0004, 0x30171f10,
   0x30181f18, 0x201f1f20, 0x48000100]
def lotWords : List Nat :=
  [0x201f1fb0, 0x311f0100, 0x311f0c10, 0x311f0718, 0x311f0820, 0x311f0928,
   0x311f1730, 0x311f1838, 0x201b0a00, 0x30181b00, 0x30171b08, 0x30161b10,
   0x311f1640, 0x200a1f40, 0x350b0004, 0x200c1f48, 0x350d0004, 0x4601f720,
   0x30091f48, 0x311f1840, 0x200a1f40, 0x350b0004, 0x200c1f48, 0x350d0004,
   0x46010d0d, 0x30081f48, 0x20180003, 0x200a0900, 0x200b0800, 0x200c1700,
   0x200d1800, 0x200e0000, 0x62010147, 0x20070a00, 0x311f1740, 0x200a1f40,
   0x350b0004, 0x200c1f48, 0x350d0004, 0x4601f70a, 0x30161f48, 0x200a0700,
   0x200b1600, 0x6201014d, 0x410a0002, 0x46000007, 0x301d1f10, 0x341b0027,
   0x311d1b00, 0x200a1d00, 0x350b0004, 0x46000006, 0x301d1f10, 0x311d0700,
   0x200a1d00, 0x350b0004, 0x46000001, 0x30071f18, 0x30081f20, 0x30091f28,
   0x30171f30, 0x30181f38, 0x30011f00, 0x201f1f50, 0x48000100]
def entryWords : List Nat :=
  [0x351a0057, 0x011f1f1a, 0x311f0100, 0x311f0c10, 0x311f0248, 0x311f0350,
   0x311f0458, 0x311f0560, 0x311f0668, 0x311f0770, 0x311f0878, 0x351a0030,
   0x011b1f1a, 0x311b0900, 0x351a0013, 0x011b1f1a, 0x311b1700, 0x351a0024,
   0x011b1f1a, 0x311b1800, 0x201b0a00, 0x30181b00, 0x30171b08, 0x30161b10,
   0x351a0058, 0x011d1f1a, 0x311d1880, 0x311d1788, 0x311d1690, 0x351a003c,
   0x010a1f1a, 0x350b0011, 0x351a0059, 0x010c1f1a, 0x350d0004, 0x4601f2a0,
   0x351a005a, 0x011b1f1a, 0x30091b80, 0x340a003f, 0x60000050, 0x200b0a00,
   0x340a0001, 0x62010036, 0x30080a08, 0x351a005b, 0x011b1f1a, 0x311b0880,
   0x340a0001, 0x351a003b, 0x010b1f1a, 0x200c0001, 0x62010035, 0x200b0a00,
   0x340a0041, 0x60000056, 0x60000050, 0x20080a00, 0x20160000, 0x0f150816,
   0x41150002, 0x460000f0, 0x200b0800, 0x340a0001, 0x62010036, 0x30080a08,
   0x20070010, 0x200a0700, 0x600000f0, 0x20160a00, 0x20150001, 0x31161500,
   0x31160808, 0x20081600]
def absentWords : List Nat :=
  [0x20020010, 0x200a0200, 0x600000f0, 0x20140a00, 0x200c0000, 0x31140c00,
   0x20081400, 0x4600ff16]
def restoreWords : List Nat :=
  [0x30021f48, 0x30031f50, 0x30041f58, 0x30051f60, 0x30061f68, 0x30071f70,
   0x30081f78, 0x351a0030, 0x01091f1a, 0x30090900, 0x351a0013, 0x01171f1a,
   0x30171700, 0x351a0024, 0x01181f1a, 0x30181800, 0x30011f00, 0x351a005d,
   0x011f1f1a, 0x48000100]

def program (pc : Nat) : Option Nat :=
  if pc < 207 then none
  else if pc < 2462 then unitWords[pc-207]?
  else if pc < 5827 then lotWords[pc-2462]?
  else if pc < 5851 then AuctionCrossing.program pc
  else if pc < 6152 then entryWords[pc-5851]?
  else if pc < 6265 then absentWords[pc-6152]?
  else restoreWords[pc-6265]?

inductive Cell where
  | raw (n : Nat) | address (n : Nat) | link (pc : Nat) | saved (r : Nat)
  | literal (i : Nat) | down208 | input | output | tick | base | quote
  | published | decimalTick | price | quoteUnit | baseUnit | size
  | epochRecord | epochDecoded | epoch | key | path | firstRecord | firstDecoded | first
  | unset
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  regs : Nat → Cell
  mem : Nat → Cell
  top : Nat
  small : Bool
  present : Bool
  reads : Nat

-- Frames occupy [112,320), [32,112) and [0,32). The incoming
-- tables and the fresh 16-byte option at 320 are disjoint from them.
def start (small present : Bool) : State :=
  ⟨5851, fun r => match r with
    | 31 => .address 320
    | 10 => .input
    | 11 | 13 => .raw 3
    | 12 => .output
    | _ => .saved r,
   fun _ => .unset, 320, small, present, 0⟩

def reg (s : State) (r : Nat) := if r = 0 then Cell.raw 0 else s.regs r

def put (s : State) (r : Nat) (v : Cell) : State :=
  {s with regs := fun k => if k = r then v else s.regs k}

def word : Nat → Option Cell
  | 17 => some (.raw 3)
  | 19 => some (.raw 136)
  | 36 => some (.raw 144)
  | 48 => some (.raw 128)
  | 87 => some .down208
  | 93 => some (.raw 208)
  | i => (AuctionReads.word i).map Cell.raw

def load (s : State) (src z : Nat) : Option Cell := do
  match reg s src with
  | .address p =>
    let k ← AuctionReads.displacement p z
    if k % 8 ≠ 0 ∨ k ≥ s.top ∨ s.mem k = .unset then none
    return s.mem k
  | .input =>
    match z with
    | 0 => some .tick
    | 8 => some .base
    | 16 => some .quote
    | _ => none
  | .epochDecoded => if z = 8 then some .epoch else none
  | .firstDecoded => if z = 8 then some .first else none
  | _ => none

def store (s : State) (dst src z : Nat) : Option State := do
  let .address p := reg s dst | none
  let k ← AuctionReads.displacement p z
  if k % 8 ≠ 0 ∨ k ≥ s.top then none
  return {s with mem := fun i => if i = k then reg s src else s.mem i}

def host (s : State) (w : Nat) : Option State := do
  let a := reg s 10
  let b := reg s 11
  let c := reg s 12
  let d := reg s 13
  let e := reg s 14
  match w with
  | 0x62010147 =>
    if d ≠ .raw 3 ∨ e ≠ .raw 0 then none
    match a,b,c with
    | .literal 13,.literal 14,.base => return put s 10 .baseUnit
    | .literal 13,.literal 14,.quote => return put s 10 .quoteUnit
    | .quoteUnit,.price,.base => return put s 10 .size
    | _,_,_ => none
  | 0x6201014d =>
    if a ≠ .size ∨ b ≠ .baseUnit then none
    return put s 10 (.raw s.small.toNat)
  | 0x600000e0 =>
    if a ≠ .tick then none
    return put s 10 .published
  | 0x62010120 =>
    if a ≠ .published ∨ b ≠ .raw 0 ∨ c ≠ .raw 0 ∨ d ≠ .raw 0 ∨ e ≠ .raw 0 then none
    return put s 10 .decimalTick
  | 0x62010125 =>
    if a ≠ .decimalTick ∨ b ≠ .literal 86 ∨ c ≠ .raw 0 ∨ d ≠ .raw 0 ∨ e ≠ .raw 0 then none
    return put s 10 .price
  | 0x60000050 =>
    match a,s.reads with
    | .literal 63,0 => return put {s with reads := 1} 10 .epochRecord
    | .path,1 => return put {s with reads := 2} 10 (if s.present then .firstRecord else .raw 0)
    | _,_ => none
  | 0x62010036 =>
    if a ≠ .literal 1 then none
    match b with
    | .epochRecord => return put s 10 .epochDecoded
    | .firstRecord => return put s 10 .firstDecoded
    | _ => none
  | 0x62010035 =>
    if a ≠ .literal 1 ∨ b ≠ .address 264 ∨ c ≠ .raw 1 ∨ s.mem 264 ≠ .epoch then none
    return put s 10 .key
  | 0x60000056 =>
    if a ≠ .literal 65 ∨ b ≠ .key then none
    return put s 10 .path
  | 0x600000f0 =>
    if a ≠ .raw 16 ∨ s.top ≠ 320 then none
    return put {s with top := 336} 10 (.address 320)
  | _ => none

def call (s : State) (dst : Nat) : Option State := do
  let (sp,input,n,output) ← match dst with
    | 2462 => some (112,272,3,312)
    | 207 | 5827 => some (32,96,1,104)
    | _ => none
  if reg s 31 ≠ .address sp ∨ reg s 10 ≠ .address input ∨ reg s 11 ≠ .raw n ∨
      reg s 12 ≠ .address output ∨ reg s 13 ≠ .raw 1 then none
  if dst = 2462 ∧ (s.mem 272 ≠ .tick ∨ s.mem 280 ≠ .base ∨ s.mem 288 ≠ .quote) then none
  if dst = 207 ∧ s.mem 96 ≠ .base ∧ s.mem 96 ≠ .quote then none
  if dst = 5827 ∧ s.mem 96 ≠ .tick then none
  return put {s with pc := dst} 1 (.link s.pc)

def resume (s : State) : Option State := do
  let .link pc := reg s 1 | none
  let (sp,out) ← match pc with
    | 5887 => some (112,312)
    | 2480 | 2487 | 2502 => some (32,104)
    | _ => none
  if reg s 31 ≠ .address sp ∨ reg s 10 ≠ .address out ∨ reg s 11 ≠ .raw 1 then none
  match pc,s.mem out with
  | 5887,.literal 39 | 5887,.size | 2480,.quoteUnit | 2487,.price | 2502,.baseUnit =>
    return {s with pc := pc}
  | _,_ => none

def step (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc + 1}
  let op := w / 16777216
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  match op with
  | 0x01 =>
    match reg s y,reg s z with
    | .address p,.raw d => return put t x (.address (p+d))
    | .address 320,.down208 => return put t x (.address 112)
    | _,_ => none
  | 0x20 =>
    if z = 0 then return put t x (reg s y)
    if y = 0 ∧ z < 128 then return put t x (.raw z)
    let .address p := reg s y | none
    return put t x (.address (← AuctionReads.displacement p z))
  | 0x30 => return put t x (← load s y z)
  | 0x31 => store t x y z
  | 0x34 => return put t x (.literal (w % 65536))
  | 0x35 => return put t x (← word (w % 65536))
  | 0x0f =>
    if reg s z ≠ .raw 0 then none
    match reg s y with
    | .firstRecord => return put t x (.raw 1)
    | .raw 0 => return put t x (.raw 0)
    | _ => none
  | 0x41 =>
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if z ≥ 128 then none
    if a ≠ b then return {s with pc := s.pc+z}
    return t
  | 0x46 =>
    let dst ← AuctionLoop.target s.pc w x
    if x = 0 then return {s with pc := dst}
    if x = 1 then call t dst else none
  | 0x48 => if w = 0x48000100 then resume t else none
  | _ => host t w

def runTo (atPC : Nat → Option Nat) (goal : Nat) (s : State) : Nat → Option State
  | 0 => none
  | n+1 => do
    if s.pc = goal then return s
    runTo atPC goal (← step s (← atPC s.pc)) n

def preserved : List (Nat × Cell) :=
  [(112,.saved 1),(128,.output),(184,.saved 2),(192,.saved 3),(200,.saved 4),
   (208,.saved 5),(216,.saved 6),(224,.saved 7),(232,.saved 8),(240,.saved 9),
   (248,.saved 23),(256,.saved 24)]

def inspect (s : State) : Option (Bool × Bool) := do
  if reg s 31 ≠ .address 112 ∨ reg s 23 ≠ .base ∨ reg s 24 ≠ .tick ∨
      reg s 8 ≠ .address 320 ∨ s.top ≠ 336 ∨ s.reads ≠ 2 ∨
      !preserved.all (fun x => s.mem x.1 == x.2) then none
  let small ← match reg s 9 with
    | .literal 39 => some true
    | .size => some false
    | _ => none
  match s.mem 320,s.mem 328 with
  | .raw 0,.unset => some (small,false)
  | .raw 1,.first => some (small,true)
  | _,_ => none

def trace (atPC : Nat → Option Nat) (small present : Bool) : Option (Bool × Bool) :=
  (runTo atPC 5925 (start small present) 256).bind inspect

-- After the published (bid,ask,volume), retain only save slots.
def published : State :=
  ⟨6265, fun r => match r with
    | 31 => .address 112
    | 10 => .output
    | 11 => .raw 3
    | _ => .unset,
   fun p => (preserved.lookup p).getD .unset, 320, false, false, 0⟩

def restore (atPC : Nat → Option Nat) : Option Unit := do
  let s ← runTo atPC 6284 published 20
  if (← atPC s.pc) ≠ 0x48000100 ∨ reg s 31 ≠ .address 320 ∨ reg s 10 ≠ .output ∨
      reg s 11 ≠ .raw 3 ∨ ![1,2,3,4,5,6,7,8,9,23,24].all (fun r => reg s r == .saved r) then none
  return ()

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem branches (small present : Bool) :
    trace program small present = some (small,present) := by
  cases small <;> cases present <;> decide +kernel

theorem restored : restore program = some () := by decide +kernel

set_option maxHeartbeats 180000

-- 10^-28 is one ledger unit. Ceiling division by decimal one at a
-- requested precision rounds it up to exactly one tick of that asset.
def assetUnit (s : Option (Fin 29)) := Pricing.up 1 (unit s) * unit s

def sizeTicks (e : Epoch) :=
  Pricing.up (assetUnit e.quoteScale * 1000000) (e.tick * unit e.baseScale)

def sizeLedger (e : Epoch) := sizeTicks e * unit e.baseScale

def small (e : Epoch) := decide (sizeLedger e ≤ assetUnit e.baseScale)

def decodedLot (e : Epoch) (zero : Bool) :=
  if zero then 0 else sizeLedger e / unit e.baseScale

private theorem unit_pos (s : Option (Fin 29)) : 0 < unit s := Nat.pow_pos (by decide)

theorem asset_unit (s : Option (Fin 29)) : assetUnit s = unit s := by
  simp only [assetUnit,Pricing.up,Nat.one_add_sub_one,Nat.div_self (unit_pos s),Nat.one_mul]

theorem at_most_one (e : Epoch) : small e = true ↔ sizeTicks e ≤ 1 := by
  simp only [small,decide_eq_true_eq,sizeLedger,asset_unit]
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.one_mul] using h) (unit_pos _)
  intro h
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (unit e.baseScale) h

theorem zero_branch (e : Epoch) (pos : 0 < e.tick) :
    small e = true ↔ unit e.quoteScale * 1000000 ≤ e.tick * unit e.baseScale := by
  rw [at_most_one,sizeTicks,asset_unit,Pricing.ceil_iff _ _ _ (Nat.mul_pos pos (unit_pos _)),
    Nat.one_mul]

theorem lot_exact (e : Epoch) (pos : 0 < e.tick) : decodedLot e (small e) = lot e := by
  simp only [decodedLot,sizeLedger,Nat.mul_div_cancel _ (unit_pos _),at_most_one,
    sizeTicks,asset_unit,lot,AuctionSettlement.Projection.denominator,
    AuctionSettlement.Projection.numerator,Nat.max_eq_right pos,Nat.mul_comm e.tick]

def decodeFirst : Option Nat → Bool → Option (Option Nat)
  | none,false => some none
  | some j,true => some (some j)
  | _,_ => none

def state (e : Epoch) (first : Option Nat) (size : Nat) : AuctionLoop.State where
  regs := fun i => match i with
    | 8 => .first first
    | 9 => .qty size
    | 23 => .int (e.baseScale.getD 28).val
    | 24 => .int e.tick
    | 31 => .stack
    | _ => .unused
  frame := fun i => if i = 16 then .result else .unused
  output := fun _ => .unused

def project (read : Bool → Bool → Option (Bool × Bool)) (t : Table) (e : Epoch) :
    Option AuctionLoop.State := do
  let (zero,present) ← read (small e) t.first.isSome
  let first ← decodeFirst t.first present
  return state e first (decodedLot e zero)

def enter := project (trace program)

private theorem project_entry (read : Bool → Bool → Option (Bool × Bool))
    (h : ∀ a b, read a b = some (a,b)) (t : Table) (e : Epoch) (pos : 0 < e.tick) :
    project read t e = some (AuctionGrid.entry t e) := by
  have first : decodeFirst t.first t.first.isSome = some t.first := by
    cases t.first <;> rfl
  simp only [project,h,bind,Option.bind,first,lot_exact e pos]
  rfl

theorem initialized (t : Table) (e : Epoch) (pos : 0 < e.tick) :
    enter t e = some (AuctionGrid.entry t e) :=
  project_entry (trace program) branches t e pos

abbrev Reply := Except Cause AuctionTotals.Projection.Totals

def returnResult : Reply → Option Reply
  | .error f => some (.error f)
  | .ok z => (restore program).map fun _ => .ok z

theorem return_eq (x : Option Reply) : x.bind returnResult = x := by
  cases x with
  | none => rfl
  | some r =>
    cases r with
    | error _ => rfl
    | ok _ => simp only [Option.bind,returnResult,restored,Option.map]

def readAt (i : Image) (g : Grid) (tick : Nat) : Option Reply :=
  let e := blank g tick
  (enter i.table e).bind fun s =>
    let tail := AuctionCrossing.tail i.table i.side e i.missing
    (AuctionLoop.execute i.stop (AuctionReads.body i.table i.absent i.key tail) s).bind returnResult

theorem perPrice (i : Image) (g : Grid) (tick : Nat) (pos : 0 < tick) :
    readAt i g tick = AuctionGrid.readAt i g tick := by
  simp only [readAt, initialized _ (blank g tick) pos, return_eq]
  rfl

theorem linked (i : Image) (g : Grid) (tick : Nat) (pos : 0 < tick) :
    readAt i g tick = some (totals i.table i.side i.key i.stop (blank g tick)) := by
  rw [perPrice i g tick pos]
  exact AuctionGrid.supplied i g tick pos

def Extends (i : Image) (g : Grid) (read : AuctionSweep.Read) :=
  ∀ tick, 0 < tick → readAt i g tick = some (read tick)

theorem supplied (i : Image) (g : Grid) : Extends i g (spec i g) :=
  linked i g

theorem extends_iff {i : Image} {g : Grid} {read : AuctionSweep.Read} :
    Extends i g read ↔ AuctionGrid.Extends i g read := by
  constructor
  · intro h tick pos
    rw [← perPrice i g tick pos]
    exact h tick pos
  intro h tick pos
  rw [perPrice i g tick pos]
  exact h tick pos

def Executes (i : Image) (g : Grid) (out : Except Cause Epoch) :=
  ∃ read, Extends i g read ∧ AuctionGrid.run read g = some out

theorem executes_iff {i : Image} {g : Grid} {out : Except Cause Epoch} :
    Executes i g out ↔ AuctionGrid.Executes i g out := by
  simp only [Executes,AuctionGrid.Executes,extends_iff]

theorem exact_result {i : Image} {g : Grid} {out : Except Cause Epoch}
    (lower : 0 < g.lower) (space : 0 < g.spacing) :
    Executes i g out ↔ clearing i.table i.side i.key i.stop g = out :=
  executes_iff.trans (AuctionGrid.exact_result lower space)

end SoraSwap.AuctionEntry
