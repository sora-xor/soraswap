/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionReads

/-!
EpochAuction active rows. Trace the emitted comparisons and capacity
instructions using symbols for the exact operands of typed host calls.
Rejoin the counted loop after skipping a row or delivering a rounded
quantity. Positive tick, stable storage, aligned amounts and faithful
representable host calls are assumed, including exact decimal prices.
-/
namespace SoraSwap.AuctionCrossing

open AuctionScan (Table)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (capacity lot whole unit)
open AuctionErrors.Projection (Side Cause)
open AuctionLoop (Ready Supply)
open AuctionReads (displacement)

def capacityWords : List Nat :=
  [0x201f1fa0, 0x311f0100, 0x311f0c10, 0x311f0718, 0x311f0820, 0x311f0928,
   0x311f1730, 0x311f1838, 0x201b0a00, 0x30161b00, 0x30181b08, 0x30171b10,
   0x30091b18, 0x30081b20, 0x311f1640, 0x200a1f40, 0x350b0004, 0x200c1f50,
   0x350d0004, 0x460107be, 0x30071f50, 0x200a1800, 0x340b0002, 0x6201010a,
   0x410a0002, 0x4600002d, 0x200a0700, 0x340b0027, 0x6201014a, 0x410a0002,
   0x46000013, 0x20160001, 0x20151600, 0x41150002, 0x46000014, 0x34160027,
   0x311f1640, 0x311f0848, 0x200a1f40, 0x350b0028, 0x200c1f50, 0x350d0004,
   0x460115b2, 0x30141f50, 0x301d1f10, 0x311d1400, 0x200a1d00, 0x350b0004,
   0x46000023, 0x200a1700, 0x340b0006, 0x6201010d, 0x20150a00, 0x4600ffec,
   0x311f1740, 0x200a1f40, 0x350b0004, 0x200c1f50, 0x350d0004, 0x460113d4,
   0x30181f50, 0x20170002, 0x200a0700, 0x200b1800, 0x200c0900, 0x200d1700,
   0x200e0000, 0x62010147, 0x20160a00, 0x4600ffdf, 0x311f0740, 0x311f0848,
   0x200a1f40, 0x350b0028, 0x200c1f50, 0x350d0004, 0x46011590, 0x30161f50,
   0x301d1f10, 0x311d1600, 0x200a1d00, 0x350b0004, 0x46000001, 0x30071f18,
   0x30081f20, 0x30091f28, 0x30171f30, 0x30181f38, 0x30011f00, 0x201f1f60,
   0x48000100]
def amountWords : List Nat :=
  [0x201f1fd0, 0x311f0c08, 0x311f0910, 0x311f1718, 0x311f1820, 0x201b0a00,
   0x30181b00, 0x311f1828, 0x340a0007, 0x200b1f28, 0x200c0001, 0x62010035,
   0x200b0a00, 0x340a0047, 0x60000056, 0x60000050, 0x20180a00, 0x20160000,
   0x0f151816, 0x41150002, 0x4600001b, 0x200b1800, 0x340a001e, 0x62010036,
   0x30180a08, 0x20170010, 0x200a1700, 0x600000f0, 0x20160a00, 0x20150001,
   0x31161500, 0x31161808, 0x20151600, 0x30161500, 0x41160002, 0x46000014,
   0x30161508, 0x20141600, 0x301d1f08, 0x311d1400, 0x200a1d00, 0x350b0004,
   0x30091f10, 0x30171f18, 0x30181f20, 0x201f1f30, 0x48000100, 0x20180010,
   0x200a1800, 0x600000f0, 0x20160a00, 0x20130000, 0x31161300, 0x20151600,
   0x4600ffeb, 0x34140027, 0x4600ffee]
def crossWords : List Nat :=
  [0x201f1fc0, 0x311f0c08, 0x311f0710, 0x311f0818, 0x311f0920, 0x311f1728,
   0x311f1830, 0x201b0a00, 0x30181b00, 0x30171b08, 0x311f1838, 0x340a0007,
   0x200b1f38, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a0017, 0x60000056,
   0x60000050, 0x20090a00, 0x20160000, 0x0f150916, 0x41150002, 0x46000040,
   0x200b0900, 0x340a0001, 0x62010036, 0x30090a08, 0x20080010, 0x200a0800,
   0x600000f0, 0x20160a00, 0x20150001, 0x31161500, 0x31160908, 0x20151600,
   0x30161500, 0x41160002, 0x46000039, 0x30161508, 0x20091600, 0x311f1838,
   0x340a0007, 0x200b1f38, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a0048,
   0x60000056, 0x60000050, 0x20080a00, 0x20160000, 0x0f140816, 0x41140002,
   0x4600002b, 0x200b0800, 0x340a0001, 0x62010036, 0x30080a08, 0x20070010,
   0x200a0700, 0x600000f0, 0x20160a00, 0x20140001, 0x31161400, 0x31160808,
   0x20141600, 0x30161400, 0x41160002, 0x46000024, 0x30161408, 0x20081600,
   0x200a0900, 0x340b0002, 0x6201010a, 0x400a0002, 0x4600001f, 0x20160000,
   0x20131600, 0x41130002, 0x46000020, 0x301d1f08, 0x341b0002, 0x311d1b00,
   0x200a1d00, 0x350b0004, 0x46000034, 0x20070010, 0x200a0700, 0x600000f0,
   0x20160a00, 0x20120000, 0x31161200, 0x20151600, 0x4600ffc6, 0x34090006,
   0x4600ffc9, 0x20180010, 0x200a1800, 0x600000f0, 0x20160a00, 0x20150000,
   0x31161500, 0x20141600, 0x4600ffdb, 0x34080006, 0x4600ffde, 0x200a0800,
   0x200b1700, 0x6201010f, 0x20130a00, 0x4600ffe0, 0x200a0900, 0x340b0018,
   0x6201010a, 0x400a0002, 0x4600000b, 0x20160000, 0x20151600, 0x41150002,
   0x4600000c, 0x301d1f08, 0x341b0002, 0x311d1b00, 0x200a1d00, 0x350b0004,
   0x4600000c, 0x200a0800, 0x200b1700, 0x6201010d, 0x20150a00, 0x4600fff4,
   0x301d1f08, 0x341b0006, 0x311d1b00, 0x200a1d00, 0x350b0004, 0x46000001,
   0x30071f10, 0x30081f18, 0x30091f20, 0x30171f28, 0x30181f30, 0x201f1f40,
   0x48000100]
def priceWords : List Nat :=
  [0x201f1fe0, 0x311f0c08, 0x311f1810, 0x201b0a00, 0x30181b00, 0x200a1800,
   0x600000e0, 0x200b0000, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010120,
   0x340b0056, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010125, 0x301d1f08,
   0x311d0a00, 0x200a1d00, 0x350b0004, 0x30181f10, 0x201f1f20, 0x48000100]
def sideWords : List Nat :=
  [0x351a005b, 0x011b1f1a, 0x311b0680, 0x340a0007, 0x351a003b, 0x010b1f1a,
   0x200c0001, 0x62010035, 0x200b0a00, 0x340a0017, 0x60000056, 0x60000050,
   0x20050a00, 0x20140000, 0x0f0f0514, 0x410f0002, 0x4600008d, 0x200b0500,
   0x340a0001, 0x62010036, 0x30050a08, 0x20030010, 0x200a0300, 0x600000f0,
   0x20140a00, 0x200f0001, 0x31140f00, 0x31140508, 0x200f1400, 0x30140f00,
   0x41140002, 0x46000086, 0x30140f08, 0x20051400, 0x351a0058, 0x011d1f1a,
   0x311d0680, 0x311d0588, 0x311d1890, 0x311d1798, 0x311d09a0, 0x351a003c,
   0x010a1f1a, 0x350b002f, 0x351a0059, 0x010c1f1a, 0x350d0004, 0x4601ead3,
   0x351a005a, 0x011b1f1a, 0x30031b80]
def guardWords : List Nat :=
  [0x351a0058, 0x011d1f1a, 0x311d0680, 0x311d1888, 0x351a003c, 0x010a1f1a,
   0x350b0028, 0x351a0059, 0x010c1f1a, 0x350d0004, 0x4601f278, 0x351a005a,
   0x011b1f1a, 0x30161b80, 0x200a1600, 0x340b0002, 0x6201010a, 0x20100a00,
   0x4600ff62, 0x20080010, 0x200a0800, 0x600000f0, 0x20160a00, 0x20150000,
   0x31161500, 0x200f1600, 0x4600ff79, 0x34050006, 0x4600ff7c]
def wholeWords : List Nat :=
  [0x201f1fd0, 0x311f0c08, 0x311f0810, 0x311f0918, 0x311f1720, 0x311f1828,
   0x201b0a00, 0x30181b00, 0x30171b08, 0x200a1700, 0x340b0027, 0x6201014a,
   0x410a0002, 0x46000006, 0x301d1f08, 0x311d1800, 0x200a1d00, 0x350b0004,
   0x4600001e, 0x200a1700, 0x600000e0, 0x200b0000, 0x200c0000, 0x200d0000,
   0x200e0000, 0x62010142, 0x20090a00, 0x20170002, 0x200a1800, 0x200b0900,
   0x200d1700, 0x340c0006, 0x200e0000, 0x62010147, 0x20080a00, 0x20180002,
   0x200a0800, 0x200b0900, 0x200e1800, 0x340c000e, 0x340d000c, 0x200f0000,
   0x62010150, 0x301d1f08, 0x311d0a00, 0x200a1d00, 0x350b0004, 0x46000001,
   0x30081f10, 0x30091f18, 0x30171f20, 0x30181f28, 0x201f1f30, 0x48000100]

def program (pc : Nat) : Option Nat :=
  if pc < 692 then none
  else if pc < 2693 then capacityWords[pc-692]?
  else if pc < 2750 then amountWords[pc-2693]?
  else if pc < 5827 then crossWords[pc-2750]?
  else if pc < 6064 then priceWords[pc-5827]?
  else if pc < 6066 then AuctionReads.program pc
  else if pc < 6204 then sideWords[pc-6066]?
  else if pc < 6288 then guardWords[pc-6204]?
  else wholeWords[pc-6288]?

inductive Dir where
  | bid | ask
  deriving DecidableEq, Repr

inductive Field where
  | side | limit | amount
  deriving DecidableEq, Repr

-- Primitives represented in base ticks on output. The unconverted
-- deposit is in the asset of the order until division, where applicable.
inductive Raw where
  | zero | deposit | divided
  deriving DecidableEq, Repr

inductive Qty where
  | raw (x : Raw)
  | count (x : Raw)
  | multiple (x : Raw)
  deriving DecidableEq, Repr

inductive Value where
  | side (d : Dir) | invalid
  | below | equal | above
  | quantity (x : Qty)
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat) | address (off : Nat) | link (pc : Nat) | literal (i : Nat)
  | name | first | scratch | scale | tick | size | key | path (f : Field)
  | record (v : Value) | decoded (v : Value) | value (v : Value)
  | publishedTick | publishedSize | decimalTick | decimalSize | price
  | unset
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  regs : Nat → Cell
  mem : Nat → Cell
  top : Nat
  side : Option Value
  limit : Option Value
  amount : Option Value
  noLot : Bool
  reads : List Field := []

def initial (i : Nat) : Cell :=
  match i with
  | 6 => .name
  | 7 => .first
  | 8 => .scratch
  | 9 => .size
  | 23 => .scale
  | 24 => .tick
  | 31 => .address 144
  | _ => .unset

def reg (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.regs i

def put (s : State) (i : Nat) (v : Cell) : State :=
  {s with regs := fun k => if k = i then v else s.regs k}

def word : Nat → Option Nat
  | 40 => some 2
  | 47 => some 5
  | i => AuctionReads.word i

-- Capacities use 96 bytes plus up to 48 bytes for the nested call.
-- The crossing helper needs 64. The parent frame is [144,352).
def write (s : State) (base src z : Nat) : Option State := do
  let .address p := reg s base | none
  let k ← displacement p z
  if k % 8 ≠ 0 ∨ k ≥ s.top ∨ (144 ≤ k ∧ k < 296) then none
  return {s with mem := fun j => if j = k then reg s src else s.mem j}

def read (s : State) (base z : Nat) : Option Cell := do
  match reg s base with
  | .address p =>
    let k ← displacement p z
    if k % 8 ≠ 0 ∨ k ≥ s.top ∨ s.mem k = .unset then none else some (s.mem k)
  | .decoded v => if z = 8 then some (.value v) else none
  | _ => none

def quantity : Cell → Option Qty
  | .value (.quantity q) => some q
  | .literal 39 => some (.raw .zero)
  | _ => none

def intEq (a b : Cell) : Option Bool :=
  match a,b with
  | .value (.side d),.literal 2 => some (d == .bid)
  | .value (.side d),.literal 24 => some (d == .ask)
  | .value .invalid,.literal 2 | .value .invalid,.literal 24
  | .literal 6,.literal 2 | .literal 6,.literal 24 => some false
  | .literal 2,.literal 2 => some true
  | _,_ => none

-- A missing limit is the literal zero. The queried tick is positive.
def intOrder (a b : Cell) (ge : Bool) : Option Bool :=
  match a,b with
  | .value .below,.tick | .literal 6,.tick => some (!ge)
  | .value .equal,.tick => some true
  | .value .above,.tick => some ge
  | .tick,.literal 6 => some ge
  | _,_ => none

def host (s : State) (w : Nat) : Option State := do
  let a := reg s 10
  let b := reg s 11
  let c := reg s 12
  let d := reg s 13
  let e := reg s 14
  match w with
  | 0x62010035 =>
    let .address p := b | none
    if p % 8 ≠ 0 ∨ p ≥ s.top ∨ c ≠ .raw 1 ∨ a ≠ .literal 7 ∨ s.mem p ≠ .name then none
    return put s 10 .key
  | 0x60000056 =>
    if b ≠ .key then none
    let f ← match a with
      | .literal 23 => some Field.side
      | .literal 72 => some Field.limit
      | .literal 71 => some Field.amount
      | _ => none
    return put s 10 (.path f)
  | 0x60000050 =>
    let .path f := a | none
    let v := match f with
      | .side => s.side
      | .limit => s.limit
      | .amount => s.amount
    return put {s with reads := f :: s.reads} 10
      (match v with | none => .raw 0 | some x => .record x)
  | 0x62010036 =>
    let .record v := b | none
    let schema := match v with | .quantity _ => 30 | _ => 1
    if a ≠ .literal schema then none
    return put s 10 (.decoded v)
  | 0x6201010a => return put s 10 (.raw (← intEq a b).toNat)
  | 0x6201010d | 0x6201010f => return put s 10 (.raw (← intOrder a b (w == 0x6201010f)).toNat)
  | 0x600000f0 =>
    if a ≠ .raw 16 then none
    return put {s with top := s.top + 16} 10 (.address s.top)
  | 0x600000e0 =>
    match a with
    | .tick => return put s 10 .publishedTick
    | .size => return put s 10 .publishedSize
    | _ => none
  | 0x62010120 | 0x62010142 =>
    if b ≠ .raw 0 ∨ c ≠ .raw 0 ∨ d ≠ .raw 0 ∨ e ≠ .raw 0 then none
    if w = 0x62010120 ∧ a = .publishedTick then return put s 10 .decimalTick
    if w = 0x62010142 ∧ a = .publishedSize then return put s 10 .decimalSize
    none
  | 0x62010125 =>
    if a ≠ .decimalTick ∨ b ≠ .literal 86 ∨ c ≠ .raw 0 ∨ d ≠ .raw 0 ∨ e ≠ .raw 0 then none
    return put s 10 .price
  | 0x6201014a =>
    if b ≠ .literal 39 then none
    if a = .size then return put s 10 (.raw s.noLot.toNat)
    let .raw p ← quantity a | none
    if p = .divided then none
    return put s 10 (.raw (decide (p = .zero)).toNat)
  | 0x62010147 =>
    if d ≠ .raw 2 ∨ e ≠ .raw 0 then none
    let .raw p ← quantity a | none
    if b = .price ∧ c = .scale ∧ p = .deposit then
      return put s 10 (.value (.quantity (.raw .divided)))
    if b = .decimalSize ∧ c = .literal 6 ∧ !s.noLot then
      return put s 10 (.value (.quantity (.count p)))
    none
  | 0x62010150 =>
    let .count p ← quantity a | none
    if b ≠ .decimalSize ∨ c ≠ .literal 14 ∨ d ≠ .literal 12 ∨
        e ≠ .raw 2 ∨ reg s 15 ≠ .raw 0 then none
    return put s 10 (.value (.quantity (.multiple p)))
  | _ => none


def call (s : State) (dest : Nat) : Option State := do
  let (sp,input,n,output) ← match dest with
    | 2750 => some (144,304,2,344)
    | 692 => some (144,304,5,344)
    | 2693 | 5827 => some (48,112,1,128)
    | 6288 => some (48,112,2,128)
    | _ => none
  if reg s 31 ≠ .address sp ∨ reg s 10 ≠ .address input ∨ reg s 12 ≠ .address output ∨
      reg s 11 ≠ .raw n ∨ reg s 13 ≠ .raw 1 then none
  if dest = 2750 ∧ (s.mem input ≠ .name ∨ s.mem (input+8) ≠ .tick) then none
  if dest = 692 ∧ (s.mem input ≠ .name ∨ s.mem (input+8) ≠ reg s 5 ∨
      s.mem (input+16) ≠ .tick ∨ s.mem (input+24) ≠ .scale ∨ s.mem (input+32) ≠ .size) then none
  if dest = 2693 ∧ s.mem input ≠ .name then none
  if dest = 5827 ∧ s.mem input ≠ .tick then none
  if dest = 6288 ∧ ((quantity (s.mem input)).isNone ∨ s.mem (input+8) ≠ .size) then none
  return put {s with pc := dest} 1 (.link s.pc)

def resume (s : State) : Option State := do
  let .link pc := reg s 1 | none
  let (sp,result) ← match pc with
    | 6215 | 6114 => some (144,344)
    | 712 | 735 | 752 | 769 => some (48,128)
    | _ => none
  if reg s 31 ≠ .address sp ∨ reg s 10 ≠ .address result ∨ reg s 11 ≠ .raw 1 then none
  if pc = 6215 then
    if s.mem result ≠ .literal 2 ∧ s.mem result ≠ .literal 6 then none
  else if pc = 752 then
    if s.mem result ≠ .price then none
  else if (quantity (s.mem result)).isNone then none
  return {s with pc := pc}

def step (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  let op := w / 16777216
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  let imm := w % 65536
  match op with
  | 0x20 =>
    if z = 0 then return put t x (reg s y)
    if y = 0 ∧ z < 128 then return put t x (.raw z)
    let .address base := reg s y | none
    return put t x (.address (← displacement base z))
  | 0x01 =>
    let .address p := reg s y | none
    let .raw d := reg s z | none
    return put t x (.address (p+d))
  | 0x30 => return put t x (← read s y z)
  | 0x31 => write t x y z
  | 0x34 => return put t x (.literal imm)
  | 0x35 => return put t x (.raw (← word imm))
  | 0x0f =>
    if reg s z ≠ .raw 0 then none
    match reg s y with
    | .record _ => return put t x (.raw 1)
    | .raw 0 => return put t x (.raw 0)
    | _ => none
  | 0x40 | 0x41 =>
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if z ≥ 128 then none
    if op = 0x40 ↔ a = b then return {s with pc := s.pc + z}
    return t
  | 0x46 =>
    let dest ← AuctionLoop.target s.pc w x
    if x = 0 then return {s with pc := dest}
    if x = 1 then call t dest else none
  | 0x48 => if w = 0x48000100 then resume t else none
  | _ => host t w

-- Abstract at the live-register boundary after the repeated side read.
-- Dead scratch cells become uninitialized, so later reads of them fail.
inductive Exit where
  | skip
  | prepare (d : Dir)
  | supply (d : Dir) (q : Qty)
  deriving DecidableEq, Repr

def execute (atPC : Nat → Option Nat) (s : State) : Nat → Option Exit
  | 0 => none
  | n+1 => do
    if s.pc = 6243 ∨ s.pc = 6100 ∨ s.pc = 6117 then
      if ![7,9,23,24,31].all (fun r => reg s r == initial r) then none
      if s.pc = 6243 then
        if s.reads ≠ [.limit,.side] then none
        return .skip
      let .value (.side d) := reg s 5 | none
      if s.pc = 6100 then
        if reg s 6 ≠ .name ∨ s.reads ≠ [.side,.limit,.side] then none
        return .prepare d
      if s.reads ≠ [.amount] then none
      return .supply d (← quantity (reg s 3))
    execute atPC (← step s (← atPC s.pc)) n

def inspect (side limit : Option Value) : State :=
  ⟨6204,initial,fun _ => .unset,352,side,limit,none,false,[]⟩

def prepare (d : Dir) (amount : Option Value) (noLot : Bool) : State :=
  put ⟨6100,initial,fun _ => .unset,352,none,none,amount,noLot,[]⟩ 5 (.value (.side d))

def run (atPC : Nat → Option Nat) (s : State) : Option Exit := do
  if s.pc ≠ 6100 then none
  execute atPC (← step s (← atPC s.pc)) 256

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

inductive SideCase where
  | absent | other | bid | ask
  deriving DecidableEq

inductive LimitCase where
  | absent | below | equal | above
  deriving DecidableEq

inductive AmountCase where
  | absent | zero | positive
  deriving DecidableEq

def direction : SideCase → Option Value
  | .absent => none
  | .other => some .invalid
  | .bid => some (.side .bid)
  | .ask => some (.side .ask)

def limitValue : LimitCase → Option Value
  | .absent => none
  | .below => some .below
  | .equal => some .equal
  | .above => some .above

def amountValue : AmountCase → Option Value
  | .absent => none
  | .zero => some (.quantity (.raw .zero))
  | .positive => some (.quantity (.raw .deposit))

def inspectResult (d : SideCase) (l : LimitCase) : Exit :=
  if d = .bid ∧ (l = .equal ∨ l = .above) then .prepare .bid
  else if d = .ask ∧ l ≠ .above then .prepare .ask
  else .skip

def raw (d : Dir) (a : AmountCase) : Raw :=
  if a = .positive then if d = .bid then .divided else .deposit else .zero

def rounded (d : Dir) (a : AmountCase) (noLot : Bool) : Qty :=
  if noLot then .raw (raw d a) else .multiple (raw d a)

theorem comparisons (d : SideCase) (l : LimitCase) :
    execute program (inspect (direction d) (limitValue l)) 192 =
      some (inspectResult d l) := by
  cases d <;> cases l <;> decide +kernel

theorem arithmetic (d : Dir) (a : AmountCase) (noLot : Bool) :
    run program (prepare d (amountValue a) noLot) =
      some (.supply d (rounded d a noLot)) := by
  cases d <;> cases a <;> cases noLot <;> decide +kernel

structure Missing where
  side : Nat → Bool
  limit : Nat → Bool
  amount : Nat → Bool

def classifySide (k : Int) (missing : Bool) : SideCase :=
  if k = 1 then .bid else if k = 2 then .ask
  else if k = 0 ∧ missing then .absent else .other

def classifyLimit (x tick : Nat) (missing : Bool) : LimitCase :=
  if x = 0 ∧ missing then .absent
  else if x < tick then .below else if x = tick then .equal else .above

def classifyAmount (x : Nat) (missing : Bool) : AmountCase :=
  if x = 0 then if missing then .absent else .zero else .positive

theorem selected (k : Int) (x tick : Nat) (m n : Bool) (pos : 0 < tick) :
    execute program (inspect (direction (classifySide k m)) (limitValue (classifyLimit x tick n))) 192 =
      some (if k = 1 ∧ x ≥ tick then .prepare .bid
            else if k = 2 ∧ x ≤ tick then .prepare .ask else .skip) := by
  rw [comparisons]
  have bid : classifySide k m = .bid ↔ k = 1 := by
    unfold classifySide
    repeat' split
    all_goals simp <;> omega
  have ask : classifySide k m = .ask ↔ k = 2 := by
    unfold classifySide
    repeat' split
    all_goals simp <;> omega
  have ge : (classifyLimit x tick n = .equal ∨ classifyLimit x tick n = .above) ↔ x ≥ tick := by
    unfold classifyLimit
    repeat' split
    all_goals simp <;> omega
  have le : classifyLimit x tick n ≠ .above ↔ x ≤ tick := by
    unfold classifyLimit
    repeat' split
    all_goals simp <;> omega
  simp only [inspectResult,bid,ask,ge,le]

-- Interpret the checked operands. Division into base precision floors
-- the result directly to ticks. The size and deposit are scaled to
-- ledger units for counting whole lots and multiplying back at scale 28.
def Raw.eval (e : Epoch) (amount : Nat) : Raw → Nat
  | .zero => 0
  | .deposit => amount
  | .divided => amount * unit e.quoteScale * 1000000 / (e.tick * unit e.baseScale)

def countLots (e : Epoch) (x : Nat) :=
  x * unit e.baseScale / (lot e * unit e.baseScale)

def Qty.eval (e : Epoch) (amount : Nat) : Qty → Nat
  | .raw x => x.eval e amount
  | .count x => countLots e (x.eval e amount)
  | .multiple x => countLots e (x.eval e amount) * (lot e * unit e.baseScale) / unit e.baseScale

theorem lot_floor (e : Epoch) (amount : Nat) (x : Raw) :
    Qty.eval e amount (if lot e = 0 then .raw x else .multiple x) =
      whole (x.eval e amount) (lot e) := by
  have pos : 0 < unit e.baseScale := Nat.pow_pos (by decide)
  unfold whole
  split
  · rfl
  simp only [Qty.eval, countLots, Nat.mul_div_mul_right _ _ pos, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ pos]

def isBid : Dir → Bool
  | .bid => true
  | .ask => false

theorem exact_capacity (e : Epoch) (pos : 0 < e.tick) (d : Dir) (x : Slot) (m : Bool) :
    Qty.eval e x.amount (rounded d (classifyAmount x.amount m) (decide (lot e = 0))) =
      capacity e {x with bid := isBid d} := by
  simp only [rounded,decide_eq_true_eq,lot_floor,capacity]
  by_cases h : x.amount = 0
  · cases m <;> cases d <;> simp [classifyAmount,h,raw,Raw.eval,isBid]
  cases d <;> simp [classifyAmount,h,raw,Raw.eval,isBid,AuctionSettlement.Projection.numerator,
    AuctionSettlement.Projection.denominator,Nat.max_eq_right pos,Nat.mul_assoc,
    Nat.mul_comm e.tick]


-- A row can only skip or supply the checked register pair to PC 6117.
def cleared (s : AuctionLoop.State) : AuctionLoop.State :=
  {s with regs := fun i => if i ∈ [7,9,23,24,31] then s.regs i else .unused
          frame := fun i => if i < 152 then s.frame i else .unused}

def tail (t : Table) (side : Side) (e : Epoch) (m : Missing) : AuctionReads.Tail :=
  fun id s => do
    let x := t.slot id
    let test ← execute program (inspect (direction (classifySide (side id) (m.side id)))
      (limitValue (classifyLimit x.limit e.tick (m.limit id)))) 192
    match test with
    | .skip => return .ok (6243, cleared s)
    | .prepare d =>
      let .supply k q ← run program (prepare d
        (amountValue (classifyAmount x.amount (m.amount id))) (decide (lot e = 0))) | none
      let a := AuctionLoop.set (cleared s) 3 (.qty (q.eval e x.amount))
      return .ok (6117, AuctionLoop.set a 5 (.int (if k = .bid then 1 else 2)))
    | .supply _ _ => none

variable {t : Table} {side : Side} {key stop : Nat} {e : Epoch}
  {s : AuctionLoop.State} {absent : Nat → Bool} {m : Missing}

theorem crossing (pos : 0 < e.tick) :
    AuctionReads.Crossing (tail t side e m) t side key stop e := by
  intro first i id s a _ _ _ _ _ _ _ ready
  unfold tail AuctionReads.contribution
  dsimp only
  rw [selected _ _ _ _ _ pos]
  split
  · simp only [bind, Option.bind, arithmetic, exact_capacity _ pos]
    exact ⟨6117,_,rfl,ready,Supply.bid rfl rfl⟩
  split
  · simp only [bind, Option.bind, arithmetic, exact_capacity _ pos]
    exact ⟨6117,_,rfl,ready,Supply.ask rfl rfl⟩
  exact ⟨6243,_,rfl,ready,Supply.skip⟩

theorem linked (ctx : AuctionLoop.Context s e) (opt : s.regs 8 = .first t.first)
    (pos : 0 < e.tick) :
    AuctionLoop.execute stop (AuctionReads.body t absent key (tail t side e m)) s =
      some (AuctionErrors.Projection.totals t side key stop e) :=
  AuctionReads.linked ctx opt (crossing pos)

theorem first_fault (ctx : AuctionLoop.Context s e) (opt : s.regs 8 = .first t.first)
    (pos : 0 < e.tick) (f : Cause) :
    AuctionLoop.execute stop (AuctionReads.body t absent key (tail t side e m)) s =
      some (.error f) ↔ AuctionErrors.Fault t stop f :=
  AuctionReads.first_fault ctx opt (crossing pos) f

theorem totals (ctx : AuctionLoop.Context s e) (opt : s.regs 8 = .first t.first)
    (pos : 0 < e.tick) :
    (AuctionLoop.execute stop (AuctionReads.body t absent key (tail t side e m)) s).bind
        Except.toOption =
      AuctionTotals.Projection.totals (AuctionErrors.Projection.normalize t side) key stop e := by
  rw [linked ctx opt pos]
  exact AuctionErrors.erase_totals

end SoraSwap.AuctionCrossing
