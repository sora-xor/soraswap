/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionGrid

/-! The two asset_scale calls before the auction price loop. A present
    definition with no numeric_scale uses 28. A missing definition
    stops execution before the first price. Host failure is separate. -/
namespace SoraSwap.AuctionScales

open AuctionClose.Projection (Grid Action blank)
open AuctionErrors.Projection (Cause invoke)
open AuctionGrid (Image Extends)
open AuctionSweep (Read)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def setup : List Nat :=
  [0x351a0032, 0x011f1f1a, 0x311f0100, 0x311f0c10, 0x351a0033, 0x011b1f1a,
   0x311b0280, 0x311b0388, 0x311b0490, 0x311b0598, 0x311b06a0, 0x311b07a8,
   0x311b08b0, 0x311b09b8, 0x311b17c0, 0x311b18c8, 0x340a0026, 0x60000050,
   0x200b0a00, 0x340a0021, 0x62010036, 0x30150a08, 0x351a0034, 0x011d1f1a,
   0x311d1580, 0x351a0035, 0x010a1f1a, 0x350b0004, 0x351a0036, 0x010c1f1a,
   0x350d0004, 0x4601fc96, 0x351a0037, 0x011b1f1a, 0x301d1b80, 0x311f1d18,
   0x340a0020, 0x60000050, 0x200b0a00, 0x340a0021, 0x62010036, 0x30150a08,
   0x351a0034, 0x011d1f1a, 0x311d1580, 0x351a0035, 0x010a1f1a, 0x350b0004,
   0x351a0036, 0x010c1f1a, 0x350d0004, 0x4601fc82, 0x351a0037, 0x011b1f1a,
   0x301d1b80, 0x311f1d20]
def helper : List Nat :=
  [0x201f1fd0, 0x311f0c08, 0x311f0810, 0x311f0918, 0x311f1720, 0x311f1828,
   0x201b0a00, 0x30181b00, 0x200a1800, 0x600000e0, 0x200b0a00, 0x200a0003,
   0x62010001, 0x20170a00, 0x30161700, 0x40160002, 0x46000007, 0x20180023,
   0x20080001, 0x40080004, 0x200b1800, 0x340a0003, 0x4600ff6a, 0x30161708,
   0x30161710, 0x30161718, 0x30161720, 0x30161728, 0x30161730, 0x30151738,
   0x30151600, 0x41150002, 0x4600000d, 0x30151608, 0x20161500, 0x301d1f08,
   0x311d1600, 0x200a1d00, 0x350b0004, 0x30081f10, 0x30091f18, 0x30171f20,
   0x30181f28, 0x201f1f30, 0x48000100, 0x3416000c, 0x4600fff5]

inductive Asset where
  | base | quote
  deriving DecidableEq, Repr

inductive Reply where
  | missing | noScale | explicit
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat) | ptr (n : Nat) | allocated | schema | error | publishedError
  | statePath (a : Asset) | bytes (a : Asset) | record (a : Asset)
  | asset (a : Asset) | published (a : Asset) | definition (a : Asset)
  | field (a : Asset) | scale (a : Asset) | fallback
  | saved (r : Nat) | unused
  deriving DecidableEq, Repr

structure Machine where
  regs : Nat → Cell
  memory : Nat → Cell
  queries : List Asset

def start : Machine :=
  ⟨fun r => if r = 31 then .ptr 352 else .saved r, fun _ => .unused, []⟩

def get (s : Machine) (r : Nat) := if r = 0 then Cell.raw 0 else s.regs r
def set (s : Machine) (r : Nat) (v : Cell) : Machine :=
  {s with regs := fun i => if r = i then v else s.regs i}

def literal : Nat → Option Cell
  | 3 => some .error | 4 => some (.raw 1) | 12 => some .fallback
  | 32 => some (.statePath .quote) | 33 => some .schema | 38 => some (.statePath .base)
  | 50 => some .allocated | 51 => some (.raw 296) | 52 => some (.raw 376)
  | 53 => some (.raw 248) | 54 => some (.raw 272) | 55 => some (.raw 400)
  | _ => none

def load (world : Asset → Reply) (s : Machine) (p : Cell) (off : Nat) : Option Cell := do
  match p with
  | .ptr i => return s.memory (← AuctionSweep.address i off)
  | .record a => if off = 8 then some (.asset a) else none
  | .definition a =>
    if off = 0 then return .raw (decide (world a ≠ .missing)).toNat
    guard (world a ≠ .missing)
    -- Option tag precedes the seven fields of AssetDefinitionView.
    -- The scale is field six, followed by metadata.
    if off ∈ [8,16,24,32,40,56] then return .unused
    if off = 48 then some (.field a) else none
  | .field a =>
    if off = 0 then return .raw (decide (world a = .explicit)).toNat
    if off = 8 ∧ world a = .explicit then some (.scale a) else none
  | _ => none

def step (world : Asset → Reply) (w : Nat) (s : Machine) : Option Machine := do
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  match w / 16777216 with
  | 0x01 =>
    let .ptr p := get s y | none
    match get s z with
    | .allocated => if p = 352 then some (set s x (.ptr 48)) else none
    | .raw k => return set s x (.ptr (p+k))
    | _ => none
  | 0x20 =>
    if z = 0 then return set s x (get s y)
    match get s y with
    | .ptr p => return set s x (.ptr (← AuctionSweep.address p z))
    | .raw 0 => if z < 128 then some (set s x (.raw z)) else none
    | _ => none
  | 0x30 => return set s x (← load world s (get s y) z)
  | 0x31 =>
    let .ptr p := get s x | none
    let off ← AuctionSweep.address p z
    return {s with memory := fun i => if off = i then get s y else s.memory i}
  | 0x34 | 0x35 => return set s x (← literal (w%65536))
  | _ =>
    match w, get s 10, get s 11 with
    | 0x60000050, .statePath a, _ => return set s 10 (.bytes a)
    | 0x62010036, .schema, .bytes a => return set s 10 (.record a)
    | 0x600000e0, .asset a, _ => return set s 10 (.published a)
    | 0x600000e0, .error, _ => return set s 10 .publishedError
    | 0x62010001, .raw 3, .published a =>
      return {set s 10 (.definition a) with queries := s.queries ++ [a]}
    | _, _, _ => none

def fetch (pc : Nat) : Option Nat :=
  if 1003 ≤ pc then setup[pc-1003]?
  else if 160 ≤ pc then helper[pc-160]?
  else if 32 ≤ pc then AuctionReads.abortWords[pc-32]?
  else none

inductive Outcome where
  | abort (code : Nat)
  | scales (base quote : Cell)
  deriving DecidableEq, Repr

def saved (s : Machine) : Bool :=
  get s 31 == .ptr 48 && s.memory 48 == .saved 1 && s.memory 64 == .saved 12 &&
    ([2,3,4,5,6,7,8,9,23,24].zipIdx).all fun (r,i) =>
      s.memory (216 + i*8) == .saved r

def execute (world : Asset → Reply) :
    Nat → Nat → Machine → Option (List Asset × Outcome)
  | 0, _, _ => none
  | fuel+1, pc, s => do
    if pc = 1059 then
      guard (saved s)
      return (s.queries, .scales (s.memory 72) (s.memory 80))
    let w ← fetch pc
    let op := w / 16777216
    let x := w / 65536 % 256
    let y := w / 256 % 256
    if w = 0x60000004 then
      guard (get s 10 = .publishedError ∧ ([12,13,14,15].all fun j => get s j == .raw 0))
      let .raw code := get s 11 | none
      return (s.queries, .abort code)
    else if op = 0x46 then
      guard (x ≤ 1)
      let dest ← AuctionLoop.target pc w x
      if x = 1 then
        guard (dest = 160 ∧ get s 11 = .raw 1 ∧ get s 13 = .raw 1)
      execute world fuel dest (if x = 1 then set s 1 (.raw (pc+1)) else s)
    else if op = 0x48 then
      guard (w = 0x48000100 ∧ get s 31 = .ptr 48 ∧ get s 10 = .ptr 320 ∧ get s 11 = .raw 1)
      let .raw dest := get s 1 | none
      execute world fuel dest s
    else if op = 0x40 ∨ op = 0x41 then
      let .raw a := get s x | none
      let .raw b := get s y | none
      guard (w%256 < 128)
      execute world fuel (if (op = 0x40 ↔ a = b) then pc+w%256 else pc+1) s
    else execute world fuel (pc+1) (← step world w s)

def trace (base quote : Reply) :=
  execute (fun a => if a = .base then base else quote) 160 1003 start

def param (a : Asset) (r : Reply) :=
  if r = .explicit then Cell.scale a else Cell.fallback

theorem paths (b q : Reply) :
    trace b q = some (if b = .missing then ([.base],.abort 35)
      else if q = .missing then ([.base,.quote],.abort 35)
      else ([.base,.quote],.scales (param .base b) (param .quote q))) := by
  cases b <;> cases q <;> decide +kernel

def response (present : Bool) (field : Option (Fin 29)) : Reply :=
  if !present then .missing else if field.isSome then .explicit else .noScale

def scalar (g : Grid) : Cell → Option Nat
  | .scale .base => g.baseScale.map Fin.val
  | .scale .quote => g.quoteScale.map Fin.val
  | .fallback => some 28
  | _ => none

def scales (g : Grid) (base quote : Bool) : Option (Except Cause (Nat × Nat)) := do
  let (requests, outcome) ← trace (response base g.baseScale) (response quote g.quoteScale)
  match outcome with
  | .abort code =>
    guard (code = 35)
    match requests with
    | [.base] => return .error .base
    | [.base,.quote] => return .error .quote
    | _ => none
  | .scales b q =>
    guard (requests = [.base,.quote])
    return .ok (← scalar g b, ← scalar g q)

theorem loaded (g : Grid) (base quote : Bool) :
    scales g base quote = some
      (if !base then .error .base else if !quote then .error .quote
       else .ok ((g.baseScale.getD 28).val, (g.quoteScale.getD 28).val)) := by
  unfold scales
  rw [paths]
  cases g with
  | mk lo hi step b q =>
    cases base <;> cases quote <;> cases b <;> cases q <;> rfl

/-- Source-level guards and action constructor around the projected calls.
    The storage writes and trigger action are still described by the source. -/
def close (g : Grid) (read : Read) (active : Nat) (native : Bool)
    (status deadline now : Nat) (base quote : Bool) : Option (Except Cause Action) := do
  if status ≠ 1 then
    return if native then .ok ⟨none,true⟩ else .error .inactive
  if now < deadline then
    return if native then .ok ⟨none,false⟩ else .error .early
  if active = 0 then return .ok ⟨some (blank g 0,now),native⟩
  match ← scales g base quote with
  | .error f => return .error f
  | .ok pair =>
    guard (pair = ((g.baseScale.getD 28).val, (g.quoteScale.getD 28).val))
    return (← AuctionGrid.run read g).bind fun e => .ok ⟨some (e,now),native⟩

theorem linked {i : Image} {g : Grid} {read : Read}
    (lower : 0 < g.lower) (space : 0 < g.spacing) (h : Extends i g read)
    (active : Nat) (native : Bool) (status deadline now : Nat) (base quote : Bool) :
    close g read active native status deadline now base quote =
    some (invoke i.table i.side i.key i.stop active g native status deadline now base quote) := by
  unfold close invoke
  rw [loaded, AuctionGrid.evaluated lower space h]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases base <;> cases quote <;> simp [guard, bind, Option.bind]

end SoraSwap.AuctionScales
