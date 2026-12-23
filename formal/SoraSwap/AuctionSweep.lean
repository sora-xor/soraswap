/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionLoop

/-!
Partial symbolic execution of compute_clearing and quantity_distance.
The two scales occupy the caller frame on entry. The totals call is the
only external continuation inside this sweep. See AUCTION_SWEEP.md.
-/
namespace SoraSwap.AuctionSweep
open AuctionClose.Projection (Grid)
open AuctionTotals.Projection (Record Totals update imbalance)
open AuctionErrors.Projection (Cause sweep)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def entryCode : List Nat :=
  [0x340a0038, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08,
   0x341d0006, 0x311f1d28, 0x341d0027, 0x311f1d30, 0x341d0027, 0x311f1d38,
   0x341d0027, 0x311f1d40, 0x341d0027, 0x311f1d48, 0x341d0006, 0x311f1d50,
   0x341d0006, 0x311f1d58, 0x201d1500, 0x311f1d60, 0x340b0039, 0x300a1f28,
   0x6201010c, 0x410a0002, 0x46000168, 0x340a003a, 0x60000050, 0x200b0a00,
   0x340a0001, 0x62010036, 0x30150a08, 0x200b1500, 0x300a1f60, 0x6201010e,
   0x410a0002, 0x4600002a, 0x301b1f30, 0x201d1b00, 0x311f1d68, 0x301b1f38,
   0x201d1b00, 0x311f1d70, 0x301b1f40, 0x201d1b00, 0x311f1d78, 0x301b1f48,
   0x201d1b00, 0x351a0030, 0x011c1f1a, 0x311c1d00, 0x301b1f50, 0x201d1b00,
   0x351a0013, 0x011c1f1a, 0x311c1d00, 0x301b1f58, 0x201d1b00, 0x351a0024,
   0x011c1f1a, 0x311c1d00]
def bodyCode : List Nat :=
  [0x301b1f60, 0x351a0034, 0x011d1f1a, 0x311d1b80, 0x301b1f18, 0x311d1b88,
   0x301b1f20, 0x311d1b90, 0x351a0035, 0x010a1f1a, 0x350b0011, 0x351a0036,
   0x010c1f1a, 0x350d0011, 0x4601125b, 0x351a0037, 0x011b1f1a, 0x30171b80,
   0x30181b88, 0x30031b90, 0x351a0034, 0x011d1f1a, 0x311d1780, 0x311d1888,
   0x351a0035, 0x010a1f1a, 0x350b0028, 0x351a0036, 0x010c1f1a, 0x350d0004,
   0x4601098b, 0x351a0037, 0x011b1f1a, 0x30041b80, 0x200a0300, 0x300b1f38,
   0x6201014e, 0x410a0002, 0x46000037, 0x20160001, 0x20151600, 0x41150002,
   0x46000041, 0x20051800, 0x20060300, 0x20071700, 0x20080400, 0x301b1f60,
   0x201d1b00, 0x351a003b, 0x011c1f1a, 0x311c1d00, 0x301b1f60, 0x201d1b00,
   0x351a003c, 0x011c1f1a, 0x311c1d00, 0x340a003a, 0x60000050, 0x200b0a00,
   0x340a0001, 0x62010036, 0x30140a08, 0x200b1400, 0x300a1f60, 0x6201010a,
   0x410a0002, 0x4600004d, 0x201d0500, 0x311f1d68, 0x201d0600, 0x311f1d70,
   0x201d0700, 0x311f1d78, 0x201d0800, 0x351a0030, 0x011c1f1a, 0x311c1d00,
   0x351a003b, 0x011b1f1a, 0x301b1b00, 0x201d1b00, 0x351a0013, 0x011c1f1a,
   0x311c1d00, 0x351a003c, 0x011b1f1a, 0x301b1b00, 0x201d1b00, 0x351a0024,
   0x011c1f1a, 0x311c1d00, 0x4600ff93, 0x200a0300, 0x300b1f38, 0x6201014a,
   0x400a0002, 0x46000005, 0x20160000, 0x20141600, 0x20151400, 0x4600ffc4,
   0x200a0400, 0x300b1f48, 0x6201014c, 0x20140a00, 0x4600fffa, 0x200a0300,
   0x300b1f38, 0x6201014a, 0x400a0002, 0x46000019, 0x20160000, 0x20151600,
   0x41150002, 0x4600001a, 0x301b1f60, 0x20161b00, 0x301b1f30, 0x20051b00,
   0x301b1f38, 0x20061b00, 0x301b1f40, 0x20071b00, 0x301b1f48, 0x20081b00,
   0x301b1f50, 0x201d1b00, 0x351a003b, 0x011c1f1a, 0x311c1d00, 0x201d1600,
   0x351a003c, 0x011c1f1a, 0x311c1d00, 0x4600ffb2, 0x200a0400, 0x300b1f48,
   0x6201014a, 0x20150a00, 0x4600ffe6, 0x301b1f58, 0x20161b00, 0x4600ffe7,
   0x340a003d, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08,
   0x200b1500, 0x300a1f60, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010105,
   0x20180a00, 0x340b0002, 0x300a1f28, 0x200c0000, 0x200d0000, 0x200e0000,
   0x62010105, 0x201d0a00, 0x311f1d28, 0x201d0500, 0x311f1d30, 0x201d0600,
   0x311f1d38, 0x201d0700, 0x311f1d40, 0x201d0800, 0x311f1d48, 0x351a003b,
   0x011b1f1a, 0x301b1b00, 0x201d1b00, 0x311f1d50, 0x351a003c, 0x011b1f1a,
   0x301b1b00, 0x201d1b00, 0x311f1d58, 0x201d1800, 0x311f1d60, 0x4600ff0e]
def capCode : List Nat :=
  [0x301b1f30, 0x201d1b00, 0x311f1d68, 0x301b1f38, 0x201d1b00, 0x311f1d70,
   0x301b1f40, 0x201d1b00, 0x311f1d78, 0x301b1f48, 0x201d1b00, 0x351a0030,
   0x011c1f1a, 0x311c1d00, 0x301b1f50, 0x201d1b00, 0x351a0013, 0x011c1f1a,
   0x311c1d00, 0x301b1f58, 0x201d1b00, 0x351a0024, 0x011c1f1a, 0x311c1d00,
   0x4600fea4]
def distanceCode : List Nat :=
  [0x201f1fe0, 0x311f0c08, 0x311f1710, 0x311f1818, 0x201b0a00, 0x30181b00,
   0x30171b08, 0x200a1800, 0x200b1700, 0x6201014f, 0x410a0002, 0x4600000c,
   0x200a1800, 0x200b1700, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010144,
   0x301d1f08, 0x311d0a00, 0x200a1d00, 0x350b0004, 0x4600000c, 0x200a1700,
   0x200b1800, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010144, 0x301d1f08,
   0x311d0a00, 0x200a1d00, 0x350b0004, 0x46000001, 0x30171f10, 0x30181f18,
   0x201f1f20, 0x48000100]

inductive Cell where
  | raw (n : Nat) | ptr (n : Nat) | path (n : Nat) | bytes (n : Nat) | decoded (n : Nat)
  | schema | zero | one | cap | qtyZero | baseScale | quoteScale | lower | upper | spacing
  | index | tick | first | last | matched | gap | bids | asks | nextIndex | nextTick
  | volume | bid | ask | distance | unused
  deriving DecidableEq, Repr

structure State where
  regs : Nat → Cell
  frame : Nat → Cell

inductive Score where
  | more | closer | tied | wider | less
  deriving DecidableEq, Repr

/-- Oracle for comparisons between symbolic inputs. Every field is
    instantiated by comparing the corresponding mathematical values. -/
structure Tests where
  room : Bool := false
  over : Bool := false
  left : Bool := false
  score : Score := .less
  finalTick : Bool := false

def ptr : Nat → Option Cell
  | 1 => some .schema
  | 2 => some .one
  | 6 => some .zero
  | 39 => some .qtyZero
  | 57 => some .cap
  | 56 => some (.path 56)
  | 58 => some (.path 58)
  | 61 => some (.path 61)
  | _ => none

def literal : Nat → Option Nat
  | 4 => some 1 | 17 => some 3 | 40 => some 2
  | 19 => some 136 | 36 => some 144 | 48 => some 128
  | 52 => some 376 | 53 => some 248 | 54 => some 272 | 55 => some 400
  | 59 => some 152 | 60 => some 160
  | _ => none

def get (s : State) (r : Nat) := if r = 0 then Cell.raw 0 else s.regs r
def set (s : State) (r : Nat) (v : Cell) : State :=
  {s with regs := fun i => if r = i then v else s.regs i}
def store (s : State) (a : Nat) (v : Cell) : State :=
  {s with frame := fun i => if a = i then v else s.frame i}

-- Bias stack addresses by 32 to accommodate the distance helper below SP.
def address (base byte : Nat) :=
  if byte < 128 then some (base+byte)
  else if base+byte ≥ 256 then some (base+byte-256) else none

def flag (b : Bool) := Cell.raw b.toNat

def host (t : Tests) (w : Nat) (s : State) : Option Cell :=
  match w, get s 10, get s 11 with
  | 0x60000050, .path n, _ => some (.bytes n)
  | 0x62010036, .schema, .bytes n => some (.decoded n)
  | 0x6201010c, .index, .cap => some (flag t.room)
  | 0x6201010e, .tick, .upper => some (flag t.over)
  | 0x6201010a, .tick, .upper => some (flag t.finalTick)
  | 0x6201014f, .bid, .ask => some (flag t.left)
  | 0x6201014e, .volume, .matched => some (flag (t.score == .more))
  | 0x6201014a, .volume, .matched => some (flag (t.score != .more && t.score != .less))
  | 0x6201014c, .distance, .gap => some (flag (t.score == .closer))
  | 0x6201014a, .distance, .gap => some (flag (t.score == .tied))
  | op, x, y => do
    guard (get s 12 = .raw 0 ∧ get s 13 = .raw 0 ∧ get s 14 = .raw 0)
    match op, x, y with
    | 0x62010144, .bid, .ask => if t.left then some .distance else none
    | 0x62010144, .ask, .bid => if !t.left then some .distance else none
    | 0x62010105, .tick, .spacing => some .nextTick
    | 0x62010105, .index, .one => some .nextIndex
    | _, _, _ => none

def step (t : Tests) (w : Nat) (s : State) : Option State := do
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  match w / 16777216 with
  | 0x01 =>
    let .ptr a := get s y | none
    let .raw b := get s z | none
    return set s x (.ptr (a+b))
  | 0x20 =>
    if z = 0 then return set s x (get s y)
    match get s y with
    | .ptr a => return set s x (.ptr (← address a z))
    | .raw 0 => if z < 128 then some (set s x (.raw z)) else none
    | _ => none
  | 0x30 =>
    match get s y with
    | .ptr a =>
      let off ← address a z
      return set s x (s.frame off)
    | .decoded n =>
      guard (z = 8)
      match n with
      | 56 => return set s x .lower
      | 58 => return set s x .upper
      | 61 => return set s x .spacing
      | _ => none
    | _ => none
  | 0x31 =>
    let .ptr a := get s x | none
    let off ← address a z
    return store s off (get s y)
  | 0x34 => return set s x (← ptr (w % 65536))
  | 0x35 => return set s x (.raw (← literal (w % 65536)))
  | _ => return set s 10 (← host t w s)

def fetch (pc : Nat) : Option Nat :=
  if 1059 ≤ pc ∧ pc < 1121 then entryCode[pc-1059]?
  else if 1138 ≤ pc ∧ pc < 1324 then bodyCode[pc-1138]?
  else if 1445 ≤ pc ∧ pc < 1470 then capCode[pc-1445]?
  else if 3611 ≤ pc then distanceCode[pc-3611]? else none

/-- Calls stop at the callee entry, except for the small distance helper.
    The word-level continuation checks the actual argument and result slots. -/
def execute (t : Tests) (stop : Nat) : Nat → Nat → State → Option State
  | 0, _, _ => none
  | fuel+1, pc, s => do
    if pc = stop then return s
    let w ← fetch pc
    let op := w / 16777216
    let x := w / 65536 % 256
    let y := w / 256 % 256
    if op = 0x46 then
      guard (x ≤ 1)
      let dest ← AuctionLoop.target pc w x
      execute t stop fuel dest (if x = 1 then set s 1 (.raw (pc+1)) else s)
    else if op = 0x48 then
      guard (w = 0x48000100)
      let .raw ret := get s 1 | none
      execute t stop fuel ret s
    else if op = 0x40 ∨ op = 0x41 then
      let .raw a := get s x | none
      let .raw b := get s y | none
      guard (w % 256 < 128)
      execute t stop fuel (if (op = 0x40 ↔ a = b) then pc+w%256 else pc+1) s
    else
      execute t stop fuel (pc+1) (← step t w s)

def start : State :=
  ⟨fun r => if r = 31 then .ptr 32 else .unused,
   fun p => match p-32 with
    | 24 => .baseScale | 32 => .quoteScale | 40 => .index | 48 => .asks
    | 56 => .matched | 64 => .bids | 72 => .gap | 80 => .first
    | 88 => .last | 96 => .tick | _ => .unused⟩

def readSlots (s : State) (slots : List Nat) := slots.map fun i => s.frame (32+i)
def current := [40,48,56,64,72,80,88,96]
def result := [104,112,120,128,136,144]

def checkpoint (s : State) : Bool :=
  get s 31 == .ptr 32 && readSlots s [24,32] == [.baseScale,.quoteScale]

def init : Option (List Cell) := do
  let s ← execute {} 1081 24 1059 {start with frame := fun i =>
    if i = 56 then .baseScale else if i = 64 then .quoteScale else .unused}
  guard (checkpoint s)
  return readSlots s current

theorem started : init = some [.zero,.qtyZero,.qtyZero,.qtyZero,.qtyZero,.zero,.zero,.lower] := by
  decide +kernel

def old : List Cell := [.asks,.matched,.bids,.gap,.first,.last]

def head (room over : Bool) : Option Bool := do
  let visit := room && !over
  let s ← execute {room,over} (if visit then 5851 else 1121) 60 1081 start
  guard (checkpoint s)
  if visit then
    guard ([get s 1,get s 10,get s 11,get s 12,get s 13] =
      [.raw 1153,.ptr 280,.raw 3,.ptr 304,.raw 3])
    guard (readSlots s [248,256,264] = [.tick,.baseScale,.quoteScale])
    guard (readSlots s current = [.index] ++ old ++ [.tick])
  else
    guard (readSlots s result = old)
  return visit

theorem header (room over : Bool) : head room over = some (room && !over) := by
  cases room <;> cases over <;> decide +kernel

def supplied : State := store (store (store start 304 .bid) 312 .ask) 320 .volume

def distance (left : Bool) : Option (List Cell) := do
  let s ← execute {left} 1172 70 1153 supplied
  guard (checkpoint s)
  guard (readSlots s current = [.index] ++ old ++ [.tick])
  return [get s 23,get s 24,get s 3,get s 4]

theorem measured (left : Bool) :
    distance left = some [.bid,.ask,.volume,.distance] := by
  cases left <;> decide +kernel

def measuredState : State :=
  set (set (set (set start 23 .bid) 24 .ask) 3 .volume) 4 .distance

def rank (score : Score) : Option (List Cell) := do
  let s ← execute {score} 1195 66 1172 measuredState
  guard (checkpoint s)
  guard (readSlots s [40,96] = [.index,.tick])
  return [get s 5,get s 6,get s 7,get s 8] ++ readSlots s [152,160]

def chosen : Score → List Cell
  | .more | .closer => [.ask,.volume,.bid,.distance,.tick,.tick]
  | .tied => [.asks,.matched,.bids,.gap,.first,.tick]
  | _ => old

theorem ranked (score : Score) : rank score = some (chosen score) := by
  cases score <;> decide +kernel

-- A fresh symbolic record stands for the six words selected above.
def staged : State :=
  let input := {start with frame := fun p =>
    if p ∈ [56,64,72,128] then start.frame p else .unused}
  let s := set (set (set (set input 5 .asks) 6 .matched) 7 .bids) 8 .gap
  store (store s 184 .first) 192 .last

def advance (finalTick : Bool) : Option (List Cell) := do
  let s ← execute {finalTick} (if finalTick then 1121 else 1081) 60 1195 staged
  guard (checkpoint s)
  return readSlots s (if finalTick then result else current)

theorem advanced (finalTick : Bool) :
    advance finalTick = some (if finalTick then old else [.nextIndex] ++ old ++ [.nextTick]) := by
  cases finalTick <;> decide +kernel

def classify (w : Record) (v : Totals) : Score :=
  if v.volume > w.matched then .more
  else if v.volume = w.matched then
    if imbalance v < w.gap then .closer
    else if imbalance v = w.gap then .tied else .wider
  else .less

def value (w : Record) (tick : Nat) (v : Totals) : Cell → Option Nat
  | .tick => some tick | .first => some w.first | .last => some w.last
  | .asks => some w.asks | .matched => some w.matched | .bids => some w.bids
  | .gap => some w.gap | .distance => some (imbalance v)
  | .bid => some v.bid | .ask => some v.ask | .volume => some v.volume
  | _ => none

def rotate (w : Record) (tick : Nat) (v : Totals) : Option Record := do
  let args ← distance (decide (v.bid ≥ v.ask))
  guard (args = [.bid,.ask,.volume,.distance])
  let words ← rank (classify w v)
  let [a,b,c,d,e,f] := words.map (value w tick v) | none
  let some ask := a | none
  let some vol := b | none
  let some bid := c | none
  let some gap := d | none
  let some first := e | none
  let some last := f | none
  return ⟨first,last,vol,gap,bid,ask⟩

theorem rotated (w : Record) (tick : Nat) (v : Totals) :
    rotate w tick v = some (update w tick v) := by
  unfold rotate
  rw [measured, ranked]
  by_cases bigger : v.volume > w.matched
  · simp [classify, bigger, chosen, update, value, guard]
  by_cases same : v.volume = w.matched
  · by_cases better : imbalance v < w.gap
    · simp [classify, same, better, chosen, update, value, guard]
    by_cases equal : imbalance v = w.gap
    · simp [classify, same, equal, chosen, update, value, guard]
    · simp [classify, same, better, equal, chosen, old, update, value, guard]
  · simp [classify, bigger, same, chosen, old, update, value, guard]

abbrev Read := Nat → Except Cause Totals

def walk (read : Read) (g : Grid) : Nat → Nat → Nat → Record → Option (Except Cause Record)
  | 0, index, tick, w => do
    let more ← head (decide (index < 64)) (decide (tick > g.upper))
    if more then none else some (.ok w)
  | n+1, index, tick, w => do
    let more ← head (decide (index < 64)) (decide (tick > g.upper))
    if !more then return .ok w
    match read tick with
    | .error f => return .error f
    | .ok v =>
      let best ← rotate w tick v
      let slots ← advance (decide (tick = g.upper))
      if slots = old then return .ok best
      if slots = [.nextIndex] ++ old ++ [.nextTick] then
        walk read g n (index+1) (tick+g.spacing) best
      else none

def run (read : Read) (g : Grid) : Option (Except Cause Record) := do
  let slots ← init
  guard (slots = [.zero,.qtyZero,.qtyZero,.qtyZero,.qtyZero,.zero,.zero,.lower])
  walk read g 64 0 g.lower ⟨0,0,0,0,0,0⟩

theorem walked (read : Read) (g : Grid) (fuel index tick : Nat) (w : Record)
    (budget : index + fuel = 64) :
    walk read g fuel index tick w = some (sweep read g fuel tick w) := by
  induction fuel generalizing index tick w with
  | zero =>
    have off : ¬ index < 64 := by omega
    simp [walk, header, off, sweep]
  | succ n ih =>
    have room : index < 64 := by omega
    by_cases over : tick > g.upper
    · simp [walk, header, room, over, sweep]
    cases h : read tick with
    | error f => simp [walk, header, room, over, h, sweep, bind, Except.bind]
    | ok v =>
      by_cases done : tick = g.upper
      · subst tick
        simp [walk, header, room, h, sweep, rotated, advanced, bind, Except.bind]
      · have step := ih (index+1) (tick+g.spacing) (update w tick v) (by omega)
        simp [walk, header, room, over, done, h, sweep, rotated, advanced, old, step, bind, Except.bind]

theorem linked (read : Read) (g : Grid) :
    run read g = some (sweep read g 64 g.lower ⟨0,0,0,0,0,0⟩) := by
  unfold run
  rw [started]
  exact walked read g 64 0 g.lower _ rfl

end SoraSwap.AuctionSweep
