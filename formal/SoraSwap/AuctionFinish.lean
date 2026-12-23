/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionReads

/-!
EpochAuction.compute_clearing from the sweep exit at 1121 to the return
at 1485. Symbolically execute both sides of every data-dependent branch.
Retain the totals call as a tree node, so a failed midpoint observation
cannot select a fallback. Scales, saved registers and result pointers
are supplied by the enclosing frame.
-/
namespace SoraSwap.AuctionFinish

open AuctionClose.Projection (Grid blank)
open AuctionSettlement (Epoch)
open AuctionTotals.Projection (Totals Record imbalance)
open AuctionErrors.Projection (Cause)

def emptyWords : List Nat :=
  [0x340b0027, 0x300a1f70, 0x6201014a, 0x410a0002, 0x460000c7, 0x301d1f10,
   0x341b0006, 0x311d1b00, 0x341b0027, 0x311d1b08, 0x341b0027, 0x311d1b10,
   0x341b0027, 0x311d1b18, 0x200a1d00, 0x350b0023, 0x4600014d]
def midpointWords : List Nat :=
  [0x351a0024, 0x010a1f1a, 0x300a0a00, 0x351a0013, 0x010b1f1a, 0x300b0b00,
   0x200c0000, 0x200d0000, 0x200e0000, 0x62010106, 0x20180a00, 0x340a003d,
   0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08, 0x200a1800,
   0x200b1500, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010108, 0x340b0018,
   0x62010108, 0x20180a00, 0x200a1800, 0x340b0006, 0x6201010e, 0x410a0002,
   0x4600004d, 0x340a003d, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036,
   0x30150a08, 0x200a1800, 0x200b1500, 0x200c0000, 0x200d0000, 0x200e0000,
   0x62010107, 0x200b0a00, 0x351a0013, 0x010a1f1a, 0x300a0a00, 0x62010105,
   0x20180a00, 0x351a0034, 0x011d1f1a, 0x311d1880, 0x301b1f18, 0x311d1b88,
   0x301b1f20, 0x311d1b90, 0x351a0035, 0x010a1f1a, 0x350b0011, 0x351a0036,
   0x010c1f1a, 0x350d0011, 0x46011171, 0x351a0037, 0x011b1f1a, 0x30171b80,
   0x30091b88, 0x30161b90, 0x200a1600, 0x300b1f70, 0x6201014a, 0x400a0002,
   0x4600000e, 0x20160000, 0x20151600, 0x41150002, 0x4600001f, 0x301d1f10,
   0x311d1800, 0x301b1f70, 0x311d1b08, 0x311d1710, 0x311d0918, 0x200a1d00,
   0x350b0023, 0x4600003d, 0x351a0034, 0x011d1f1a, 0x311d1780, 0x311d0988,
   0x351a0035, 0x010a1f1a, 0x350b0028, 0x351a0036, 0x010c1f1a, 0x350d0004,
   0x4601088f, 0x351a0037, 0x011b1f1a, 0x30161b80, 0x200a1600, 0x351a0030,
   0x010b1f1a, 0x300b0b00, 0x6201014a, 0x20150a00, 0x4600ffe1, 0x301d1f10,
   0x351a0013, 0x011b1f1a, 0x301b1b00, 0x311d1b00, 0x301b1f70, 0x311d1b08,
   0x301b1f78, 0x311d1b10, 0x301b1f68, 0x311d1b18, 0x200a1d00, 0x350b0023,
   0x4600001a]
def returnWords : List Nat :=
  [0x351a0033, 0x011b1f1a, 0x30021b80, 0x30031b88, 0x30041b90, 0x30051b98,
   0x30061ba0, 0x30071ba8, 0x30081bb0, 0x30091bb8, 0x30171bc0, 0x30181bc8,
   0x30011f00, 0x351a003e, 0x011f1f1a, 0x48000100]

def program (pc : Nat) : Option Nat :=
  if pc < 1121 then none
  else if pc < 1324 then emptyWords[pc-1121]?
  else if pc < 1470 then midpointWords[pc-1324]?
  else returnWords[pc-1470]?

inductive Price where
  | zero | two | first | last | spacing
  | add (a b : Price)
  | sub (a b : Price)
  | mul (a b : Price)
  | div (a b : Price)
  deriving DecidableEq, Repr

inductive Qty where
  | zero | matched | bids | asks | gap
  | volume | bid | ask
  | distance (a b : Qty)
  deriving DecidableEq, Repr

inductive Tree where
  | output (tick : Price) (m b a : Qty)
  | totals (tick : Price) (next : Tree)
  | equal (x y : Qty) (yes no : Tree)
  | greater (x y : Price) (yes no : Tree)
  deriving DecidableEq, Repr

inductive Cell where
  | raw (n : Nat) | address (n : Nat) | saved (r : Nat)
  | link | result | base | quote | path | schema | encoded | decoded
  | int (p : Price) | qty (q : Qty) | unset
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  regs : Nat → Cell
  frame : Nat → Cell
  output : Nat → Cell

def initial : Nat → Cell
  | 0 => .link
  | 16 => .result
  | 24 => .base
  | 32 => .quote
  | 104 => .qty .asks
  | 112 => .qty .matched
  | 120 => .qty .bids
  | 128 => .qty .gap
  | 136 => .int .first
  | 144 => .int .last
  | 232 => .saved 23
  | 240 => .saved 24
  | p => if 168 ≤ p ∧ p ≤ 224 ∧ p % 8 = 0 then .saved (2+(p-168)/8) else .unset

def start : State :=
  ⟨1121, fun r => if r = 31 then .address 0 else .unset, initial, fun _ => .unset⟩

def reg (s : State) (r : Nat) := if r = 0 then Cell.raw 0 else s.regs r

def put (s : State) (r : Nat) (v : Cell) : State :=
  {s with regs := fun k => if k = r then v else s.regs k}

def ptr : Nat → Option Cell
  | 1 => some .schema
  | 6 => some (.int .zero)
  | 24 => some (.int .two)
  | 39 => some (.qty .zero)
  | 61 => some .path
  | _ => none

def word : Nat → Option Nat
  | 4 => some 1
  | 17 => some 3
  | 19 => some 136
  | 35 => some 4
  | 36 => some 144
  | 40 => some 2
  | 48 => some 128
  | 51 => some 296
  | 52 => some 376
  | 53 => some 248
  | 54 => some 272
  | 55 => some 400
  | 62 => some 304
  | _ => none

def load (s : State) (r z : Nat) : Option Cell := do
  match reg s r with
  | .address p =>
    let k ← AuctionReads.displacement p z
    if k ≥ 304 ∨ k % 8 ≠ 0 ∨ s.frame k = .unset then none
    return s.frame k
  | .decoded => if z = 8 then some (.int .spacing) else none
  | _ => none

def spill (s : State) (p : Nat) (v : Cell) : State :=
  {s with frame := fun k => if k = p then v else s.frame k}

def store (s : State) (r src z : Nat) : Option State := do
  match reg s r with
  | .address p =>
    let k ← AuctionReads.displacement p z
    if k < 248 ∨ k ≥ 272 ∨ k % 8 ≠ 0 then none
    return spill s k (reg s src)
  | .result =>
    if z > 24 ∨ z % 8 ≠ 0 then none
    return {s with output := fun k => if k = z then reg s src else s.output k}
  | _ => none

def arithmetic (w : Nat) (x y : Price) : Option Price :=
  match w with
  | 0x62010105 => some (.add x y)
  | 0x62010106 => some (.sub x y)
  | 0x62010107 => some (.mul x y)
  | 0x62010108 => some (.div x y)
  | _ => none

def step (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  match w / 16777216 with
  | 0x01 =>
    let .address p := reg s y | none
    let .raw d := reg s z | none
    return put t x (.address (p+d))
  | 0x20 =>
    if z ≠ 0 then none
    return put t x (reg s y)
  | 0x30 => return put t x (← load s y z)
  | 0x31 => store t x y z
  | 0x34 => return put t x (← ptr (w % 65536))
  | 0x35 => return put t x (.raw (← word (w % 65536)))
  | 0x40 | 0x41 =>
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if z ≥ 128 then none
    if w / 16777216 = 0x40 ↔ a = b then return {s with pc := s.pc+z}
    return t
  | 0x46 => return {s with pc := ← AuctionLoop.target s.pc w 0}
  | _ =>
    match w, reg s 10, reg s 11 with
    | 0x60000050, .path, _ => return put t 10 .encoded
    | 0x62010036, .schema, .encoded => return put t 10 .decoded
    | _, .int a, .int b =>
      if reg s 12 ≠ .raw 0 ∨ reg s 13 ≠ .raw 0 ∨ reg s 14 ≠ .raw 0 then none
      return put t 10 (.int (← arithmetic w a b))
    | _, _, _ => none

-- Only the specified callee saves, stack and output table are kept.
def afterCall (s : State) (args results : Nat) : Option State := do
  if reg s 10 ≠ .address 248 ∨ reg s 11 ≠ .raw args ∨ reg s 12 ≠ .address 272 ∨
      reg s 13 ≠ .raw results ∨ reg s 31 ≠ .address 0 then none
  return {s with
    pc := s.pc+1
    regs := fun i => if i ∈ [2,3,4,5,6,7,8,9,23,24,31] then s.regs i else .unset
    frame := fun k => if k < 248 then s.frame k else .unset}

def publish (s : State) : Option Tree := do
  if reg s 10 ≠ .result ∨ reg s 11 ≠ .raw 4 ∨ reg s 31 ≠ .address 304 ∨
      reg s 1 ≠ .link ∨ ![2,3,4,5,6,7,8,9,23,24].all (fun r => reg s r == .saved r) then none
  let .int p := s.output 0 | none
  let .qty m := s.output 8 | none
  let .qty b := s.output 16 | none
  let .qty a := s.output 24 | none
  return .output p m b a

def trace (atPC : Nat → Option Nat) (s : State) : Nat → Option Tree
  | 0 => none
  | n+1 => do
    let w ← atPC s.pc
    let yes := put {s with pc := s.pc+1} 10 (.raw 1)
    let no := put {s with pc := s.pc+1} 10 (.raw 0)
    if w = 0x6201014a then
      let .qty a := reg s 10 | none
      let .qty b := reg s 11 | none
      return .equal a b (← trace atPC yes n) (← trace atPC no n)
    if w = 0x6201010e then
      let .int a := reg s 10 | none
      let .int b := reg s 11 | none
      return .greater a b (← trace atPC yes n) (← trace atPC no n)
    if w / 65536 = 0x4601 then
      let dst ← AuctionLoop.target s.pc w 1
      if dst = 5851 then
        let t ← afterCall s 3 3
        let .int p := s.frame 248 | none
        if s.frame 256 ≠ .base ∨ s.frame 264 ≠ .quote then none
        let u := spill (spill (spill t 272 (.qty .bid)) 280 (.qty .ask)) 288 (.qty .volume)
        return .totals p (← trace atPC u n)
      if dst = 3611 then
        let t ← afterCall s 2 1
        let .qty a := s.frame 248 | none
        let .qty b := s.frame 256 | none
        trace atPC (spill t 272 (.qty (.distance a b))) n
      else none
    else if w = 0x48000100 then publish s
    else trace atPC (← step s w) n

def steps := Price.div (.div (.sub .last .first) .spacing) .two
def midpoint := Price.add .first (.mul steps .spacing)
def fallback := Tree.output .first .matched .bids .asks

def expected :=
  Tree.equal .matched .zero (.output .zero .zero .zero .zero)
    (.greater steps .zero
      (.totals midpoint
        (.equal .volume .matched
          (.equal (.distance .bid .ask) .gap
            (.output midpoint .matched .bid .ask) fallback)
          fallback))
      fallback)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem shape : trace program start 160 = some expected := by decide +kernel

def Price.eval (g : Grid) (w : Record) : Price → Int
  | .zero => 0
  | .two => 2
  | .first => w.first
  | .last => w.last
  | .spacing => g.spacing
  | .add a b => a.eval g w + b.eval g w
  | .sub a b => a.eval g w - b.eval g w
  | .mul a b => a.eval g w * b.eval g w
  | .div a b => (a.eval g w).tdiv (b.eval g w)

def Qty.eval (w : Record) (v : Totals) : Qty → Nat
  | .zero => 0
  | .matched => w.matched
  | .gap => w.gap
  | .bids => w.bids
  | .asks => w.asks
  | .volume => v.volume
  | .bid => v.bid
  | .ask => v.ask
  | .distance x y => imbalance ⟨x.eval w v,y.eval w v,0⟩

abbrev Reader := Nat → Except Cause Totals

def Tree.eval (read : Reader) (g : Grid) (w : Record) : Tree → Totals → Except Cause Epoch
  | .output p m b a, v =>
    .ok (AuctionClose.Cache.store g (p.eval g w).toNat (m.eval w v) (b.eval w v,a.eval w v))
  | .totals p k, _ => (read (p.eval g w).toNat).bind (k.eval read g w)
  | .equal a b y n, v =>
    if a.eval w v = b.eval w v then y.eval read g w v else n.eval read g w v
  | .greater a b y n, v =>
    if a.eval g w > b.eval g w then y.eval read g w v else n.eval read g w v

def run (read : Reader) (g : Grid) (w : Record) : Option (Except Cause Epoch) :=
  (trace program start 160).map fun tree => tree.eval read g w ⟨0,0,0⟩

-- The step difference is signed before the guard. Even if the extrema
-- are reversed, no negative step count can reach the totals call.
private theorem clip (x : Int) (n : Nat) : (x.tdiv n).toNat = x.toNat / n := by
  cases x with
  | ofNat k =>
    change ((↑k : Int).tdiv ↑n).toNat = k / n
    rw [← Int.ofNat_tdiv,Int.toNat_natCast]
  | negSucc k =>
    have h : (Int.negSucc k).tdiv n ≤ 0 := by
      change (-(↑(k+1) : Int)).tdiv n ≤ 0
      rw [Int.neg_tdiv]
      have := Int.tdiv_nonneg (Int.natCast_nonneg (k+1)) (Int.natCast_nonneg n)
      omega
    rw [Int.toNat_of_nonpos h]
    simp

theorem step_count (g : Grid) (w : Record) :
    (steps.eval g w).toNat = (w.last - w.first) / g.spacing / 2 := by
  change (((↑w.last - ↑w.first : Int).tdiv ↑g.spacing).tdiv ↑(2:Nat)).toNat = _
  rw [clip,clip,Int.toNat_sub]

theorem recompute (g : Grid) (w : Record) (pos : steps.eval g w > 0) :
    (midpoint.eval g w).toNat =
      w.first + (w.last - w.first) / g.spacing / 2 * g.spacing := by
  have h : 0 ≤ steps.eval g w := by omega
  have s := Int.natCast_nonneg g.spacing
  simp only [midpoint, Price.eval, Int.toNat_add (Int.natCast_nonneg _) (Int.mul_nonneg h s),
    Int.toNat_mul h s, step_count, Int.toNat_natCast]

theorem linked (read : Reader) (g : Grid) (w : Record) :
    run read g w = some (AuctionErrors.Projection.finish read g w) := by
  simp only [run, shape, Option.map, expected, fallback, Tree.eval, Qty.eval, Price.eval,
    AuctionErrors.Projection.finish]
  by_cases empty : w.matched = 0
  · simp only [empty,ite_true]
    rfl
  simp only [empty,ite_false,Int.toNat_natCast]
  have iffSteps : steps.eval g w > 0 ↔ (w.last - w.first) / g.spacing / 2 > 0 := by
    rw [← step_count]
    omega
  by_cases positive : steps.eval g w > 0
  · simp only [positive, iffSteps.mp positive, ite_true, recompute g w positive]
    cases read (w.first + (w.last - w.first) / g.spacing / 2 * g.spacing) with
    | error _ => rfl
    | ok v =>
      by_cases h : v.volume = w.matched <;> simp [Except.bind,h,imbalance]
  · simp only [positive, mt iffSteps.mpr positive, ite_false]

theorem interior (g : Grid) (w : Record) (spaced : 0 < g.spacing)
    (pos : steps.eval g w > 0) :
    w.first < (midpoint.eval g w).toNat ∧ (midpoint.eval g w).toNat < w.last ∧
      g.spacing ∣ (midpoint.eval g w).toNat - w.first := by
  rw [recompute g w pos]
  let k := (w.last - w.first) / g.spacing
  have mid : 0 < k / 2 := by
    have h := step_count g w
    unfold k
    omega
  have lower := Nat.mul_pos mid spaced
  have upper := Nat.mul_lt_mul_of_pos_right (show k/2 < k by omega) spaced
  have bound : k * g.spacing ≤ w.last - w.first := Nat.div_mul_le_self _ _
  change w.first < w.first + k/2 * g.spacing ∧ w.first + k/2 * g.spacing < w.last ∧ _
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_left _ _

-- A successful positive-price continuation suffices even though the
-- abstract reader is defined for all natural numbers.
theorem reader_eq (read other : Reader) (g : Grid) (w : Record) (spaced : 0 < g.spacing)
    (agree : ∀ tick, w.first < tick → tick < w.last → g.spacing ∣ tick - w.first →
      read tick = other tick) :
    run read g w = run other g w := by
  rw [linked,linked]
  unfold AuctionErrors.Projection.finish
  by_cases empty : w.matched = 0
  · simp [empty]
  simp only [empty,ite_false]
  by_cases mid : (w.last - w.first) / g.spacing / 2 > 0
  · have pos : steps.eval g w > 0 := by
      rw [← step_count] at mid
      omega
    obtain ⟨lo,hi,div⟩ := interior g w spaced pos
    have h := agree _ lo hi div
    rw [recompute g w pos] at h
    simp only [h]
  simp only [mid,ite_false]

end SoraSwap.AuctionFinish
