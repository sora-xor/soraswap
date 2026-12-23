/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochNumeric

/-!
Apply the numeric semantics to decoded auction helper return expressions.
The slot identifies an existing order with its amount stored in quote
units on bids and base units on asks. Scales are stable and missing scales
use 28. Every nested result is computed from the recorded call arguments.
Comparisons use evaluated operands and the host model in CodeEpochNumeric.
-/
namespace SoraSwap.CodeEpochNumeric
open CodeEpochMachine (invoke)
open CodeEpochBlocks (load)
open CodeEpochOrder (actual Agrees doneWith)
open CodeEpochImage (Checked)
open CodeC10Policy (Loaded)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (unit numerator denominator)
open CodeEpochReplay (query)

variable {x : Loaded}

attribute [local irreducible] invoke

def quantum (x : Loaded) (scale : Value) :=
  returned {scale} leaf (invoke (load x.file) .unit (fun _ => none))

def tickPrice (x : Loaded) (tick : Value) :=
  returned {tick} leaf (invoke (load x.file) .tickPrice (fun _ => none))

def whole (x : Loaded) (qty lot : Value) :=
  let a : Inputs := {qty,lot}
  returned a leaf (invoke (load x.file) .whole (test a empty))

def filled (x : Loaded) (e : Epoch) (total cap : Nat) :=
  let b := unit e.baseScale
  let a : Inputs := {
    qty := .qty (cap*b), matched := .qty (e.matched*b)
    total := .qty (total*b), scale := .integer (digits e.baseScale)}
  returned a leaf (invoke (load x.file) .filled (fun _ => none))

theorem quantum_eq (ok : Checked x) (s : Scale) :
    quantum x (.integer (digits s)) = .qty (unit s) := by
  rw [quantum,ok.code,CodeEpochSizing.unit]
  exact oneQuantum s

theorem tickPrice_eq (ok : Checked x) (tick : Nat) :
    tickPrice x (.integer tick) = .decimal tick 1000000 := by
  rw [tickPrice,ok.code,CodeEpochSizing.tickPrice]
  rfl

theorem filled_eq (ok : Checked x) (e : Epoch) (total : Nat) (pos : 0 < total) (cap : Nat) :
    filled x e total cap = .qty (cap * e.matched / total * unit e.baseScale) := by
  rw [filled,ok.code,CodeEpochSizing.filled]
  exact apportioned e total cap pos

theorem whole_eq (ok : Checked x) (s : Scale) (q lot : Nat) :
    whole x (.qty (q * unit s)) (.qty (lot * unit s)) =
      .qty (AuctionSettlement.Projection.whole q lot * unit s) := by
  let a : Inputs := {qty := .qty (q * unit s),lot := .qty (lot * unit s)}
  have branch : test a empty CodeEpochSizing.noLot = some (decide (lot = 0)) := by
    change some (lot * unit s == 0) = _
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [Nat.mul_eq_zero,Nat.ne_of_gt (positive s)]
  have trace := actual ok (h := test a empty) (CodeEpochSizing.whole (decide (lot = 0))) (by
    intro v mem _
    obtain rfl : v = CodeEpochSizing.noLot := by
      by_cases z : lot = 0 <;> simp [CodeEpochSizing.wholeLog,doneWith,z] at mem
      · exact mem
      · rcases mem with eq | rfl
        · exact eq
        · contradiction
    simp [branch,CodeEpochSizing.single])
  change returned a leaf (invoke _ .whole (test a empty)) = _
  rw [trace]
  by_cases z : lot = 0
  · rw [decide_eq_true z]
    simp only [AuctionSettlement.Projection.whole,z,ite_true]
    rfl
  · rw [decide_eq_false z]
    change multiplyDivide 0x10150
      (divide 0x10147 (.qty (q * unit s)) (.decimal (lot * unit s) precision)
        (.integer 0) (.raw 2)) (.decimal (lot * unit s) precision)
      (.decimal 1 1) (.integer 28) (.raw 2) = _
    rw [counted q lot s (Nat.pos_of_ne_zero z),multiplied,
      AuctionSettlement.Projection.whole,ite_eq_right z]

def sizing (x : Loaded) : Child
  | .unit,[scale] => quantum x scale
  | .tickPrice,[tick] => tickPrice x tick
  | _,_ => .invalid

def scales (e : Epoch) : Inputs :=
  {tick := .integer e.tick,baseScale := .integer (digits e.baseScale),
   quoteScale := .integer (digits e.quoteScale)}

/-- Both lot branches have the same call and comparison sequence.
    Use those calls to answer the final size comparison. -/
def sizes (x : Loaded) (e : Epoch) :=
  collect (scales e) (sizing x) empty (CodeEpochSizing.lotLog false).log

def lot (x : Loaded) (e : Epoch) :=
  returned (scales e) (sizing x) (invoke (load x.file) .lot (test (scales e) (sizes x e)))

def portion (x : Loaded) (e : Epoch) (total cap : Nat) :=
  whole x (filled x e total cap) (lot x e)

def priceArgs (e : Epoch) (base : Nat) : Inputs :=
  {qty := .qty (base * unit e.baseScale), tick := .integer e.tick,
   scale := .integer (digits e.quoteScale)}

def price (x : Loaded) (e : Epoch) (base : Nat) :=
  let a := priceArgs e base
  returned a (sizing x) (invoke (load x.file) .price (test a empty))

theorem sizes_eq (e : Epoch) (pos : 0 < e.tick) (call : Child)
    (asset : ∀ s, call .unit [.integer (digits s)] = .qty (unit s))
    (tick : call .tickPrice [.integer e.tick] = .decimal e.tick 1000000) :
    let out := collect (scales e) call empty (CodeEpochSizing.lotLog false).log
    eval (scales e) out CodeEpochSizing.size =
      .qty (Pricing.up (denominator e) (numerator e) * unit e.baseScale) ∧
    out 2800 = .qty (unit e.baseScale) := by
  change divide 0x10147 (call .unit [.integer (digits e.quoteScale)])
      (call .tickPrice [.integer e.tick]) (.integer (digits e.baseScale)) (.raw 3) = _ ∧
    call .unit [.integer (digits e.baseScale)] = _
  rw [asset,tick,size e pos,asset]
  exact ⟨rfl,rfl⟩

theorem lot_eq (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) :
    lot x e = .qty (AuctionSettlement.Projection.lot e * unit e.baseScale) := by
  let count := Pricing.up (denominator e) (numerator e)
  obtain ⟨sized,base⟩ := sizes_eq e pos (sizing x) (quantum_eq ok) (tickPrice_eq ok e.tick)
  change eval (scales e) (sizes x e) CodeEpochSizing.size = _ at sized
  change sizes x e 2800 = _ at base
  have branch : test (scales e) (sizes x e) CodeEpochSizing.small = some (decide (count ≤ 1)) := by
    change compare 0x1014d (eval (scales e) (sizes x e) CodeEpochSizing.size) (sizes x e 2800) = _
    rw [sized,base]
    change some (decide (count * unit e.baseScale ≤ unit e.baseScale)) = _
    have same : count * unit e.baseScale ≤ unit e.baseScale ↔ count ≤ 1 := by
      constructor
      · intro h
        apply Nat.le_of_mul_le_mul_right _ (positive e.baseScale)
        simpa using h
      · intro h
        simpa using Nat.mul_le_mul_right (unit e.baseScale) h
    simp only [same]
  have trace := actual ok (h := test (scales e) (sizes x e))
    (CodeEpochSizing.lot (decide (count ≤ 1))) (by
      intro v mem q
      simp [CodeEpochSizing.lotLog,doneWith] at mem
      rcases mem with rfl | rfl | rfl | rfl
      all_goals first | contradiction | exact branch.symm)
  rw [lot,trace]
  change _ = Value.qty ((if count ≤ 1 then 0 else count) * unit e.baseScale)
  split
  · rename_i h
    rw [decide_eq_true h,Nat.zero_mul]
    rfl
  · rename_i h
    rw [decide_eq_false h]
    exact sized

theorem portion_eq (ok : Checked x) (e : Epoch) (tickPos : 0 < e.tick)
    (total : Nat) (totalPos : 0 < total) (cap : Nat) :
    portion x e total cap =
      .qty (AuctionSettlement.Projection.portion e total cap * unit e.baseScale) := by
  rw [portion,filled_eq ok e total totalPos,lot_eq ok e tickPos,whole_eq ok]
  rfl

theorem valueAtPrice (call : Child) (e : Epoch) (pos : 0 < e.tick) (base : Nat)
    (tick : call .tickPrice [.integer e.tick] = .decimal e.tick 1000000) :
    returned (priceArgs e base) call (some (CodeEpochSizing.priceLog (decide (base = 0)) false)) =
      .qty (AuctionSettlement.Projection.cost e base * unit e.quoteScale) := by
  by_cases z : base = 0
  · rw [decide_eq_true z,z]
    simp only [AuctionSettlement.Projection.cost,Nat.zero_mul,Nat.zero_div]
    rfl
  · rw [decide_eq_false z]
    change multiplyDivide 0x10150 (.qty (base * unit e.baseScale))
      (call .tickPrice [.integer e.tick]) (.decimal 1 1) (.integer (digits e.quoteScale))
        (.raw 2) = _
    rw [tick,quoted]
    simp [AuctionSettlement.Projection.cost,numerator,Nat.max_eq_right pos]

theorem price_eq (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) (base : Nat) :
    price x e base = .qty (AuctionSettlement.Projection.cost e base * unit e.quoteScale) := by
  let a := priceArgs e base
  have zero : test a empty CodeEpochSizing.emptyBase = some (decide (base = 0)) := by
    change some (base * unit e.baseScale == 0) = _
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [Nat.mul_eq_zero,Nat.ne_of_gt (positive e.baseScale)]
  have positiveTick : test a empty CodeEpochSizing.nonpositive = some false := by
    change some (decide (e.tick ≤ 0)) = _
    simp [Nat.not_le.mpr pos]
  have trace := actual ok (h := test a empty) (CodeEpochSizing.price (decide (base = 0)) false) (by
    intro v mem q
    by_cases z : base = 0 <;> simp [CodeEpochSizing.priceLog,doneWith,z] at mem
    · subst v
      exact zero.symm
    · rcases mem with rfl | rfl | rfl
      · exact zero.symm
      · exact positiveTick.symm
      · contradiction)
  change returned a (sizing x) (invoke _ .price (test a empty)) = _
  rw [trace]
  exact valueAtPrice (sizing x) e pos base (tickPrice_eq ok e.tick)

def deposit (e : Epoch) (o : Slot) :=
  o.amount * unit (if o.bid then e.quoteScale else e.baseScale)

/-- This storage interpretation is for a present amount field on the
    given order. It is independent of the order's computed capacity. -/
def amount (x : Loaded) (e : Epoch) (o : Slot) :=
  returned {principal := .qty (deposit e o)} leaf
    (invoke (load x.file) .amount CodeEpochOrder.present)

theorem amount_eq (ok : Checked x) (e : Epoch) (o : Slot) :
    amount x e o = .qty (deposit e o) := by
  rw [amount,ok.code,CodeEpochOrder.principal]
  rfl

def nested (x : Loaded) (e : Epoch) (o : Slot) : Child
  | .amount,[.order] => amount x e o
  | .tickPrice,[tick] => tickPrice x tick
  | .whole,[qty,size] => whole x qty size
  | _,_ => .invalid

def capacityArgs (e : Epoch) (o : Slot) (lot : Value) : Inputs :=
  {side := .integer (if o.bid then 1 else 2),tick := .integer e.tick,
   scale := .integer (digits e.baseScale),lot}

def amountReply (a : Inputs) (call : Child) :=
  collect a call empty [.call 682 .amount [.id]]

/-- The checked capacity_for_order for an arbitrary lot size. -/
def capacityAt (x : Loaded) (e : Epoch) (o : Slot) (size : Value) :=
  let a := capacityArgs e o size
  let call := nested x e o
  returned a call (invoke (load x.file) .capacity (test a (amountReply a call)))

def capacity (x : Loaded) (e : Epoch) (o : Slot) := capacityAt x e o (lot x e)

/-- The base ticks behind an order before the division into lots. The
quote deposit of a bid is converted at the price and rounded down. -/
def backing (e : Epoch) (o : Slot) :=
  if o.bid then o.amount * denominator e / numerator e else o.amount

theorem capacityTests (e : Epoch) (pos : 0 < e.tick) (o : Slot) (lot : Value) (call : Child)
    (book : call .amount [.order] = .qty (deposit e o)) :
    let a := capacityArgs e o lot
    Agrees (test a (amountReply a call))
      (CodeEpochCapacity.capacityHost o.bid (decide (o.amount = 0)) false)
      (CodeEpochCapacity.capacityLog o.bid (decide (o.amount = 0)) false) := by
  intro a
  let host := test a (amountReply a call)
  have side : host CodeEpochCapacity.quote = some o.bid := by
    change some ((if o.bid then 1 else 2 : Nat) == 1) = _
    cases o.bid <;> rfl
  have zero : host CodeEpochCapacity.empty = some (decide (o.amount = 0)) := by
    change compare 0x1014a (call .amount [.order]) (.qty 0) = _
    rw [book]
    change some (deposit e o == 0) = _
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [deposit,Nat.mul_eq_zero,Nat.ne_of_gt (positive _)]
  have tick : host CodeEpochCapacity.invalid = some false := by
    change some (decide (e.tick ≤ 0)) = _
    simp [Nat.not_le.mpr pos]
  intro v mem q
  have tests : v = CodeEpochCapacity.quote ∨ v = CodeEpochCapacity.empty ∨
      v = CodeEpochCapacity.invalid := by
    cases b : o.bid <;> by_cases z : o.amount = 0 <;>
      simp [CodeEpochCapacity.capacityLog,b,z,doneWith] at mem
    all_goals grind [query]
  rcases tests with rfl | rfl | rfl
  · exact side.symm
  · exact zero.symm
  · exact tick.symm

theorem capacityValue (e : Epoch) (pos : 0 < e.tick) (o : Slot) (call : Child)
    (book : call .amount [.order] = .qty (deposit e o))
    (tick : call .tickPrice [.integer e.tick] = .decimal e.tick 1000000)
    (lots : ∀ q lot, call .whole [.qty (q * unit e.baseScale),.qty (lot * unit e.baseScale)] =
      .qty (AuctionSettlement.Projection.whole q lot * unit e.baseScale)) (width : Nat) :
    returned (capacityArgs e o (.qty (width * unit e.baseScale))) call
        (some (CodeEpochCapacity.capacityLog o.bid (decide (o.amount = 0)) false)) =
      .qty (AuctionSettlement.Projection.whole (backing e o) width * unit e.baseScale) := by
  let b := unit e.baseScale
  cases bid : o.bid with
  | false =>
    change call .whole [call .amount [.order],.qty (width*b)] = _
    rw [book,deposit,ite_eq_right (by simp [bid]),lots]
    simp [backing,bid]
  | true =>
    by_cases z : o.amount = 0
    · rw [decide_eq_true z]
      change call .whole [.qty 0,.qty (width*b)] = _
      have value := lots 0 width
      rw [Nat.zero_mul] at value
      simpa [backing,bid,z] using value
    · rw [decide_eq_false z]
      change call .whole [divide 0x10147 (call .amount [.order]) (call .tickPrice [.integer e.tick])
        (.integer (digits e.baseScale)) (.raw 2),.qty (width*b)] = _
      rw [book,deposit,ite_eq_left bid,tick,converted e _ pos,lots]
      simp [backing,bid]

theorem capacityAt_eq (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) (o : Slot) (width : Nat) :
    capacityAt x e o (.qty (width * unit e.baseScale)) =
      .qty (AuctionSettlement.Projection.whole (backing e o) width * unit e.baseScale) := by
  let call := nested x e o
  have trace := actual ok (CodeEpochCapacity.capacity o.bid (decide (o.amount = 0)) false)
    (capacityTests e pos o (.qty (width * unit e.baseScale)) call (amount_eq ok e o))
  unfold capacityAt
  dsimp only
  rw [trace]
  exact capacityValue e pos o call (amount_eq ok e o) (tickPrice_eq ok e.tick)
    (whole_eq ok e.baseScale) width

theorem capacity_eq (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) (o : Slot) :
    capacity x e o = .qty (AuctionSettlement.Projection.capacity e o * unit e.baseScale) := by
  rw [capacity,lot_eq ok e pos,capacityAt_eq ok e pos o]
  rfl

/-- The word returned by crossing_side, evaluated on its literals. -/
def accepted (x : Loaded) (h : CodeEpochMachine.Host) :=
  returned {} leaf (invoke (load x.file) .crosses h)

/-- The scan and settlement compare the returned word with the side of the
settled order and with zero. Given faithful answers inside the helper, the
first comparison holds exactly for an order on that side that accepts the
price, and the second exactly for an order that does not accept it. -/
theorem accepted_eq (ok : Checked x) (e : Epoch) (o : Slot) (bid : Bool)
    {h : CodeEpochMachine.Host}
    (facts : Agrees h
      (CodeEpochCapacity.book (CodeEpochCapacity.sideCode o) (some o.limit) e.tick)
      (CodeEpochCapacity.comparison (CodeEpochCapacity.sideCode o) (some o.limit) e.tick)) :
    compare 0x1010a (accepted x h) (.integer (if bid then 1 else 2)) =
        some (o.bid == bid && AuctionSettlement.Projection.crosses e o) ∧
      compare 0x1010a (accepted x h) (literal 6) =
        some (!AuctionSettlement.Projection.crosses e o) := by
  obtain ⟨log,ran,_⟩ := CodeEpochCapacity.crossing ok e o facts
  have word : accepted x h =
      literal (if AuctionSettlement.Projection.crosses e o then if o.bid then 2 else 21 else 6) := by
    rw [accepted,ran]
    cases o.bid <;> cases AuctionSettlement.Projection.crosses e o <;> rfl
  rw [word]
  cases o.bid <;> cases AuctionSettlement.Projection.crosses e o <;> cases bid <;> decide +kernel

/-- Recover asset ticks only when the returned ledger word is aligned.
    In particular an invalid result cannot be mistaken for zero. -/
def ticks (scale : Scale) : Value → Option Nat
  | .qty n => if unit scale ∣ n then some (n / unit scale) else none
  | _ => none

theorem ticks_exact (scale : Scale) (n : Nat) :
    ticks scale (.qty (n * unit scale)) = some n := by
  rw [ticks,ite_eq_left (Nat.dvd_mul_left _ _),Nat.mul_div_cancel _ (positive scale)]

theorem ticks_iff (scale : Scale) (v : Value) (n : Nat) :
    ticks scale v = some n ↔ v = .qty (n * unit scale) := by
  refine ⟨?_,fun eq => eq.symm ▸ ticks_exact scale n⟩
  intro eq
  cases v <;> simp only [ticks] at eq <;> try contradiction
  split at eq
  · rename_i aligned
    rw [← Option.some.inj eq,Nat.div_mul_cancel aligned]
  · contradiction

theorem lot_ticks (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) :
    ticks e.baseScale (lot x e) = some (AuctionSettlement.Projection.lot e) := by
  rw [lot_eq ok e pos,ticks_exact]

theorem capacity_ticks (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) (o : Slot) :
    ticks e.baseScale (capacity x e o) = some (AuctionSettlement.Projection.capacity e o) := by
  rw [capacity_eq ok e pos,ticks_exact]

theorem portion_ticks (ok : Checked x) (e : Epoch) (pos : 0 < e.tick)
    (total : Nat) (totalPos : 0 < total) (cap : Nat) :
    ticks e.baseScale (portion x e total cap) =
      some (AuctionSettlement.Projection.portion e total cap) := by
  rw [portion_eq ok e pos total totalPos,ticks_exact]

theorem price_ticks (ok : Checked x) (e : Epoch) (pos : 0 < e.tick) (base : Nat) :
    ticks e.quoteScale (price x e base) = some (AuctionSettlement.Projection.cost e base) := by
  rw [price_eq ok e pos,ticks_exact]

end SoraSwap.CodeEpochNumeric
