/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochTraces
import SoraSwap.CodeEpochNumericBridge

/-! The private helpers of the close, executed on storage. -/
namespace SoraSwap.CodeEpochHelpers
open CodeEpochMachine CodeEpochExec CodeEpochTraces
open CodeEpochBlocks (known)
open CodeEpochNumeric (Value Scale digits)
open CodeEpochReplay (query)
open CodeEpochSizing (one floorMode ceilMode decimalOfQuantity zero)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (unit numerator denominator)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem range2 : List.range 2 = [0,1] := rfl
theorem range3 : List.range 3 = [0,1,2] := rfl
theorem range5 : List.range 5 = [0,1,2,3,4] := rfl

/-- Evaluate a recorded log on storage. -/
macro "evaluate" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [*,check,absorb,host,CodeEpochExec.coin,place,value,assign,Env.set,query,settle,carry,
    nothing,inputs,results,range2,range3,range5,Frame.width,$xs,*])

variable {now d : Nat} {m : Memory}

theorem literal2 : CodeEpochNumeric.literal 2 = .integer 1 := by decide +kernel
theorem literal6 : CodeEpochNumeric.literal 6 = .integer 0 := by decide +kernel
theorem literal12 : CodeEpochNumeric.literal 12 = .integer 28 := by decide +kernel
theorem literal13 : CodeEpochNumeric.literal 13 = .qty 1 := by decide +kernel
theorem literal14 : CodeEpochNumeric.literal 14 = .decimal 1 1 := by decide +kernel
theorem literal21 : CodeEpochNumeric.literal 21 = .integer 2 := by decide +kernel
theorem literal34 : CodeEpochNumeric.literal 34 = .qty 0 := by decide +kernel
theorem literal55 : CodeEpochNumeric.literal 55 = .integer 64 := by decide +kernel
theorem literal56 : CodeEpochNumeric.literal 56 = .invalid := by decide +kernel
theorem literal74 : CodeEpochNumeric.literal 74 = .decimal 1000000 1 := by decide +kernel

theorem scale {i : Nat} {s : Scale} (defined : m.coin i = some s) :
    exec known now (d+1) .assetScale [.asset i] m = some (.ok ([.integer (digits s)],m)) := by
  cases s with
  | none =>
    refine complete (scaleTrace true false) rfl ?_
    evaluate [CodeEpochSizing.scales,defined,literal12,show digits none = 28 from rfl]
  | some s =>
    refine complete (scaleTrace true true) rfl ?_
    evaluate [CodeEpochSizing.scales,defined,digits]

theorem noScale {i : Nat} (absent : m.coin i = none) :
    exec known now (d+1) .assetScale [.asset i] m = some (.error 35) := by
  refine complete (scaleTrace false false) rfl ?_
  evaluate [CodeEpochSizing.scales,absent]

theorem quantum (s : Scale) :
    exec known now (d+1) .unit [.integer (digits s)] m = some (.ok ([.qty (unit s)],m)) := by
  refine complete unitTrace rfl ?_
  evaluate [one,ceilMode,literal13,literal14,CodeEpochNumeric.oneQuantum]

theorem price (tick : Nat) :
    exec known now (d+1) .tickPrice [.integer tick] m = some (.ok ([.decimal tick 1000000],m)) := by
  refine complete priceTrace rfl ?_
  evaluate [literal74,CodeEpochNumeric.unary,CodeEpochNumeric.binary]

/-- Round a price step up to base quanta. One quantum needs no rounding. -/
theorem lot (e : Epoch) (pos : 0 < e.tick) :
    exec known now (d+2) .lot
        [.integer e.tick,.integer (digits e.baseScale),.integer (digits e.quoteScale)] m =
      some (.ok ([.qty (AuctionSettlement.Projection.lot e * unit e.baseScale)],m)) := by
  let count := Pricing.up (denominator e) (numerator e)
  have small : (count * unit e.baseScale ≤ unit e.baseScale) = (count ≤ 1) := by
    have := CodeEpochNumeric.positive e.baseScale
    exact propext ⟨fun h => Nat.le_of_mul_le_mul_right (by simpa using h) this,
      fun h => by simpa using Nat.mul_le_mul_right (unit e.baseScale) h⟩
  have size := CodeEpochNumeric.size e pos
  refine complete (lotTrace (decide (count ≤ 1))) rfl ?_
  by_cases one : count ≤ 1
  all_goals
    evaluate [CodeEpochSizing.lotLog,CodeEpochSizing.small,CodeEpochSizing.size,
      CodeEpochSizing.single,CodeEpochOrder.doneWith,ceilMode,quantum,price,size,
      CodeEpochNumeric.compare,small,count,zero,literal34,AuctionSettlement.Projection.lot]

theorem whole (s : Scale) (q size : Nat) :
    exec known now (d+1) .whole [.qty (q * unit s),.qty (size * unit s)] m =
      some (.ok ([.qty (AuctionSettlement.Projection.whole q size * unit s)],m)) := by
  have width := Nat.ne_of_gt (CodeEpochNumeric.positive s)
  refine complete (wholeTrace (decide (size = 0))) rfl ?_
  by_cases z : size = 0
  · evaluate [CodeEpochSizing.wholeLog,CodeEpochSizing.noLot,CodeEpochSizing.single,
      CodeEpochOrder.doneWith,CodeEpochNumeric.compare,zero,literal34,
      AuctionSettlement.Projection.whole]
  · have wide := Nat.mul_ne_zero z width
    have counted := CodeEpochNumeric.counted q size s (Nat.pos_of_ne_zero z)
    have multiplied := CodeEpochNumeric.multiplied (q / size) size s
    evaluate [CodeEpochSizing.wholeLog,CodeEpochSizing.noLot,CodeEpochSizing.single,
      CodeEpochOrder.doneWith,CodeEpochNumeric.compare,zero,literal34,
      AuctionSettlement.Projection.whole,one,floorMode,literal14,literal12,literal6,
      CodeEpochSizing.count,decimalOfQuantity,CodeEpochNumeric.unary]

theorem amount {id q : Nat} (stored : (m.read (.order 64 id)).getD (.qty 0) = .qty q) :
    exec known now (d+1) .amount [.name id] m = some (.ok ([.qty q],m)) := by
  cases h : m.read (.order 64 id) with
  | none =>
    simp only [h,Option.getD_none,Value.qty.injEq] at stored
    refine complete (amountTrace false) rfl ?_
    evaluate [CodeEpochOrder.key,literal34]
  | some v =>
    simp only [h,Option.getD_some] at stored
    refine complete (amountTrace true) rfl ?_
    evaluate [CodeEpochOrder.key,CodeEpochOrder.stored]

/-- The code of the side on which an order accepts a price, or zero. -/
def side (code limit tick : Nat) : Nat :=
  if code = 1 ∧ limit ≥ tick then 1 else if code = 2 ∧ limit ≤ tick then 2 else 0

theorem crosses {id code limit : Nat} (tick : Nat)
    (sided : (m.read (.order 20 id)).getD (.integer 0) = .integer code)
    (limited : (m.read (.order 60 id)).getD (.integer 0) = .integer limit) :
    exec known now (d+1) .crosses [.name id,.integer tick] m =
      some (.ok ([.integer (side code limit tick)],m)) := by
  refine complete (crossTrace (m.read (.order 20 id)).isSome (m.read (.order 60 id)).isSome
    (code == 1) (decide (limit ≥ tick)) (code == 2) (decide (limit ≤ tick))) rfl ?_
  have two : code = 1 → code ≠ 2 := by omega
  cases s : m.read (.order 20 id) <;> cases l : m.read (.order 60 id) <;>
    simp only [s,l,Option.getD_none,Option.getD_some,Value.integer.injEq] at sided limited <;>
    by_cases bid : code = 1 <;> by_cases ask : code = 2 <;>
    by_cases ge : limit ≥ tick <;> by_cases le : limit ≤ tick <;>
    first
    | omega
    | evaluate [CodeEpochCapacity.crossLog,CodeEpochCapacity.crossHost,CodeEpochCapacity.flag,
        CodeEpochCapacity.readSide,CodeEpochCapacity.readLimit,CodeEpochCapacity.isBid,
        CodeEpochCapacity.isAsk,CodeEpochCapacity.atLeast,CodeEpochCapacity.atMost,
        CodeEpochCapacity.fieldOrZero,CodeEpochOrder.key,CodeEpochOrder.stored,
        CodeEpochOrder.doneWith,CodeEpochNumeric.compare,literal2,literal6,literal21,side]

open CodeEpochNumeric (deposit backing) in
theorem capacity (e : Epoch) (x : Slot) (pos : 0 < e.tick) {id : Nat}
    (stored : (m.read (.order 64 id)).getD (.qty 0) = .qty (deposit e x)) (width : Nat) :
    exec known now (d+2) .capacity [.name id,.integer (if x.bid then 1 else 2),.integer e.tick,
        .integer (digits e.baseScale),.qty (width * unit e.baseScale)] m =
      some (.ok ([.qty (AuctionSettlement.Projection.whole (backing e x) width *
        unit e.baseScale)],m)) := by
  refine complete (capacityTrace x.bid (decide (x.amount = 0)) false) rfl ?_
  have own : exec known now (d+1) .amount [.name id] m = _ := amount stored
  have lots (q : Nat) : exec known now (d+1) .whole [.qty (q * unit e.baseScale),
      .qty (width * unit e.baseScale)] m = _ := whole e.baseScale q width
  have none_ := lots 0
  rw [Nat.zero_mul] at none_
  have quote := CodeEpochNumeric.converted e x.amount pos
  have priced := price (now := now) (d := d) (m := m) e.tick
  have b := Nat.ne_of_gt (CodeEpochNumeric.positive e.baseScale)
  have q := Nat.ne_of_gt (CodeEpochNumeric.positive e.quoteScale)
  have wide := Nat.ne_of_gt pos
  cases bid : x.bid <;> by_cases z : x.amount = 0 <;>
    simp only [bid,z,deposit,Bool.false_eq_true,ite_true,ite_false,Nat.zero_mul] at own <;>
    (try have full := Nat.mul_ne_zero z q) <;>
    evaluate [CodeEpochCapacity.capacityLog,CodeEpochCapacity.capacityHost,
      CodeEpochCapacity.quote,CodeEpochCapacity.empty,CodeEpochCapacity.invalid,
      CodeEpochCapacity.converted,CodeEpochOrder.doneWith,CodeEpochNumeric.compare,zero,
      floorMode,literal2,literal6,literal34,backing]

theorem active {status : Nat} (stored : m.read (.scalar 0) = some (.integer status)) :
    exec known now (d+1) .active [] m =
      some (if status = 1 then .ok ([.raw 0],m) else .error 7) := by
  refine complete (activeTrace (decide (status = 1))) rfl ?_
  by_cases on : status = 1 <;> evaluate [stored,literal2,CodeEpochNumeric.compare]

theorem distance (x y : Nat) :
    exec known now (d+1) .distance [.qty x,.qty y] m =
      some (.ok ([.qty (if x ≥ y then x - y else y - x)],m)) := by
  refine complete (distanceTrace (decide (x ≥ y))) rfl ?_
  by_cases above : y ≤ x
  · evaluate [CodeEpochNumeric.compare,CodeEpochNumeric.binary]
  · have := Nat.le_of_not_le above
    evaluate [CodeEpochNumeric.compare,CodeEpochNumeric.binary]

theorem triggerName : exec known now (d+1) .triggerName [] m = some (.ok ([.label 56],m)) := by
  refine complete nameTrace rfl ?_
  evaluate [literal56]

end SoraSwap.CodeEpochHelpers
