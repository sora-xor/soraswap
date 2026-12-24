/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochTotals
import SoraSwap.CodeEpochSweep

/-! The decoded price search evaluates the prices of
`AuctionResume.Projection.pass` and stores the place which it reaches. -/
namespace SoraSwap.CodeEpochSearch
open CodeEpochMachine CodeEpochExec CodeEpochHelpers CodeEpochTotals
open CodeEpochBlocks (known)
open CodeEpochNumeric (Value Scale digits)
open CodeEpochReplay (query)
open CodeEpochSweep
open AuctionScan (Table)
open AuctionSettlement.Projection (unit)
open AuctionClose.Projection (Grid blank)
open AuctionTotals.Projection (Totals Record imbalance update)
open AuctionErrors.Projection (Cause)
open AuctionResume.Projection (Progress pass totals)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {now d key stop : Nat} {m : Memory} {t : Table} {codes : Nat → Nat} {g : Grid}

/-- A quantity counted in quanta of the base asset. -/
def base (g : Grid) (n : Nat) : Value := .qty (n * unit g.baseScale)

/-- The stored grid and the place of the search in it. -/
structure Placed (m : Memory) (g : Grid) (p : Progress) : Prop where
  upper : m.read (.scalar 44) = some (.integer g.upper)
  spacing : m.read (.scalar 54) = some (.integer g.spacing)
  tick : m.read (.scalar 43) = some (.integer p.tick)
  first : m.read (.scalar 48) = some (.integer p.best.first)
  last : m.read (.scalar 49) = some (.integer p.best.last)
  matched : m.read (.scalar 50) = some (base g p.best.matched)
  gap : m.read (.scalar 51) = some (base g p.best.gap)
  bids : m.read (.scalar 52) = some (base g p.best.bids)
  asks : m.read (.scalar 53) = some (base g p.best.asks)

/-- The writes of one searching call. -/
def save (m : Memory) (g : Grid) (p : Progress) : Memory :=
  ((((((m.write (.scalar 43) (.integer p.tick)).write (.scalar 48) (.integer p.best.first)).write
    (.scalar 49) (.integer p.best.last)).write (.scalar 50) (base g p.best.matched)).write
    (.scalar 51) (base g p.best.gap)).write (.scalar 52) (base g p.best.bids)).write
    (.scalar 53) (base g p.best.asks)

/-- The live words of the search. -/
def words (now : Nat) (g : Grid) (size step : Nat) (p : Progress) : List Value :=
  [.integer now,.integer (digits g.baseScale),.integer (digits g.quoteScale),.integer size,
    base g p.best.asks,base g p.best.matched,base g p.best.bids,base g p.best.gap,
    .integer p.best.first,.integer p.best.last,.integer step,.integer p.tick]

theorem range12 : List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] := rfl

/-- Evaluate one pass of the search on its live words. -/
macro "price" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| evaluate [guard,loaded,words,fresh,range12,priceLog,priceHost,priceStop,Price.stops,progress,
    volume,gap,budget,above,second,crowded,higher,equal,closer,CodeEpochSweep.again,level,
    CodeEpochLoops.scalar,base,save,CodeEpochNumeric.compare,CodeEpochNumeric.binary,literal2,literal6,
    literal21,literal55,$xs,*])

/-- The distance of two scaled sums is the scaled imbalance. -/
theorem scaled (v : Totals) (b : Nat) :
    (if v.bid * b ≥ v.ask * b then v.bid * b - v.ask * b else v.ask * b - v.bid * b) =
      imbalance v * b := by
  by_cases z : b = 0
  · simp [z]
  have pos := Nat.pos_of_ne_zero z
  have same : (v.bid * b ≥ v.ask * b) = (v.bid ≥ v.ask) :=
    propext ⟨fun h => Nat.le_of_mul_le_mul_right h pos,fun h => Nat.mul_le_mul_right b h⟩
  simp only [same,imbalance]
  split <;> rw [Nat.sub_mul]

/-- One evaluated price replaces, extends or keeps the best one. -/
theorem compared (place : m.read (.scalar 44) = some (.integer g.upper))
    (spaced : m.read (.scalar 54) = some (.integer g.spacing)) {n size step : Nat} {p : Progress}
    (small : step < 2) (inside : p.tick ≤ g.upper) (room : step > 0 → (step + 1) * size ≤ 64)
    {v : Totals} (read : exec known now (d+3) .totals [.integer p.tick,.integer (digits g.baseScale),
      .integer (digits g.quoteScale)] m = some (.ok ([base g v.bid,base g v.ask,base g v.volume],m))) :
    passes known now (exec known now (d+3)) .closing (n+1) (priceLoop.state 1090)
        (loaded (words now g size step p)) m =
      passes known now (exec known now (d+3)) .closing n (priceLoop.state 1090)
        (loaded (words now g size (step+1) ⟨p.tick + g.spacing,update p.best p.tick v⟩)) m := by
  have b := CodeEpochNumeric.positive g.baseScale
  have nz := Nat.ne_of_gt b
  have apart : exec known now (d+3) .distance [base g v.bid,base g v.ask] m =
      some (.ok ([base g (imbalance v)],m)) := by
    have := distance (now := now) (d := d+2) (m := m) (v.bid * unit g.baseScale)
      (v.ask * unit g.baseScale)
    rw [scaled] at this
    exact this
  simp only [base] at read apart
  have within : ¬g.upper < p.tick := by omega
  have lt (x y : Nat) : (x * unit g.baseScale < y * unit g.baseScale) = (x < y) :=
    propext (Nat.mul_lt_mul_right b)
  have eq (x y : Nat) : (x * unit g.baseScale = y * unit g.baseScale) = (x = y) :=
    propext (Nat.mul_right_cancel_iff b)
  have one : step = 0 ∨ step = 1 := by omega
  have flag : decide (step > 0) = true → ¬(step + 1) * size > 64 := by
    intro h; have := room (of_decide_eq_true h); omega
  -- The five ways in which the volume and the imbalance can compare.
  by_cases more : v.volume > p.best.matched
  · refine CodeEpochExec.again (priceTrace .better (decide (step > 0))) rfl rfl ?_
    rcases one with rfl | rfl <;> price [lt,eq,update]
  by_cases tied : v.volume = p.best.matched
  · by_cases nearer : imbalance v < p.best.gap
    · refine CodeEpochExec.again (priceTrace .nearer (decide (step > 0))) rfl rfl ?_
      rcases one with rfl | rfl <;> price [lt,eq,update]
    by_cases level_ : imbalance v = p.best.gap
    · refine CodeEpochExec.again (priceTrace .tie (decide (step > 0))) rfl rfl ?_
      rcases one with rfl | rfl <;> price [lt,eq,update]
    · have apart_ : (Price.wider == Price.tie) = false := rfl
      refine CodeEpochExec.again (priceTrace .wider (decide (step > 0))) rfl rfl ?_
      rcases one with rfl | rfl <;> price [lt,eq,update]
  · have near : (Price.worse == Price.nearer) = false := rfl
    have tie_ : (Price.worse == Price.tie) = false := rfl
    have wide_ : (Price.worse == Price.wider) = false := rfl
    refine CodeEpochExec.again (priceTrace .worse (decide (step > 0))) rfl rfl ?_
    rcases one with rfl | rfl <;> price [lt,eq,update]

/-- The writes at the end of the search. -/
theorem stopped (place : m.read (.scalar 44) = some (.integer g.upper)) {n size step : Nat}
    {p : Progress} (small : step ≤ 2)
    (done : step = 2 ∨ p.tick > g.upper ∨ (step > 0 ∧ (step + 1) * size > 64)) :
    passes known now (exec known now (d+3)) .closing (n+1) (priceLoop.state 1090)
        (loaded (words now g size step p)) m = some (.ok ([.raw 0],save m g p)) := by
  by_cases full : step = 2
  · subst step
    refine CodeEpochExec.last (priceTrace .full true) rfl ?_
    price []
  by_cases past : p.tick > g.upper
  · have : step < 2 := by omega
    refine CodeEpochExec.last (priceTrace .past true) rfl ?_
    price []
  · obtain ⟨started,rows⟩ := (done.resolve_left full).resolve_left past
    have : step < 2 := by omega
    have : ¬g.upper < p.tick := past
    refine CodeEpochExec.last (priceTrace .large true) rfl ?_
    price []

/-- The search of one call from any step, with fuel to spare. -/
theorem searched (book : Rows m t codes key stop g.baseScale g.quoteScale)
    (place : m.read (.scalar 44) = some (.integer g.upper))
    (spaced : m.read (.scalar 54) = some (.integer g.spacing)) (extra size : Nat) :
    ∀ (n step : Nat) (p : Progress), step + n = 2 → 0 < p.tick →
    passes known now (exec known now (d+3)) .closing (n+extra+1) (priceLoop.state 1090)
        (loaded (words now g size step p)) m =
      some (match pass (fun tick => totals t (sides codes) key stop (blank g tick)) g size n step p with
        | .error c => .error (code c)
        | .ok q => .ok ([.raw 0],save m g q))
  | 0,step,p,count,pos => stopped place (by omega) (.inl (by omega))
  | n+1,step,p,count,pos => by
    rw [pass]
    by_cases done : p.tick > g.upper ∨ (step > 0 ∧ (step + 1) * size > 64)
    · rw [ite_eq_left done]
      exact stopped (n := n + 1 + extra) place (by omega) (.inr done)
    rw [ite_eq_right done]
    have inside : p.tick ≤ g.upper := by omega
    have room : step > 0 → (step + 1) * size ≤ 64 := fun h => by
      by_cases big : (step + 1) * size > 64
      · exact absurd (.inr ⟨h,big⟩) done
      · omega
    have read := totals_eq (now := now) (d := d) (e := blank g p.tick) book pos
    cases known_ : totals t (sides codes) key stop (blank g p.tick) with
    | error c =>
      rw [known_] at read
      have read : exec known now (d+3) .totals [.integer p.tick,.integer (digits g.baseScale),
        .integer (digits g.quoteScale)] m = some (.error (code c)) := read
      have within : ¬g.upper < p.tick := by omega
      have one : step = 0 ∨ step = 1 := by omega
      refine CodeEpochExec.last (priceTrace .better (decide (step > 0))) rfl ?_
      rcases one with rfl | rfl
      · price [Except.bind]
      · have := room (by decide)
        have : ¬64 < (1 + 1) * size := by omega
        price [Except.bind]
    | ok v =>
      rw [known_] at read
      rw [show n + 1 + extra + 1 = (n + extra + 1) + 1 by omega,
        compared place spaced (by omega) inside room read,
        searched book place spaced extra size n (step+1) _ (by omega) (by simp only; omega)]
      rfl

end SoraSwap.CodeEpochSearch
