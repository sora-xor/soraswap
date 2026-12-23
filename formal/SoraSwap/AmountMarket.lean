/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountArithmetic

/-! Position, option and order calculations. Projections of record and
    tuple fields retain the original map key. Auction execution writes
    the four settlement fields before transferring either leg. -/
namespace SoraSwap.AmountMarket
open AmountFormula
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetValues (Value)

inductive Exercise where
  | early | shout | spread
  deriving DecidableEq

inductive Rule where
  | withdraw (base : Bool)
  | fees (base : Bool)
  | exercise (style : Exercise)
  | order (bid refund : Bool)
  deriving DecidableEq

def style (f : Frame) : Option Exercise := do
  if AssetOperands.trace f.before "position_id" ≠ some "position_id" then none
  else
    let call ← f.before.getLast?
    match ← call.args.lookup "desired_payout" with
    | "desired_payout" => some .early
    | "outperformance_payout(position_id:position_id)" => some .spread
    | "shout_payout(position_id:position_id,mark_price_bps:OptFactorySeriesFinalMarkBps.get(series_id).unwrap_or(0),)" =>
      some .shout
    | _ => none

def classify (f : Frame) : Option Rule :=
  match f.name,f.expr with
  | "dlmm.dlmm_pool.remove_position_liquidity","base_out" => some (.withdraw true)
  | "dlmm.dlmm_pool.remove_position_liquidity","quote_out" => some (.withdraw false)
  | "dlmm.dlmm_pool.collect_position_fees","payout_base" => some (.fees true)
  | "dlmm.dlmm_pool.collect_position_fees","payout_quote" => some (.fees false)
  | "options.factory.close_position","payout" => (style f).map .exercise
  | "batch_amm.epoch_auction.settle_order","base_out" => some (.order true false)
  | "batch_amm.epoch_auction.settle_order","quote_refund" => some (.order true true)
  | "batch_amm.epoch_auction.settle_order","quote_out" => some (.order false false)
  | "batch_amm.epoch_auction.settle_order","base_refund" => some (.order false true)
  | _,_ => none

def select (b : Binding) : Option (Frame × Rule) := do
  let f ← AssetFrame.locate b "amount"
  return (f,← classify f)

def signed : Option Value → Option Int
  | some (.integer x) => some x
  | _ => none

def intCell (s : Inputs) (k : Value) (label : String) : Option Int := do
  let v ← s.cell label k
  signed (some (v.getD (.integer 0)))

def decimal (v : Option Value) : Option Nat :=
  match v with
  | some (.decimal x) => if 0 ≤ x then some x.toNat else none
  | _ => none

def removal (shares owned supply reserve tick : Nat) : Option Nat :=
  if 0 < shares ∧ shares ≤ owned ∧ shares ≤ supply then
    some (Pricing.down (reserve * shares) supply tick)
  else none

def collect (shares credit debt growth pot tick : Nat) : Option Nat := do
  if debt ≤ growth then
    let accrued := credit + shares * (growth - debt) / 10^28
    let due := Pricing.down accrued 1 tick
    if due ≤ pot then some due else none
  else none

def liquidity (s : Inputs) (base fees : Bool) (tick : Nat) : Option Nat := do
  let some (.name id) := s.arg "position_id" | none
  let pos := fun label => (s.cell ("Positions." ++ label) (.name id)).join
  let key := Value.integer (← signed (pos "bin"))
  let owned ← qty (pos "shares")
  if fees then
    let credit ← qty (pos (if base then "credit_base" else "credit_quote"))
    let debt ← decimal (pos (if base then "debt_base" else "debt_quote"))
    let name := if base then "BinFeePotBase" else "BinFeePotQuote"
    let pot ← s.cell (name ++ ".0") key
    let growth ← s.cell (name ++ ".1") key
    match pot,growth with
    | none,none => collect owned credit debt 0 0 tick
    | some (.quantity amount),some (.decimal gb) =>
      if 0 ≤ gb then collect owned credit debt gb.toNat amount tick else none
    | _,_ => none
  else
    removal (← qty (s.arg "shares")) owned (← stock s key "BinShareSupply")
      (← stock s key (if base then "BinReserveBase" else "BinReserveQuote")) tick

def spread (notional multiplier tick lock : Nat) (base quote : Int) : Nat :=
  let delta := (base - quote).toNat
  if 10000 ≤ delta then lock
  else Pricing.down (notional * delta * multiplier) 100000000 tick

def desire (s : Inputs) (k : Value) (how : Exercise) (tick lock : Nat) : Option Nat := do
  let series := Value.integer (← intCell s k "OptFactoryPositionSeriesId")
  let kind ← number s k "OptFactoryPositionKind"
  if how = .spread then
    if kind ≠ 2 then none else
      let base ← intCell s series "OptFactorySeriesFinalBaseReturnBps"
      let quote ← intCell s series "OptFactorySeriesFinalQuoteReturnBps"
      if 10000 ≤ base - quote then return lock
      return spread (← stock s k "OptFactoryPositionNotional")
        (← number s series "OptFactorySeriesCollateralMultiplierBps") tick lock base quote
  else
    if kind ≠ 1 then none else
      let mark ← if how = .early then intCell s k "OptFactoryPositionLastOracleMarkBps"
        else intCell s series "OptFactorySeriesFinalMarkBps"
      let best := max mark (← intCell s k "OptFactoryPositionShoutFloorBps")
      let strike ← intCell s series "OptFactorySeriesStrikeBps"
      if best ≤ strike then return 0
      return charge (← stock s k "OptFactoryPositionNotional") (best - strike).toNat tick

def exercise (s : Inputs) (how : Exercise) (tick : Nat) : Option Nat := do
  let some (.integer id) := s.arg "position_id" | none
  let lock ← stock s (.integer id) "OptFactoryPositionCollateralLocked"
  return min (← desire s (.integer id) how tick lock) lock

/-- These reads are the records written by settle_order, not the prefix
    walk. The auction interval independently replays clearing and fills. -/
def order (s : Inputs) (bid refund : Bool) : Option Nat := do
  let some (.name id) := s.arg "order_id" | none
  let read := fun name => qty ((s.cell name (.name id)).join)
  let side ← number s (.name id) "OrderSide"
  let amount ← read "OrderAmount"
  let base ← read "OrderBaseOut"
  let quote ← read "OrderQuoteOut"
  let rb ← read "OrderBaseRefund"
  let rq ← read "OrderQuoteRefund"
  if bid then
    if side = 1 ∧ rb = 0 ∧ quote = 0 ∧ rq ≤ amount then
      some (if refund then rq else base) else none
  else
    if side = 2 ∧ rq = 0 ∧ base + rb = amount then
      some (if refund then rb else quote) else none

def compute (s : Inputs) (r : Rule) : Option Nat :=
  if s.scale ≤ 28 then
    let tick := 10 ^ (28 - s.scale)
    match r with
    | .withdraw base => liquidity s base false tick
    | .fees base => liquidity s base true tick
    | .exercise how => exercise s how tick
    | .order bid refund => order s bid refund
  else none

variable {s : Inputs} {b : Binding} {r : Rule} {f : Frame}
  {shares owned supply reserve credit debt growth pot tick q : Nat}

theorem selected (hit : select b = some (f,r)) :
    AssetFrame.locate b "amount" = some f ∧ classify f = some r := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,pos,_,choice,eq⟩ := hit
  cases eq
  exact ⟨pos,choice⟩

theorem removal_spec (ht : 0 < tick) (ok : removal shares owned supply reserve tick = some q) :
    0 < shares ∧ shares ≤ owned ∧ shares ≤ supply ∧ q ≤ reserve ∧ tick ∣ q ∧
    q * supply ≤ reserve * shares ∧ reserve * shares < (q + tick) * supply := by
  unfold removal at ok
  split at ok
  · rename_i valid
    cases ok
    have pos := Nat.lt_of_lt_of_le valid.1 valid.2.2
    obtain ⟨lo,hi,multiple⟩ := Pricing.floor_spec (reserve * shares) supply tick pos ht
    exact ⟨valid.1,valid.2.1,valid.2.2,Pricing.proportional_bound _ valid.2.2 pos ht,
      multiple,lo,hi⟩
  · contradiction

theorem collect_spec (ht : 0 < tick) (ok : collect shares credit debt growth pot tick = some q) :
    let earned := shares * (growth - debt) / 10^28
    debt ≤ growth ∧ q ≤ pot ∧ tick ∣ q ∧
      ∃ dust, dust < tick ∧ q + dust = credit + earned := by
  unfold collect at ok
  split at ok
  · dsimp only at ok ⊢
    split at ok <;> cases ok
    have h := Pricing.floor_spec (credit + shares * (growth - debt) / 10^28) 1 tick (by decide) ht
    simp only [Nat.mul_one] at h
    let exactValue := credit + shares * (growth - debt) / 10^28
    exact ⟨‹_›,‹_›,h.2.2,exactValue - Pricing.down exactValue 1 tick,
      by unfold exactValue; omega,by unfold exactValue; omega⟩
  · contradiction

theorem exercise_spec {how : Exercise} (ok : exercise s how tick = some q) :
    ∃ id lock wanted, s.arg "position_id" = some (.integer id) ∧
      stock s (.integer id) "OptFactoryPositionCollateralLocked" = some lock ∧
      desire s (.integer id) how tick lock = some wanted ∧
      q ≤ lock ∧ q ≤ wanted ∧ (q = wanted ∨ q = lock) := by
  unfold exercise at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨lock,held,wanted,wish,eq⟩ := ok
    cases eq
    exact ⟨_,_,_,‹_›,held,wish,by omega,by omega,by omega⟩
  · contradiction

theorem order_spec {bid refund : Bool} (ok : order s bid refund = some q) :
    ∃ id amount base quote rb rq, s.arg "order_id" = some (.name id) ∧
      number s (.name id) "OrderSide" = some (if bid then 1 else 2) ∧
      s.cell "OrderAmount" (.name id) = some (some (.quantity amount)) ∧
      s.cell "OrderBaseOut" (.name id) = some (some (.quantity base)) ∧
      s.cell "OrderQuoteOut" (.name id) = some (some (.quantity quote)) ∧
      s.cell "OrderBaseRefund" (.name id) = some (some (.quantity rb)) ∧
      s.cell "OrderQuoteRefund" (.name id) = some (some (.quantity rq)) ∧
      (if bid then rb = 0 ∧ quote = 0 ∧ rq ≤ amount ∧ q = (if refund then rq else base)
       else rq = 0 ∧ base + rb = amount ∧ q = (if refund then rb else quote)) := by
  have observed (x : Option (Option Value)) (a : Nat) :
      qty x.join = some a ↔ x = some (some (.quantity a)) := by
    rw [AmountArithmetic.qty_iff]; cases x <;> simp
  unfold order at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,observed] at ok
    obtain ⟨side,src,amount,a,base,b₁,quote,b₂,rb,b₃,rq,b₄,out⟩ := ok
    refine ⟨_,_,_,_,_,_,‹_›,?_,a,b₁,b₂,b₃,b₄,?_⟩
    all_goals
      cases bid <;> simp at out ⊢
      all_goals simp_all
  · contradiction

end SoraSwap.AmountMarket
