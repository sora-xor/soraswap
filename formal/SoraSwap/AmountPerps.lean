/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountFormula
import SoraSwap.PositionMargin

/-!
Recover the seven remaining perpetuals payouts. The indexed raw state is
taken before funding settlement for this position. Both legs of the same
liquidation or modification use that same input state.
-/
namespace SoraSwap.AmountPerps
open AssetBinding (Binding Call)
open AssetFrame (Frame)
open AssetValues (Value)
open AmountFormula (Inputs number whole)
open Reserves (Pool Backed surplus)
open PerpsFunding (Position)
open PerpsFunding.Projection (pending settle pnl)
open PositionMargin (Adjustment)

inductive Rule where
  | claim
  | close
  | profit
  | released
  | keeper
  | residual
  | native
  deriving DecidableEq

def expression (payment move : Call) : Option String := do
  if payment.target = "perps.perps_engine.settle_collateral" ∧
      move.target = "perps.perps_engine.move_asset_if_needed" ∧
      move.args.lookup "amount" = some "settled" then payment.args.lookup "amount"
  else none

def classify (root : String) (f : Frame) : Option Rule := do
  if f.name ≠ "perps.perps_engine.move_asset_if_needed" ∨ f.expr ≠ "checked_quantity(amount)" then
    none
  else
    match f.before with
    | [payment,move] =>
      match root,← expression payment move with
      | "perps.perps_engine.claim_funding_owed","paid" => some .claim
      | "perps.perps_engine.close_position","min_int(a:payout,b:position_payout_budget(margin:margin))" =>
          some .close
      | _,_ => none
    | [change,payment,move] =>
      guard (root = "perps.perps_engine.modify_position" ∧
        change.target = "perps.perps_engine.apply_margin_change" ∧
        change.args = [("realized_pnl","realized_pnl"),("margin_delta","margin_delta")])
      match ← expression payment move with
      | "min_int(a:realized_pnl,b:general_surplus())" => some .profit
      | "released_margin" => some .released
      | _ => none
    | [candidate,liquidate,payment,move] =>
      let forwarded := ["position_id","market_id","mark_price_bps","index_price_bps"].map fun k => (k,k)
      guard (candidate.args = forwarded ++ [("current_slot","current_slot")] ∧ liquidate.args = forwarded)
      match root,candidate.target,liquidate.target,← expression payment move with
      | "perps.perps_engine.run_liquidation_pass","perps.perps_engine.process_liquidation_candidate",
        "perps.perps_engine.liquidate_position","min_int(a:min_int(a:reward_request,b:margin),b:payout_budget)" =>
          some .keeper
      | "perps.perps_engine.run_liquidation_pass","perps.perps_engine.process_liquidation_candidate",
        "perps.perps_engine.liquidate_position","min_int(a:owner_residual_request,b:payout_budget-settled_keeper_reward)" =>
          some .residual
      | "perps.perps_engine.native_lifecycle_tick","perps.perps_engine.process_liquidation_candidate_native",
        "perps.perps_engine.liquidate_position_native","min_int(a:owner_residual_request,b:position_payout_budget(margin:margin))" =>
          some .native
      | _,_,_,_ => none
    | _ => none

def select (b : Binding) : Option (Frame × Rule) := do
  let f ← AssetFrame.locate b "amount"
  return (f,← classify b.root f)

def int : Option Value → Option Int
  | some (.integer z) => some z
  | _ => none

def signed (s : Inputs) (id : Nat) (field : String) : Option Int := do
  let seen ← s.cell field (.integer id)
  int (some (seen.getD (.integer 0)))

def position (s : Inputs) : Rule → Option Nat
  | .keeper | .residual | .native => whole (s.scalar "scan.position_id")
  | _ => whole (s.arg "position_id")

def checkMarket (s : Inputs) (market : Nat) : Rule → Option Unit
  | .keeper | .residual => do
    if (← whole (s.arg "market_id")) = market then some () else none
  | .native => do
    let cursor ← int (s.scalar "PerpsLifecycleMarketCursor")
    let next ← whole (s.scalar "PerpsNextMarketId")
    let selected := if cursor ≤ 0 ∨ next ≤ cursor then 1 else cursor.toNat
    if selected = market ∧ market < next then some () else none
  | _ => some ()

structure Snapshot where
  id : Nat
  market : Nat
  pool : Pool

def snapshot (s : Inputs) (r : Rule) : Option Snapshot := do
  let id ← position s r
  let market ← number s (.integer id) "PerpsPositionMarketId"
  let _ ← checkMarket s market r
  let cash ← whole (s.scalar "PerpsCollateralPoolBalance")
  let reserved ← whole (s.scalar "PerpsReservedMargin")
  let earmarked ← whole (s.scalar "PerpsFundingBalanceTotal")
  let selected ← number s (.integer market) "PerpsMarketFundingBalance"
  if selected ≤ earmarked ∧ reserved + earmarked ≤ cash then
    some ⟨id,market,⟨cash,reserved,earmarked,selected⟩⟩
  else none

structure Exposure where
  row : Position
  index : Int
  mark : Nat

def exposure (s : Inputs) (d : Snapshot) : Option Exposure := do
  let size ← signed s d.id "PerpsPositionSize"
  let entry ← number s (.integer d.id) "PerpsPositionEntryPrice"
  let settled ← signed s d.id "PerpsPositionFundingIndex"
  let margin ← number s (.integer d.id) "PerpsPositionMargin"
  let owed ← number s (.integer d.id) "PerpsPositionFundingOwed"
  let index ← signed s d.market "PerpsMarketFundingIndex"
  let mark ← number s (.integer d.market) "PerpsMarketLastMarkPrice"
  if 0 < entry ∧ 0 < mark ∧ margin ≤ d.pool.reserved then
    some ⟨⟨size,entry,settled,margin,owed⟩,index,mark⟩
  else none

def adjustment (s : Inputs) (d : Snapshot) (x : Exposure) : Option Adjustment := do
  let change ← int (s.arg "size_delta")
  let delta ← int (s.arg "margin_delta")
  let request ← whole (s.arg "requested_leverage_bps")
  let maximum ← number s (.integer d.market) "PerpsMarketMaxLeverageBps"
  let bps ← number s (.integer d.market) "PerpsMarketMaintenanceMarginBps"
  if request ≤ maximum then
    PositionMargin.Projection.modify d.pool x.row x.index x.mark
      (if request = 0 then maximum else request) bps change delta
  else none

def liquidation (s : Inputs) (d : Snapshot) (x : Exposure) (native : Bool) :
    Option Liquidation.Result := do
  let bps ← number s (.integer d.market) "PerpsMarketMaintenanceMarginBps"
  let status ← number s (.integer d.id) "PerpsPositionStatus"
  let queued ← number s (.integer d.id) "PerpsPositionQueuedSlot"
  let now ← whole (s.scalar "context::block_height()")
  let rate := if native then some 0 else number s (.integer d.market) "PerpsMarketLiquidationFeeBps"
  let fee ← rate
  Liquidation.Projection.process d.pool x.row x.mark x.index bps status queued now native fee

def close (d : Snapshot) (x : Exposure) :=
  PerpsFunding.Projection.close (settle d.pool x.row.margin (pending x.row x.index)) (pnl x.row x.mark)

def units (s : Inputs) (d : Snapshot) : Rule → Option Nat
  | .claim => do
    let owed ← number s (.integer d.id) "PerpsPositionFundingOwed"
    return (← PerpsFunding.Projection.claim d.pool owed).paid
  | .close => do return (close d (← exposure s d)).paid
  | .profit => do return (← adjustment s d (← exposure s d)).profit
  | .released => do return (← adjustment s d (← exposure s d)).withdrawal
  | .keeper => do return (← liquidation s d (← exposure s d) false).keeper
  | .residual => do return (← liquidation s d (← exposure s d) false).residual
  | .native => do return (← liquidation s d (← exposure s d) true).residual

def compute (s : Inputs) (r : Rule) : Option Nat := do
  let d ← snapshot s r
  return (← units s d r) * 10^28


variable {s : Inputs} {b : Binding} {f : Frame} {r : Rule} {d : Snapshot} {x : Exposure}
  {q z : Nat}

theorem selected (hit : select b = some (f,r)) :
    AssetFrame.locate b "amount" = some f ∧ classify b.root f = some r := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,loc,_,which,eq⟩ := hit
  cases eq
  exact ⟨loc,which⟩

theorem int_iff {v : Option Value} {i : Int} : int v = some i ↔ v = some (.integer i) := by
  cases v with
  | none => simp [int]
  | some val => cases val <;> simp [int]

theorem signed_iff {id : Nat} {field : String} {i : Int} :
    signed s id field = some i ↔
      s.cell field (.integer id) = some (some (.integer i)) ∨
      (s.cell field (.integer id) = some none ∧ i = 0) := by
  unfold signed
  cases s.cell field (.integer id) with
  | none => simp
  | some entry => cases entry <;> simp [int_iff,eq_comm (a := i)]

theorem pool_read (ok : snapshot s r = some d) :
    position s r = some d.id ∧
    number s (.integer d.id) "PerpsPositionMarketId" = some d.market ∧
    checkMarket s d.market r = some () ∧
    whole (s.scalar "PerpsCollateralPoolBalance") = some d.pool.cash ∧
    whole (s.scalar "PerpsReservedMargin") = some d.pool.reserved ∧
    whole (s.scalar "PerpsFundingBalanceTotal") = some d.pool.earmarked ∧
    number s (.integer d.market) "PerpsMarketFundingBalance" = some d.pool.selected ∧
    Backed d.pool := by
  simp only [snapshot,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,id,_,market,_,matched,_,cash,_,reserved,_,earmarked,_,pot,eq⟩ := ok
  split at eq
  · rename_i valid
    cases eq
    exact ⟨id,market,matched,cash,reserved,earmarked,pot,valid⟩
  · contradiction

theorem position_read (ok : exposure s d = some x) :
    signed s d.id "PerpsPositionSize" = some x.row.size ∧
    number s (.integer d.id) "PerpsPositionEntryPrice" = some x.row.entry.toNat ∧
    signed s d.id "PerpsPositionFundingIndex" = some x.row.settledIndex ∧
    number s (.integer d.id) "PerpsPositionMargin" = some x.row.margin ∧
    number s (.integer d.id) "PerpsPositionFundingOwed" = some x.row.owed ∧
    signed s d.market "PerpsMarketFundingIndex" = some x.index ∧
    number s (.integer d.market) "PerpsMarketLastMarkPrice" = some x.mark ∧
    0 < x.row.entry ∧ 0 < x.mark ∧ x.row.margin ≤ d.pool.reserved := by
  simp only [exposure,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,size,_,entry,_,idx,_,margin,_,owed,_,funding,_,mark,eq⟩ := ok
  split at eq
  · rename_i valid
    cases eq
    exact ⟨size,entry,idx,margin,owed,funding,mark,by simpa using valid.1,valid.2⟩
  · contradiction

theorem locked (ok : exposure s d = some x) : x.row.margin ≤ d.pool.reserved :=
  (position_read ok).2.2.2.2.2.2.2.2.2

def Payment (s : Inputs) (d : Snapshot) (z : Nat) : Rule → Prop
  | .claim => ∃ owed out, number s (.integer d.id) "PerpsPositionFundingOwed" = some owed ∧
      PerpsFunding.Projection.claim d.pool owed = some out ∧ out.paid = z
  | .close => ∃ x, exposure s d = some x ∧ (close d x).paid = z
  | .profit => ∃ x a, exposure s d = some x ∧ adjustment s d x = some a ∧ a.profit = z
  | .released => ∃ x a, exposure s d = some x ∧ adjustment s d x = some a ∧ a.withdrawal = z
  | .keeper => ∃ x out, exposure s d = some x ∧ liquidation s d x false = some out ∧ out.keeper = z
  | .residual => ∃ x out, exposure s d = some x ∧ liquidation s d x false = some out ∧ out.residual = z
  | .native => ∃ x out, exposure s d = some x ∧ liquidation s d x true = some out ∧ out.residual = z

theorem units_iff : units s d r = some z ↔ Payment s d z r := by
  cases r <;> simp [units,Payment,Option.bind_eq_some_iff]

theorem compute_iff : compute s r = some q ↔
    ∃ d z, snapshot s r = some d ∧ Payment s d z r ∧ z * 10^28 = q := by
  simp [compute,Option.bind_eq_some_iff,units_iff]

theorem claim_paid (ok : snapshot s .claim = some d) (paid : Payment s d z .claim) :
    ∃ owed out, number s (.integer d.id) "PerpsPositionFundingOwed" = some owed ∧
      PerpsFunding.Projection.claim d.pool owed = some out ∧
      0 < z ∧ z = min owed (d.pool.selected + surplus d.pool) ∧
      z + out.owed = owed ∧ Backed out.pool ∧ out.pool.cash + z = d.pool.cash := by
  obtain ⟨owed,out,seen,claim,rfl⟩ := paid
  obtain ⟨_,_,_,_,_,_,_,safe⟩ := pool_read ok
  obtain ⟨pos,exactPay,debt,backed,cash,_⟩ := PerpsFunding.claim_exact safe claim
  exact ⟨owed,out,seen,claim,pos,exactPay,debt,backed,cash⟩

theorem close_paid (ok : snapshot s .close = some d) (paid : Payment s d z .close) :
    ∃ x, exposure s d = some x ∧
      let after := settle d.pool x.row.margin (pending x.row x.index)
      z = min (Liquidation.target x.row x.mark x.index) (after.margin + surplus after.pool) ∧
      z + (close d x).owed ≤ Liquidation.target x.row x.mark x.index ∧
      Backed (close d x).pool ∧ (close d x).pool.cash + z = d.pool.cash := by
  obtain ⟨x,seen,rfl⟩ := paid
  obtain ⟨_,_,_,_,_,_,_,safe⟩ := pool_read ok
  obtain ⟨exactPay,_,bound,valid,cash,_⟩ :=
    PerpsFunding.owner_close safe (locked seen) x.mark x.index
  exact ⟨x,seen,exactPay,bound,valid,cash⟩

theorem adjusted {a : Adjustment} (ok : snapshot s r = some d) (seen : exposure s d = some x)
    (change : adjustment s d x = some a) :
    ∃ sizeDelta delta, s.arg "size_delta" = some (.integer sizeDelta) ∧
      s.arg "margin_delta" = some (.integer delta) ∧
      let after := settle d.pool x.row.margin (pending x.row x.index)
      let realized := PositionMargin.Projection.realized x.row (x.row.size + sizeDelta) x.mark
      a.profit = min realized.toNat (surplus after.pool) ∧ a.withdrawal = (-delta).toNat ∧
      a.deposit = delta.toNat ∧ Backed a.pool ∧
      a.pool.cash + a.profit + a.withdrawal = d.pool.cash + a.deposit := by
  obtain ⟨_,_,_,_,_,_,_,safe⟩ := pool_read ok
  simp only [adjustment,Option.bind_eq_bind,Option.bind_eq_some_iff] at change
  obtain ⟨size,readSize,delta,readDelta,_,_,_,_,_,_,done⟩ := change
  split at done
  · obtain ⟨_,_,effects,cash,_⟩ := PositionMargin.modified safe (locked seen) done
    exact ⟨size,delta,int_iff.mp readSize,int_iff.mp readDelta,
      effects.paid,effects.legs.2,effects.legs.1,effects.funded,cash⟩
  · contradiction

theorem liquidated {native : Bool} {out : Liquidation.Result}
    (ok : snapshot s r = some d) (seen : exposure s d = some x)
    (done : liquidation s d x native = some out) :
    ∃ fee, (if native then some 0 else number s (.integer d.market) "PerpsMarketLiquidationFeeBps") =
      some fee ∧
      let m := (settle d.pool x.row.margin (pending x.row x.index)).margin
      out.keeper = (if native then 0 else min (m * fee / 10000) m) ∧
      out.residual + out.owed ≤ Liquidation.target x.row x.mark x.index - out.keeper ∧
      Backed out.pool ∧ out.pool.cash + out.keeper + out.residual = d.pool.cash := by
  obtain ⟨_,_,_,_,_,_,_,safe⟩ := pool_read ok
  simp only [liquidation,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,_,_,_,_,fee,rate,process⟩ := done
  obtain ⟨keeper,bound,_,_,backed,cash,_⟩ := Liquidation.budget safe (locked seen) process
  exact ⟨fee,rate,keeper,bound,backed,cash⟩

end SoraSwap.AmountPerps
