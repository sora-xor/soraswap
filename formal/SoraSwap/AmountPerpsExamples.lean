/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountPerps

/-! Kernel checks with synthetic snapshots for each payout leg. -/
namespace SoraSwap.AmountPerpsExamples
open AmountPerps (Rule compute)
open AmountFormula (Inputs)
open AssetValues (Value)

def direct (name : String) (index : Nat) (collect : Bool := false) : Option Rule := do
  let helper := if collect then "collect_collateral" else "settle_collateral"
  let b ← AssetBinding.bind AssetBindings.all
    ⟨["perps.perps_engine.move_asset_if_needed#0",
      "perps.perps_engine." ++ helper ++ "#" ++ toString index,
      "perps.perps_engine." ++ name],0,.transfer⟩
  return (← AmountPerps.select b).2

def modify (index : Nat) (collect : Bool := false) : Option Rule := do
  let helper := if collect then "collect_collateral" else "settle_collateral"
  let b ← AssetBinding.bind AssetBindings.all
    ⟨["perps.perps_engine.move_asset_if_needed#0",
      "perps.perps_engine." ++ helper ++ "#" ++ toString index,
      "perps.perps_engine.apply_margin_change#0",
      "perps.perps_engine.modify_position"],0,.transfer⟩
  return (← AmountPerps.select b).2

def scan (native : Bool) (index : Nat) : Option Rule := do
  let suffix := if native then "_native" else ""
  let b ← AssetBinding.bind AssetBindings.all
    ⟨["perps.perps_engine.move_asset_if_needed#0",
      "perps.perps_engine.settle_collateral#" ++ toString index,
      "perps.perps_engine.liquidate_position" ++ suffix ++ "#0",
      "perps.perps_engine.process_liquidation_candidate" ++ suffix ++ "#0",
      if native then "perps.perps_engine.native_lifecycle_tick"
        else "perps.perps_engine.run_liquidation_pass"],0,.transfer⟩
  return (← AmountPerps.select b).2

theorem sites :
    direct "claim_funding_owed" 0 = some .claim ∧ direct "close_position" 0 = some .close ∧
    modify 0 = some .profit ∧ modify 2 = some .released ∧
    scan false 0 = some .keeper ∧ scan false 1 = some .residual ∧ scan true 0 = some .native ∧
    direct "remove_margin" 0 = none ∧ direct "withdraw_collateral_surplus" 0 = none ∧
    modify 1 true = none ∧ direct "add_margin" 0 true = none ∧
    direct "fund_collateral_pool" 0 true = none ∧ direct "open_position" 0 true = none := by
  decide +kernel

def args : String → Option Value
  | "position_id" => some (.integer 7)
  | "market_id" => some (.integer 2)
  | "size_delta" => some (.integer (-10))
  | "margin_delta" => some (.integer (-5))
  | "requested_leverage_bps" => some (.integer 20000)
  | _ => none

def scalar (cash now : Nat) : String → Option Value
  | "scan.position_id" => some (.integer 7)
  | "PerpsLifecycleMarketCursor" => some (.integer 2)
  | "PerpsNextMarketId" => some (.integer 3)
  | "PerpsCollateralPoolBalance" => some (.integer cash)
  | "PerpsReservedMargin" => some (.integer 110)
  | "PerpsFundingBalanceTotal" => some (.integer 70)
  | "context::block_height()" => some (.integer now)
  | _ => none

def state (margin mark : Nat) : String → Value → Option (Option Value)
  | "PerpsPositionMarketId",.integer 7 => some (some (.integer 2))
  | "PerpsPositionSize",.integer 7 => some (some (.integer 100))
  | "PerpsPositionEntryPrice",.integer 7 => some (some (.integer 10000))
  | "PerpsPositionFundingIndex",.integer 7 => some none
  | "PerpsPositionMargin",.integer 7 => some (some (.integer margin))
  | "PerpsPositionFundingOwed",.integer 7 => some (some (.integer 10))
  | "PerpsPositionStatus",.integer 7 => some (some (.integer 3))
  | "PerpsPositionQueuedSlot",.integer 7 => some (some (.integer 10))
  | "PerpsMarketFundingBalance",.integer 2 => some (some (.integer 5))
  | "PerpsMarketFundingIndex",.integer 2 => some (some (.integer 300))
  | "PerpsMarketLastMarkPrice",.integer 2 => some (some (.integer mark))
  | "PerpsMarketMaxLeverageBps",.integer 2 => some (some (.integer 30000))
  | "PerpsMarketMaintenanceMarginBps",.integer 2 => some (some (.integer 2500))
  | "PerpsMarketLiquidationFeeBps",.integer 2 => some (some (.integer 1000))
  | _,_ => none

def exampleInputs (cash margin mark now : Nat) : Inputs :=
  ⟨args,scalar cash now,state margin mark,28⟩

def amount (z : Nat) := some (z * 10^28)

theorem funding :
    compute (exampleInputs 200 0 9600 11) .claim = amount 10 ∧
    compute (exampleInputs 182 0 9600 11) .claim = amount 7 ∧
    compute (exampleInputs 175 0 9600 11) .claim = none ∧
    compute (exampleInputs 200 20 9600 11) .close = amount 23 ∧
    compute (exampleInputs 200 20 14000 11) .close = amount 45 ∧
    compute (exampleInputs 200 111 9600 11) .close = none := by
  decide +kernel

theorem changes :
    compute (exampleInputs 200 90 13000 11) .profit = amount 3 ∧
    compute (exampleInputs 200 90 13000 11) .released = amount 5 ∧
    compute (exampleInputs 200 20 13000 11) .released = none := by
  decide +kernel

theorem liquidations :
    compute (exampleInputs 200 20 9600 11) .keeper = amount 2 ∧
    compute (exampleInputs 200 20 9600 11) .residual = amount 21 ∧
    compute (exampleInputs 200 20 9600 11) .native = amount 23 ∧
    compute (exampleInputs 200 20 9600 10) .keeper = none ∧
    compute (exampleInputs 200 20 9600 10) .native = none ∧
    compute (exampleInputs 200 90 9600 11) .residual = none := by
  decide +kernel

theorem evidence :
    let s := exampleInputs 200 20 9600 11
    compute { s with scalar := fun k =>
      if k = "scan.position_id" then none else s.scalar k } .native = none ∧
    compute { s with cell := fun field key =>
      if field = "PerpsPositionFundingIndex" then none else s.cell field key } .close = none ∧
    compute { s with arg := fun k =>
      if k = "market_id" then some (.integer 1) else s.arg k } .keeper = none ∧
    compute { s with scalar := fun k =>
      if k = "PerpsLifecycleMarketCursor" then some (.integer 1) else s.scalar k } .native = none := by
  decide +kernel

end SoraSwap.AmountPerpsExamples
