/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountAccrual

/-! Synthetic inputs at the actual transfer sites. Quantities are in units
    of 10⁻²⁸ and decimals use the same fixed-point scale. -/
namespace SoraSwap.AmountAccrualExamples
open AssetValues (Value)
open AmountFormula (Inputs)
open AmountAccrual (Rule compute)

def atSite (root helper : String) := do
  let b ← AssetBinding.bind AssetBindings.all ⟨[helper ++ "#0",root],0,.transfer⟩
  return (← AmountAccrual.select b).2

theorem sites :
    atSite "farms.farm.claim" "farms.farm.move_asset_if_needed" = some .farm ∧
    atSite "margin.portfolio_margin.liquidate_account"
      "margin.portfolio_margin.move_market_collateral" = some .margin ∧
    atSite "launchpad.sale_factory.claim_allocation"
      "launchpad.sale_factory.move_asset_if_needed" = some .vesting ∧
    atSite "launchpad.sale_factory.withdraw_inventory"
      "launchpad.sale_factory.move_asset_if_needed" = none := by
  decide +kernel

def farm (scale : Nat) (row : Option (Option Value)) : Inputs where
  arg := fun k => if k = "position" then some (.name "p") else none
  scalar := fun _ => none
  cell := fun state key => if state = "Accrued" ∧ key = .name "p" then row else none
  scale := scale

theorem reward :
    compute (farm 27 (some (some (.quantity 27)))) .farm = some 20 ∧
    compute (farm 28 (some (some (.quantity 27)))) .farm = some 27 ∧
    compute (farm 29 (some (some (.quantity 27)))) .farm = none ∧
    compute (farm 27 (some none)) .farm = some 0 ∧
    compute (farm 27 (some (some (.integer 27)))) .farm = none ∧
    compute (farm 27 none) .farm = none := by
  decide +kernel

def account (held : Nat) (rate : Option (Option Value)) : Inputs where
  arg := fun k => if k = "account_key" then some (.name "a") else none
  scalar := fun _ => none
  cell := fun state key => match state,key with
    | "AccountMarket",.name "a" => some (some (.name "m"))
    | "MarketLiquidationPenaltyBps",.name "m" => rate
    | "AccountCollateral",.name "a" => some (some (.quantity held))
    | "AccountExposure",.name "a" => some (some (.quantity 2500))
    | _,_ => none
  scale := 26

theorem seizure :
    compute (account 5000 (some none)) .margin = some 2600 ∧
    compute (account 5000 (some (some (.decimal (12505 * 10^27))))) .margin = some 2800 ∧
    compute (account 900 (some none)) .margin = some 900 ∧
    compute (account 901 (some none)) .margin = none ∧
    compute (account 5000 none) .margin = none ∧
    compute (account 5000 (some (some (.integer 500)))) .margin = none ∧
    compute (account 5000 (some (some (.decimal (-1))))) .margin = none ∧
    compute (account 5000 (some (some (.decimal (2001 * 10^28))))) .margin = none := by
  decide +kernel

def allocation (height : Option Value) (paid : Nat) : Inputs where
  arg := fun k => if k = "allocation" then some (.name "a") else none
  scalar := fun k => if k = "context::block_height()" then height else none
  cell := fun state key => match state,key with
    | "AllocationSale",.name "a" => some (some (.name "s"))
    | "AllocationSaleAmount",.name "a" => some (some (.quantity 200))
    | "AllocationClaimed",.name "a" => some (some (.quantity paid))
    | "ClaimStartSlot",.name "s" => some (some (.integer 10))
    | "ClaimEndSlot",.name "s" => some (some (.integer 24))
    | _,_ => none
  scale := 27

theorem release :
    compute (allocation (some (.integer 15)) 30) .vesting = some 40 ∧
    compute (allocation (some (.integer 24)) 30) .vesting = some 170 ∧
    compute (allocation (some (.integer 9)) 0) .vesting = none ∧
    compute (allocation (some (.integer 15)) 70) .vesting = none ∧
    compute (allocation (some (.integer 15)) 80) .vesting = none ∧
    compute (allocation (some (.integer 15)) 31) .vesting = none ∧
    compute (allocation none 30) .vesting = none := by
  decide +kernel

end SoraSwap.AmountAccrualExamples
