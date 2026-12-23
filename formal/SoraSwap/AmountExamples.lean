/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountBindingCoverage
import SoraSwap.AssetAlignmentExamples

/-! Concrete rejects exercise the same alignment used for a signed line.
    The smaller arithmetic fixtures use scale-28 units throughout. -/
namespace SoraSwap.AmountExamples
open AssetPermitExamples (approve sale resolve)
open AssetAlignmentExamples (cancel issue)
open AssetAlignment (align)
open AssetBindings (all)
open AssetValues (Value)
open AmountFormula (Inputs)
open AmountMarket (removal collect)
open AmountRoute (Leg)

def refund (ρ : AssetInstruction.Resolution 3) (q : Nat) :=
  let a := approve "batch_amm.epoch_auction" "cancel_order" [⟨"order_id",.name⟩] [("order_id","order")] []
  align all ρ a.ticket [cancel 0] [⟨11,.transfer 1 0 q⟩]

def distribution (q : Nat) :=
  align all resolve sale.ticket issue [⟨20,.registerOnce⟩,⟨20,.mint 1 (10 * 10^28)⟩,
    ⟨20,.transfer 1 2 q⟩]

theorem computed :
    refund resolve 7 = true ∧ refund resolve 8 = false ∧
    refund {resolve with storage := {resolve.storage with amountAt := fun _ _ _ _ _ => none}} 7 =
      false ∧ distribution (10^28) = true ∧ distribution (10^28+1) = false := by
  decide +kernel

def snapshot : Inputs where
  arg
    | "sale" | "intent_id" | "order_id" => some (.name "id")
    | "series_id" | "position_id" => some (.integer 7)
    | "notional" => some (.quantity 159)
    | "margin" => some (.integer 3)
    | _ => none
  scalar
    | "ListingFeeAmount" => some (.quantity 20)
    | _ => none
  cell name k := match name,k with
    | "Seeded",.name "id" => some (some (.integer 1))
    | "Sold",.name "id" => some (some (.quantity 100))
    | "ClaimedSupply",.name "id" => some (some (.quantity 30))
    | "ClaimInventory",.name "id" => some (some (.quantity 120))
    | "SeedInventory",.name "id" => some (some (.quantity 20))
    | "IntentAmountIn",.name "id" => some (some (.quantity 200))
    | "IntentSolverFeeBps",.name "id" => some (some (.integer 1800))
    | "OptFactorySeriesPremiumBps",.integer 7 => some (some (.integer 5000))
    | "OptFactorySeriesBumpActive",.integer 7 => some (some (.integer 1))
    | "OptFactorySeriesBumpPercentBps",.integer 7 => some (some (.integer 4000))
    | "OptFactoryPositionSeriesId",.integer 7 => some (some (.integer 3))
    | "OptFactoryPositionKind",.integer 7 => some (some (.integer 2))
    | "OptFactoryPositionNotional",.integer 7 => some (some (.quantity 500))
    | "OptFactoryPositionCollateralLocked",.integer 7 => some (some (.quantity 510))
    | "OptFactorySeriesCollateralMultiplierBps",.integer 3 => some (some (.integer 12000))
    | "OptFactorySeriesFinalBaseReturnBps",.integer 3 => some (some (.integer 4000))
    | "OptFactorySeriesFinalQuoteReturnBps",.integer 3 => some (some (.integer (-1000)))
    | "OrderSide",.name "id" => some (some (.integer 2))
    | "OrderAmount",.name "id" => some (some (.quantity 100))
    | "OrderBaseOut",.name "id" => some (some (.quantity 40))
    | "OrderQuoteOut",.name "id" => some (some (.quantity 50))
    | "OrderBaseRefund",.name "id" => some (some (.quantity 60))
    | "OrderQuoteRefund",.name "id" => some (some (.quantity 0))
    | _,_ => none
  scale := 27

theorem rounding :
    AmountFormula.compute snapshot .inventory = some 70 ∧
    AmountFormula.compute snapshot .premium = some 90 ∧
    AmountFormula.compute snapshot (.solver true) = some 30 ∧
    AmountFormula.compute snapshot (.solver false) = some 170 ∧
    AmountFormula.compute snapshot (.deposit "margin") = some (3 * 10^28) ∧
    AmountFormula.compute snapshot .listing = some 20 ∧
    AmountFormula.solver 201 1800 27 true = none ∧
    AmountFormula.solver 200 10001 27 true = none ∧
    AmountFormula.premium 159 5000 4000 29 = none := by decide +kernel

def capped : Inputs :=
  {snapshot with cell := fun name k =>
    match name,k with
    | "OptFactorySeriesFinalBaseReturnBps",.integer 3 => some (some (.integer 9000))
    | "OptFactoryPositionNotional",_ | "OptFactorySeriesCollateralMultiplierBps",_ => none
    | _,_ => snapshot.cell name k}

theorem positions :
    AmountMarket.compute capped (.exercise .spread) = some 510 ∧
    removal 2 3 4 223 10 = some 110 ∧ removal 2 1 4 223 10 = none ∧
    collect 30 7 0 (5 * 10^27) 40 10 = some 20 ∧
    collect 30 7 0 (5 * 10^27) 10 10 = none ∧ collect 30 7 4 3 40 10 = none ∧
    AmountMarket.compute snapshot (.exercise .spread) = some 300 ∧
    AmountMarket.compute snapshot (.exercise .early) = none ∧
    AmountMarket.compute snapshot (.order false false) = some 50 ∧
    AmountMarket.compute snapshot (.order false true) = some 60 ∧
    AmountMarket.compute snapshot (.order true true) = none := by decide +kernel

def legs : List (Option Leg) := [some .slice,some .fund,some .collect,some .pay]

def moves (take give : Nat) : List (Ledger.Op 3) :=
  [⟨10,.transfer 0 1 7⟩,⟨10,.transfer 1 2 take⟩,
   ⟨11,.transfer 2 1 5⟩,⟨11,.transfer 1 0 give⟩]

theorem cycles :
    AmountRoute.check (legs ++ legs) (moves 7 5 ++ moves 7 5) = true ∧
    AmountRoute.check legs (moves 6 5) = false ∧
    AmountRoute.check legs (moves 7 4) = false ∧
    AmountRoute.check legs.reverse (moves 7 5) = false ∧
    AmountRoute.check legs (moves 7 5).dropLast = false := by decide +kernel

end SoraSwap.AmountExamples
