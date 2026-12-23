/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountConsistency
import SoraSwap.AssetPermitExamples

/-! Synthetic solver fills. Missing cells and different observed fee rates
    matter even when two rounded payments happen to agree. -/
namespace SoraSwap.AmountConsistencyExamples
open AssetPermitExamples (approve resolve)
open AmountConsistency (accepts root)
open AssetBindings (all)
open Ledger (Op)
open AssetValues (Value)

def ticket := (approve "intents.settlement_router" "fill_intent"
  [⟨"intent_id",.name⟩,⟨"amount_out",.quantity⟩] [("intent_id","trade"),("amount_out","1")] []).ticket

def site (i : Nat) : AssetPath.Site :=
  ⟨["intents.settlement_router.move_asset#" ++ toString i,root],0,.transfer⟩

def observed (amount : Nat) (rate : Int) (name : String) : Option (Option Value) :=
  match name with
  | "IntentAmountIn" => some (some (.quantity amount))
  | "IntentSolverFeeBps" => some (some (.integer rate))
  | _ => none

def venue (owner fees : String) (reads : Nat → String → Option (Option Value)) :
    AssetInstruction.Resolution 3 :=
  { resolve with storage := { resolve.storage with
    accountAt := fun addr name =>
      if addr ≠ "intents.settlement_router" then none else
        match name with
        | "RouterCustodyAccount" => some 1
        | "RouterFeeAccount" => resolve.account fees
        | _ => none
    mapAt := fun addr name key =>
      if addr ≠ "intents.settlement_router" ∨ key ≠ .name "trade" then none else
        match name with
        | "IntentInputAsset" => some (some (.asset "base"))
        | "IntentOutputAsset" => some (some (.asset "quote"))
        | "IntentOwner" => some (some (.account owner))
        | _ => none
    amountAt := fun _ addr name key j =>
      if addr = "intents.settlement_router" ∧ key = .name "trade" then reads j name else none } }

def deliver : Op 3 := ⟨11,.transfer 0 2 (10^28)⟩
def net (q : Nat) : Op 3 := ⟨10,.transfer 1 0 q⟩
def fee (q : Nat) : Op 3 := ⟨10,.transfer 1 2 q⟩

def fill (reads : Nat → String → Option (Option Value)) :=
  accepts all (venue "treasury" "treasury" reads) ticket [site 0,site 1,site 2]
    [deliver,net 90,fee 10]

theorem consistent :
    fill (fun j => if j = 0 then fun _ => none else observed 100 1000) = true ∧
    fill (fun j => if j = 2 then observed 101 1000 else observed 100 1000) = false ∧
    fill (fun j => if j = 2 then observed 100 1001 else observed 100 1000) = false ∧
    fill (fun j => if j = 2 then fun _ => none else observed 100 1000) = false := by
  decide +kernel

def self (rate : Int) :=
  accepts all (venue "alice" "treasury" (fun _ => observed 100 rate)) ticket

theorem optional :
    self 0 [site 1] [net 100] = true ∧ self 10000 [site 2] [fee 100] = true ∧
    self 1 [site 1] [net 100] = true ∧ self 1000 [site 1,site 2] [net 90,fee 10] = true ∧
    self 1000 [site 1] [net 90] = false ∧ self 1000 [site 2] [fee 10] = false ∧
    self 0 [site 1,site 2] [net 100,fee 0] = false ∧
    self 0 [site 0,site 1] [deliver,net 100] = false ∧ self 0 [] [] = false := by
  decide +kernel

theorem separate :
    accepts all (venue "treasury" "alice" (fun _ => observed 100 1000)) ticket
      [site 0,site 1,site 2] [deliver,net 90,net 10] = true ∧
    accepts all (venue "treasury" "alice" (fun _ => observed 100 1000)) ticket
      [site 0,site 2,site 1] [deliver,net 90,net 10] = false ∧
    accepts all (venue "treasury" "treasury" (fun _ => observed 100 1000)) ticket
      [site 1,site 2] [net 90,fee 10] = false ∧
    self 1000 [site 1,site 2] [net 90,⟨11,.transfer 1 2 10⟩] = false ∧
    accepts all resolve (AssetPermitExamples.fund "1").ticket [] [] = true := by
  decide +kernel

end SoraSwap.AmountConsistencyExamples
