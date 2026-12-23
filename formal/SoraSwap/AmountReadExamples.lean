/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountRead
import SoraSwap.AssetSignatures

/-! Synthetic map snapshots for actual generated signatures, call stacks
    and amount selectors. Each example isolates operand recovery. -/
namespace SoraSwap.AmountReadExamples
open AssetIntent (Ticket)
open AssetValues (Value)

theorem selectors :
    AmountMaps.all.length = 28 ∧
    (AmountMaps.all.map fun r => (r.root,r.writer,r.expression)).Nodup ∧
    AmountMaps.all.all (fun r => match r.key with
      | .indirect .. => false
      | _ => true) = true := by
  decide +kernel

def observations (_ : Ticket) : String → String → Nat → Option Value
  | "escrow.conditional_escrow","trigger.escrow_id",0 => some (.name "offer")
  | "dlmm_hooks.hook_manager","scan.twamm_slot",0
  | "dlmm_hooks.hook_manager","scan.twamm_slot",4 => some (.integer 17)
  | "dlmm_hooks.hook_manager","scan.twamm_slot",5 => some (.integer 65)
  | "dlmm_hooks.hook_manager","scan.twamm_slot",6 => some (.integer 18)
  | _,_,_ => none

def cells (t : Ticket) : String → String → Value → Nat → Option (Option Value)
  | "cover.policy_manager","CoverPolicyPayoutAmount",.integer 5,0 =>
      if t.key = 0 then some (some (.quantity 17)) else none
  | "cover.policy_manager","CoverPolicyPayoutAmount",.integer 6,0 => some none
  | "cover.policy_manager","CoverPolicyPayoutAmount",.integer 7,0 => some (some (.integer 17))
  | "escrow.conditional_escrow","EscrowAmount",.name "offer",0 => some (some (.quantity 8))
  | "rwa.market","RedemptionPayout",.name "r",0 => some none
  | "rwa.market","RedemptionShares",.name "r",1 => some (some (.quantity 3))
  | "launchpad.sale_factory","SeedPaymentAmount",.name "s",_ => some (some (.quantity 7))
  | "launchpad.sale_factory","SeedSaleAmount",.name "s",_ => some (some (.quantity 11))
  | "launchpad.sale_factory","Raised",.name "s",4 => some (some (.quantity 20))
  | "dlmm_hooks.hook_manager","TwammOrderExecutedOut",.name "o",_ => some (some (.quantity 8))
  | "dlmm_hooks.hook_manager","TwammOrderClaimedOut",.name "o",0 => some (some (.quantity 3))
  | "dlmm_hooks.hook_manager","TwammOrderClaimedOut",.name "o",1 => some (some (.quantity 8))
  | "dlmm_hooks.hook_manager","TwammOrderClaimedOut",.name "o",2 => some (some (.quantity 9))
  | "dlmm_hooks.hook_manager","TwammOrderBySlot",.integer 17,_
  | "dlmm_hooks.hook_manager","TwammOrderBySlot",.integer 65,_ => some (some (.name "o"))
  | "dlmm_hooks.hook_manager","TwammOrderBySlot",.integer 18,_ => some (some (.asset "o"))
  | "dlmm_hooks.hook_manager","TwammOrderSliceIn",.name "o",_ => some (some (.quantity 7))
  | "dlmm_hooks.hook_manager","TwammOrderRemainingIn",.name "o",4 => some (some (.quantity 3))
  | "dlmm_hooks.hook_manager","TwammOrderRemainingIn",.name "o",_ => some (some (.quantity 10))
  | _,_,_,_ => none

def resolver : AssetInstruction.Resolution 1 where
  account _ := none
  asset _ := none
  storage :=
    { imported := fun _ _ => none
      accountAt := fun _ _ => none
      assetAt := fun _ _ => none
      subject := fun _ => none
      mapAt := fun _ _ _ => none
      observed := observations
      scale := fun _ => 28
      amountAt := cells }

def lookup (contract method : String) (args : AssetPayload.Fields) (stack : List String)
    (ordinal i : Nat) (signer : Nat := 0) : Option (Option Nat) := do
  let root := contract ++ "." ++ method
  let sig ← AssetSignatures.all.find? fun s => decide (s.root = root)
  let t : Ticket := ⟨signer,⟨[],[],[],[],[],0,[]⟩,contract,contract,method,sig,args⟩
  let b ← AssetBinding.bind AssetBindings.all ⟨stack ++ [root],ordinal,.transfer⟩
  AmountRead.value resolver t b i

def claim (id : String) (signer : Nat) :=
  lookup "cover.policy_manager" "push_claim" [("policy_id",id)]
    ["cover.policy_manager.move_asset#0","cover.policy_manager.pay_claim#0"] 0 0 signer

theorem presence :
    claim "5" 0 = some (some 17) ∧ claim "5" 1 = some none ∧
    claim "05" 0 = some none ∧ claim "6" 0 = some (some 0) ∧
    claim "7" 0 = some none ∧ claim "8" 0 = some none ∧
    lookup "rwa.market" "settle_redemption" [("redemption_id","r")] [] 0 0 = some none ∧
    lookup "rwa.market" "settle_redemption" [("redemption_id","r")] [] 1 1 = some (some 3) := by
  decide +kernel

def seed (leg : Nat) (pool : Bool) :=
  let stack := if pool then
      ["dlmm.dlmm_pool.move_asset_if_needed#" ++ toString leg,
       "dlmm.dlmm_pool.transfer_pair#0","dlmm.dlmm_pool.add_position_liquidity_impl#0",
       "dlmm.dlmm_pool.seed_launchpad_liquidity#2"]
    else ["launchpad.liquidity_executor.move_seed#" ++ toString leg]
  lookup "launchpad.sale_factory" "seed_liquidity" [("sale","s")]
    (stack ++ ["launchpad.liquidity_executor.seed_liquidity#0","launchpad.sale_factory.activate_seed#0"])
    0 (if pool then leg + 2 else leg)

def earnings (i : Nat) :=
  lookup "dlmm_hooks.hook_manager" "claim_twamm" [("order_id","o")]
    ["dlmm_hooks.hook_manager.move_asset_if_needed#0"] 0 i

theorem differences :
    seed 0 false = some (some 7) ∧ seed 1 false = some (some 11) ∧
    seed 0 true = some (some 7) ∧ seed 1 true = some (some 11) ∧
    lookup "launchpad.sale_factory" "seed_liquidity" [("sale","s")]
      ["launchpad.sale_factory.move_asset_if_needed#1","launchpad.sale_factory.activate_seed#0"]
      0 4 = some (some 13) ∧
    earnings 0 = some (some 5) ∧ earnings 1 = some none ∧
    earnings 2 = some none ∧ earnings 3 = some none := by
  decide +kernel

def tick (i : Nat) :=
  lookup "dlmm_hooks.hook_manager" "native_twamm_tick" []
    ["dlmm.dlmm_router.route_swap_impl#0","dlmm.dlmm_router.route_exact_in_base#0",
     "dlmm_hooks.hook_manager.settle_twamm_slice#0"] 0 i

theorem iterations :
    tick 0 = some (some 7) ∧ tick 4 = some (some 3) ∧
    tick 5 = some none ∧ tick 6 = some none ∧ tick 7 = some none ∧
    lookup "escrow.conditional_escrow" "native_by_call_settle" []
      ["escrow.conditional_escrow.move_asset_if_needed#0","escrow.conditional_escrow.accept_impl#0"]
      0 0 = some (some 8) := by
  decide +kernel

end SoraSwap.AmountReadExamples
