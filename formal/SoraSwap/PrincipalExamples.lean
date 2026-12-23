/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetCheckedExamples
import SoraSwap.AssetAlignmentExamples

/-! Reject independently changed configuration, instance, caller, map
    observations and asset choices, keeping the submitted request fixed. -/
namespace SoraSwap.PrincipalExamples
open AssetInstruction (Instances Resolution)
open AssetPermitExamples (resolve approve fund swap redeem)
open AssetAlignmentExamples (cover)
open AssetCheckedExamples (inner routerStack)
open AssetAlignment (align)
open AssetBindings (all)
open AssetPath (Site)

def reserve (db : Instances 3) (a : Nat) (dest : Fin 3) :=
  align all {resolve with storage := db} (fund "1").ticket [cover 0]
    [⟨a,.transfer 0 dest (10^28)⟩]

theorem custody :
    reserve resolve.storage 10 1 = true ∧ reserve resolve.storage 10 2 = false ∧
    reserve resolve.storage 11 1 = false ∧
    reserve {resolve.storage with assetAt := fun _ _ => none} 10 1 = false ∧
    reserve {resolve.storage with accountAt := fun _ _ => none} 10 1 = false := by
  decide +kernel

def poolInput (db : Instances 3) (who : Fin 3) :=
  align all {resolve with storage := db} (SwapIntentExamples.routed "1").ticket
    [inner 0] [⟨10,.transfer who 1 5⟩]

theorem imported :
    poolInput resolve.storage 2 = true ∧ poolInput resolve.storage 0 = false ∧
    poolInput {resolve.storage with imported := fun _ _ => none} 2 = false ∧
    poolInput {resolve.storage with imported := fun _ _ => some "pool-B"} 2 = false ∧
    poolInput {resolve.storage with subject := fun _ => none} 0 = false := by
  decide +kernel

def sourceRole (stack : List String) :=
  (AssetBinding.bind all ⟨stack,0,.transfer⟩).bind fun b => AssetOperands.roleAt b "source"

def hookStack := ["dlmm.dlmm_router.route_swap_impl#0","dlmm.dlmm_router.route_exact_in_base#0",
  "dlmm_hooks.hook_manager.settle_twamm_slice#0","dlmm_hooks.hook_manager.native_twamm_tick"]

theorem scopes :
    sourceRole routerStack = some .alias ∧
    sourceRole hookStack = none ∧
    sourceRole ["options.factory.move_settlement_asset#0","options.factory.buy_position#0",
      "options.factory.buy_shout"] = some .helper := by
  decide +kernel

def poolSite (j : Nat) : Site :=
  ⟨["dlmm.dlmm_pool.move_asset_if_needed#" ++ toString j,"dlmm.dlmm_pool.swap_direction#0",
    "dlmm.dlmm_pool.swap_exact_in_impl#0","dlmm.dlmm_pool.swap_exact_in"],0,.transfer⟩

def direct (asset : String) (a b : Ledger.Asset) :=
  align all resolve (swap asset "1").ticket [poolSite 0,poolSite 1]
    [⟨a,.transfer 0 1 5⟩,⟨b,.transfer 1 0 3⟩]

theorem direction :
    direct "base" 10 11 = true ∧ direct "quote" 11 10 = true ∧
    direct "base" 11 10 = false ∧ direct "quote" 11 11 = false ∧
    direct "sale" 20 10 = false := by
  decide +kernel

def share (db : Instances 3) (asset : Ledger.Asset) :=
  align all {resolve with storage := db} redeem.ticket
    [⟨["vaults.manager.request_redeem"],0,.burn⟩] [⟨asset,.burn 0 1⟩]

theorem lookup :
    share resolve.storage 30 = true ∧ share resolve.storage 10 = false ∧
    share {resolve.storage with mapAt := fun _ _ _ => none} 30 = false ∧
    share {resolve.storage with mapAt := fun _ _ _ => some (some (.account "vault"))} 30 = false := by
  decide +kernel

end SoraSwap.PrincipalExamples
