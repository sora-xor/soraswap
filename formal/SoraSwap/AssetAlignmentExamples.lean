/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAlignment
import SoraSwap.AssetBindings
import SoraSwap.AssetRoutes
import SoraSwap.AssetPermitExamples

/-! Kernel checks of positional matching, including syntactically
    identical transfer helpers that receive different operands. -/
namespace SoraSwap.AssetAlignmentExamples
open AssetPermitExamples
open AssetPath (Site accepts)
open AssetAlignment (align)
open AssetBindings (all)

def cover (call : Nat) : Site :=
  ⟨["cover.policy_manager.move_asset#" ++ toString call,"cover.policy_manager.fund_reserve"],
    0,.transfer⟩

def funded (i amount : Nat) :=
  align all resolve (fund "1").ticket [cover i] [⟨10,.transfer 0 1 amount⟩]

theorem amount :
    funded 0 (10^28) = true ∧ funded 0 1 = false ∧ funded 1 (10^28) = false ∧
    align all resolve (fund "1").ticket [cover 0] [] = false := by
  decide +kernel

def factory := "launchpad.sale_factory.create_token_sale"

def issue : List Site :=
  [⟨[factory],0,.register⟩,⟨[factory],1,.mint⟩,
   ⟨["launchpad.sale_factory.move_asset_if_needed#0",factory],0,.transfer⟩]

def offered (coin : Ledger.Asset) (units : Nat) (treasury : Fin 3) :=
  align all resolve sale.ticket issue [⟨coin,.registerOnce⟩,⟨coin,.mint 1 units⟩,
    ⟨coin,.transfer 1 treasury (10^28)⟩]

theorem issue_order :
    accepts id factory AssetRoutes.«launchpad.sale_factory.create_token_sale» issue = true ∧
    accepts id factory AssetRoutes.«launchpad.sale_factory.create_token_sale» issue.reverse = false ∧
    offered 20 (10 * 10^28) 2 = true ∧
    offered 10 (10 * 10^28) 2 = false ∧
    offered 20 (9 * 10^28) 2 = false ∧
    offered 20 (10 * 10^28) 0 = false := by
  decide +kernel

def cancel (j : Nat) : Site :=
  ⟨["batch_amm.epoch_auction.move_asset_if_needed#" ++ toString j,
     "batch_amm.epoch_auction.cancel_order"],0,.transfer⟩

def coin (j : Nat) : Option String := do
  let b ← AssetBinding.bind all (cancel j)
  let [c] := b.calls | none
  c.args.lookup "asset"

theorem repeated :
    coin 0 = some "AuctionQuoteAsset" ∧ coin 1 = some "AuctionBaseAsset" ∧ coin 2 = none := by
  decide +kernel

def fixedPayer (i : Fin 3) :=
  approve "cover.policy_manager" "fund_reserve" [⟨"amount",.quantity⟩] [("amount","1")]
    [.transfer (.fixed 10) (.fixed i) (.fixed 1) (.param "amount")]

def reviewFund (i : Fin 3) :=
  AssetAlignment.review network users AssetSignatures.all resolve
    [⟨⟨"cover.policy_manager.fund_reserve",true,.assetOps,.write .transfer⟩,
      AssetRoutes.«cover.policy_manager.fund_reserve»⟩] all (fun _ => [cover 0]) (fixedPayer i)

/-- Both templates compile. Only the one paying from the actual
    request authority can pass the independent site check. -/
theorem fixed :
    (fixedPayer 0).ticket = (fixedPayer 2).ticket ∧
    run (fixedPayer 2) = some [⟨10,.transfer 2 1 (10^28)⟩] ∧
    reviewFund 0 = true ∧ reviewFund 2 = false := by
  have good : run (fixedPayer 0) = some [⟨10,.transfer 0 1 (10^28)⟩] := by
    unfold fixedPayer
    rw [instantiate] <;> decide +kernel
  have bad : run (fixedPayer 2) = some [⟨10,.transfer 2 1 (10^28)⟩] := by
    unfold fixedPayer
    rw [instantiate] <;> decide +kernel
  refine ⟨rfl,bad,?_⟩
  simp only [reviewFund,AssetAlignment.review,← AssetPermitExamples.singleton,good,bad]
  decide +kernel

theorem unresolved :
    align all ({resolve with account := fun _ => none} : AssetInstruction.Resolution 3) (fund "1").ticket
      [cover 0] [⟨10,.transfer 0 1 (10^28)⟩] = false ∧
    align all resolve {(fund "1").ticket with request := {(fund "1").ticket.request with body := []}}
      [cover 0] [⟨10,.transfer 0 1 (10^28)⟩] = false := by
  decide +kernel

def refund (i : Fin 3) :=
  let a := approve "batch_amm.epoch_auction" "cancel_order" [⟨"order_id",.name⟩]
    [("order_id","order")] []
  align all resolve a.ticket [cancel 0] [⟨11,.transfer 1 i 7⟩]

def deposit (i j : Fin 3) :=
  let a := approve "vaults.manager" "deposit" [⟨"vault_id",.name⟩,⟨"amount",.quantity⟩]
    [("vault_id","pool"),("amount","1")] []
  align all resolve a.ticket
    [⟨["vaults.manager.deposit"],0,.transfer⟩,⟨["vaults.manager.deposit"],1,.mint⟩]
    [⟨10,.transfer i 1 (10^28)⟩,⟨30,.mint j (10^28)⟩]

def shares (i : Fin 3) :=
  align all resolve redeem.ticket [⟨["vaults.manager.request_redeem"],0,.burn⟩] [⟨30,.burn i 1⟩]

theorem roles :
    refund 0 = true ∧ refund 2 = false ∧
    deposit 0 0 = true ∧ deposit 2 0 = false ∧ deposit 0 2 = false ∧
    shares 0 = true ∧ shares 2 = false := by
  decide +kernel

def swapSlot (nested : Bool) (i : Nat) (slot : String) :=
  let stack := if nested then ["dlmm.dlmm_pool.swap_exact_in_base#0",
    "dlmm.dlmm_router.route_swap_impl#0","dlmm.dlmm_router.route_swap"]
    else ["dlmm.dlmm_pool.swap_exact_in_base"]
  let site := Site.mk (["dlmm.dlmm_pool.move_asset_if_needed#" ++ toString i,
    "dlmm.dlmm_pool.swap_direction#0"] ++ stack) 0 .transfer
  (AssetBinding.bind all site).map fun b => AssetOperands.rootAuthority b slot

/-- A direct pool swap forwards the outer authority down two edges.
    A router invocation reaches the same pool sites under a new context. -/
theorem nested :
    swapSlot false 0 "source" = some true ∧ swapSlot false 1 "destination" = some true ∧
    swapSlot true 0 "source" = some false ∧ swapSlot true 1 "destination" = some false := by
  decide +kernel

end SoraSwap.AssetAlignmentExamples
