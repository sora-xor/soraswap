/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetBindings
import SoraSwap.CodePrincipal

/-!
The reviewed function, write ordinal, raw word PC and incoming operands
for this build. Expressions come from the checked Kotodama projection.
Locations are relative to the start of selection, before publication.
-/
namespace SoraSwap.CodeCatalog
open AssetAccess (Op)
open AssetBinding (Write)

inductive Place where
  | reg (index : Nat)
  | stack (offset : Nat)
  | load (base offset : Nat)
  | dereference (slot offset : Nat)
  | state (key schema : Nat)
  | authority
  | subject
  deriving DecidableEq

structure Card where
  owner : String
  method : String
  ordinal : Nat
  pc : Nat
  op : Op
  count : Nat
  args : List (String × Place)
  deriving DecidableEq

def Card.name (c : Card) := c.owner ++ "." ++ c.method
def Card.site (c : Card) := (c.owner,c.pc,CodePolicy.number c.op)
def Card.address (c : Card) := (c.owner,c.pc)
def Card.key (c : Card) := (c.name,c.ordinal)

def Card.terms (c : Card) :=
  match c.op, c.args.map Prod.fst with
  | .register, [a,d] => [a,"\"SALE\"","NumericSpec::fractional(28)","Mintable::Once",d]
  | _, names => names

def Card.write (c : Card) : Write :=
  ⟨c.op,(AssetBinding.schema c.op).zip c.terms⟩

def Card.source (c : Card) := (c.name,c.ordinal,c.write)

def book : List Card := [
  ⟨"batch_amm.epoch_auction","move_asset_if_needed",0,2599,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"bridge.sccp_bridge","move_asset_if_needed",0,3263,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"bridge.sccp_bridge","settle_inbound",0,2013,.mint,3,
    [("recipient",.reg 9),("local_asset",.reg 6),("amount",.reg 8)]⟩,
  ⟨"bridge.sccp_bridge","spend_outbound",0,2694,.burn,4,
    [("sender",.stack 24),("local_asset",.reg 4),("amount",.reg 8)]⟩,
  ⟨"cover.policy_manager","move_asset",0,2055,.transfer,12,
    [("source",.reg 24),("destination",.reg 23),("CoverSettlementAsset",.state 46 47),("amount",.reg 9)]⟩,
  ⟨"dlmm.dlmm_pool","move_asset_if_needed",0,4820,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",0,1577,.transfer,18,
    [("trader",.reg 8),("RouterContractAccount",.state 16 1),("BaseAsset",.state 14 13),("amount_in",.reg 24)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",1,1634,.transfer,18,
    [("RouterContractAccount",.state 16 1),("trader",.reg 8),("QuoteAsset",.state 15 13),("amount_out",.reg 5)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",2,1684,.transfer,18,
    [("trader",.reg 8),("RouterContractAccount",.state 16 1),("QuoteAsset",.state 15 13),("amount_in",.reg 24)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",3,1741,.transfer,18,
    [("RouterContractAccount",.state 16 1),("trader",.reg 8),("BaseAsset",.state 14 13),("amount_out",.reg 5)]⟩,
  ⟨"dlmm_hooks.hook_manager","move_asset_if_needed",0,1828,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"escrow.conditional_escrow","move_asset_if_needed",0,1290,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"farms.farm","move_asset_if_needed",0,1656,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"intents.settlement_router","move_asset",0,1768,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"launchpad.liquidity_executor","move_seed",0,508,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"launchpad.sale_factory","create_token_sale",0,4562,.register,0,
    [("sale_asset",.reg 9),("owning_domain",.reg 23)]⟩,
  ⟨"launchpad.sale_factory","create_token_sale",1,4581,.mint,9,
    [("FactoryAccount",.state 32 33),("sale_asset",.reg 9),("initial_supply",.reg 6)]⟩,
  ⟨"launchpad.sale_factory","move_asset_if_needed",0,7753,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"margin.portfolio_margin","move_market_collateral",0,2182,.transfer,7,
    [("source",.reg 23),("destination",.reg 9),("collateral_asset",.load 20 8),("amount",.reg 8)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",0,270,.burn,10,
    [("user",.reg 23),("N3xAsset",.state 22 23),("n3x_amount",.stack 24)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",1,309,.transfer,18,
    [("VaultAccount",.state 9 10),("user",.reg 23),("UsdtAsset",.state 24 23),("usdt_out",.reg 9)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",2,348,.transfer,18,
    [("VaultAccount",.state 9 10),("user",.reg 23),("UsdcAsset",.state 25 23),("usdc_out",.reg 8)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",3,387,.transfer,18,
    [("VaultAccount",.state 9 10),("user",.reg 23),("KusdAsset",.state 26 23),("kusd_out",.reg 7)]⟩,
  ⟨"n3x.n3x_hub","claim_fees",0,711,.transfer,18,
    [("VaultAccount",.state 9 10),("recipient",.reg 24),("UsdtAsset",.state 24 23),("usdt_amount",.reg 23)]⟩,
  ⟨"n3x.n3x_hub","claim_fees",1,750,.transfer,18,
    [("VaultAccount",.state 9 10),("recipient",.reg 24),("UsdcAsset",.state 25 23),("usdc_amount",.reg 9)]⟩,
  ⟨"n3x.n3x_hub","claim_fees",2,789,.transfer,18,
    [("VaultAccount",.state 9 10),("recipient",.reg 24),("KusdAsset",.state 26 23),("kusd_amount",.reg 8)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",0,933,.transfer,18,
    [("user",.reg 8),("VaultAccount",.state 9 10),("UsdtAsset",.state 24 23),("usdt_in",.reg 24)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",1,972,.transfer,18,
    [("user",.reg 8),("VaultAccount",.state 9 10),("UsdcAsset",.state 25 23),("usdc_in",.reg 23)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",2,1011,.transfer,18,
    [("user",.reg 8),("VaultAccount",.state 9 10),("KusdAsset",.state 26 23),("kusd_in",.reg 9)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",3,1031,.mint,10,
    [("user",.reg 8),("N3xAsset",.state 22 23),("minted",.stack 24)]⟩,
  ⟨"operators.registry","move_asset",0,1363,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"options.factory","move_settlement_asset",0,5337,.transfer,12,
    [("source",.reg 24),("destination",.reg 23),("OptFactorySettlementAsset",.state 50 51),("amount",.reg 9)]⟩,
  ⟨"perps.perps_engine","move_asset_if_needed",0,9220,.transfer,6,
    [("from",.reg 24),("to",.reg 23),("asset",.reg 9),("checked_quantity(amount)",.reg 7)]⟩,
  ⟨"referral.registry","move_asset_if_needed",0,1703,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"rwa.market","cancel_redemption",0,370,.transfer,9,
    [("context::seiyaku_subject()",.subject),("owner",.reg 8),("share_asset",.stack 24),("shares",.reg 4)]⟩,
  ⟨"rwa.market","request_redemption",0,1586,.transfer,12,
    [("context::authority()",.authority),("context::seiyaku_subject()",.subject),("share_asset",.stack 48),("shares",.stack 32)]⟩,
  ⟨"rwa.market","settle_redemption",0,2633,.transfer,12,
    [("context::authority()",.authority),("owner",.stack 48),("nav_asset",.stack 56),("payout",.dereference 72 8)]⟩,
  ⟨"rwa.market","settle_redemption",1,2661,.transfer,12,
    [("context::seiyaku_subject()",.subject),("context::authority()",.authority),("share_asset",.stack 64),("shares",.stack 24)]⟩,
  ⟨"vaults.manager","claim_redeem",0,434,.transfer,10,
    [("custody_account",.load 3 8),("context::authority()",.authority),("underlying_asset",.reg 5),("shares",.stack 32)]⟩,
  ⟨"vaults.manager","deposit",0,951,.transfer,9,
    [("context::authority()",.authority),("custody_account",.reg 4),("underlying_asset",.reg 8),("amount",.stack 24)]⟩,
  ⟨"vaults.manager","deposit",1,967,.mint,6,
    [("context::authority()",.authority),("share_asset",.reg 6),("amount",.stack 24)]⟩,
  ⟨"vaults.manager","request_redeem",0,2419,.burn,6,
    [("context::authority()",.authority),("share_asset",.load 5 8),("shares",.reg 9)]⟩
]

def writes := AssetBindings.all.flatMap fun f =>
  f.writes.zipIdx.map fun pair => (f.name,pair.2,pair.1)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem correspondence : book.map Card.source = writes := by decide +kernel
theorem physical : (book.map Card.address).Nodup := by decide +kernel
theorem logical : (book.map Card.key).Nodup := by decide +kernel

theorem sizes : book.length = 42 ∧
    (book.map (fun c => c.args.length)).sum = 159 ∧
    (book.all fun c => c.terms.length == (AssetBinding.schema c.op).length) = true := by
  decide +kernel

theorem listed {name : String} {i : Nat} {w : Write} :
    (name,i,w) ∈ writes ↔ ∃ f ∈ AssetBindings.all, f.name = name ∧ f.writes[i]? = some w := by
  simp only [writes,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨f,mem,⟨a,j⟩,hit,rfl,rfl,rfl⟩
    exact ⟨f,mem,rfl,by simpa [List.mem_zipIdx_iff_getElem?] using hit⟩
  · rintro ⟨f,mem,rfl,hit⟩
    exact ⟨f,mem,(w,i),by simpa [List.mem_zipIdx_iff_getElem?] using hit,rfl,rfl,rfl⟩

theorem covers {name : String} {i : Nat} {w : Write} :
    (∃ f ∈ AssetBindings.all, f.name = name ∧ f.writes[i]? = some w) ↔
    ∃ c ∈ book, c.name = name ∧ c.ordinal = i ∧ c.write = w := by
  rw [← listed,← correspondence]
  simp [Card.source]

theorem source {c : Card} (mem : c ∈ book) :
    ∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write :=
  covers.mpr ⟨c,mem,rfl,rfl,rfl⟩

end SoraSwap.CodeCatalog
