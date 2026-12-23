/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCatalog

/-! Principal services in C10 code. Each PC is the word index of a syscall.
The preceding selection window ends at the start of publication. Registers
and stack offsets are relative to that window's incoming state. The method
and ordinal refer to the source write, including inlined bridge helpers. -/
namespace SoraSwap.CodeC10Catalog
open CodeCatalog (Card Place)
open AssetAccess (Op)
open AssetBinding (Write)

def book : List Card := [
  ⟨"batch_amm.epoch_auction","move_asset_if_needed",0,2895,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"bridge.sccp_bridge","move_asset_if_needed",0,3079,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"bridge.sccp_bridge","settle_inbound",0,1902,.mint,3,
    [("recipient",.reg 9),("local_asset",.reg 6),("amount",.reg 8)]⟩,
  ⟨"bridge.sccp_bridge","spend_outbound",0,2532,.burn,4,
    [("sender",.stack 24),("local_asset",.reg 4),("amount",.reg 8)]⟩,
  ⟨"cover.policy_manager","move_asset",0,2011,.transfer,12,
    [("source",.reg 24),("destination",.reg 23),("CoverSettlementAsset",.state 46 47),("amount",.reg 9)]⟩,
  ⟨"dlmm.dlmm_pool","move_asset_if_needed",0,4310,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",0,1520,.transfer,18,
    [("trader",.reg 8),("RouterContractAccount",.state 16 1),("BaseAsset",.state 14 13),("amount_in",.reg 24)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",1,1574,.transfer,18,
    [("RouterContractAccount",.state 16 1),("trader",.reg 8),("QuoteAsset",.state 15 13),("amount_out",.reg 5)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",2,1623,.transfer,18,
    [("trader",.reg 8),("RouterContractAccount",.state 16 1),("QuoteAsset",.state 15 13),("amount_in",.reg 24)]⟩,
  ⟨"dlmm.dlmm_router","route_swap_impl",3,1677,.transfer,18,
    [("RouterContractAccount",.state 16 1),("trader",.reg 8),("BaseAsset",.state 14 13),("amount_out",.reg 5)]⟩,
  ⟨"dlmm_hooks.hook_manager","move_asset_if_needed",0,1775,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"escrow.conditional_escrow","move_asset_if_needed",0,1238,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"farms.farm","move_asset_if_needed",0,1609,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"intents.settlement_router","move_asset",0,1618,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"launchpad.liquidity_executor","move_seed",0,501,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"launchpad.sale_factory","create_token_sale",0,4100,.register,0,
    [("sale_asset",.reg 9),("owning_domain",.reg 23)]⟩,
  ⟨"launchpad.sale_factory","create_token_sale",1,4119,.mint,9,
    [("FactoryAccount",.state 25 26),("sale_asset",.reg 9),("initial_supply",.reg 6)]⟩,
  ⟨"launchpad.sale_factory","move_asset_if_needed",0,7135,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"margin.portfolio_margin","move_market_collateral",0,2042,.transfer,7,
    [("source",.reg 23),("destination",.reg 9),("collateral_asset",.load 20 8),("amount",.reg 8)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",0,310,.burn,10,
    [("user",.reg 23),("N3xAsset",.state 17 18),("n3x_amount",.stack 24)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",1,348,.transfer,18,
    [("VaultAccount",.state 9 10),("user",.reg 23),("UsdtAsset",.state 19 18),("usdt_out",.reg 9)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",2,386,.transfer,18,
    [("VaultAccount",.state 9 10),("user",.reg 23),("UsdcAsset",.state 20 18),("usdc_out",.reg 8)]⟩,
  ⟨"n3x.n3x_hub","burn_and_redeem",3,424,.transfer,18,
    [("VaultAccount",.state 9 10),("user",.reg 23),("KusdAsset",.state 21 18),("kusd_out",.reg 7)]⟩,
  ⟨"n3x.n3x_hub","claim_fees",0,746,.transfer,18,
    [("VaultAccount",.state 9 10),("recipient",.reg 24),("UsdtAsset",.state 19 18),("usdt_amount",.reg 23)]⟩,
  ⟨"n3x.n3x_hub","claim_fees",1,784,.transfer,18,
    [("VaultAccount",.state 9 10),("recipient",.reg 24),("UsdcAsset",.state 20 18),("usdc_amount",.reg 9)]⟩,
  ⟨"n3x.n3x_hub","claim_fees",2,822,.transfer,18,
    [("VaultAccount",.state 9 10),("recipient",.reg 24),("KusdAsset",.state 21 18),("kusd_amount",.reg 8)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",0,967,.transfer,18,
    [("user",.reg 8),("VaultAccount",.state 9 10),("UsdtAsset",.state 19 18),("usdt_in",.reg 24)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",1,1005,.transfer,18,
    [("user",.reg 8),("VaultAccount",.state 9 10),("UsdcAsset",.state 20 18),("usdc_in",.reg 23)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",2,1043,.transfer,18,
    [("user",.reg 8),("VaultAccount",.state 9 10),("KusdAsset",.state 21 18),("kusd_in",.reg 9)]⟩,
  ⟨"n3x.n3x_hub","deposit_and_mint",3,1063,.mint,10,
    [("user",.reg 8),("N3xAsset",.state 17 18),("minted",.stack 24)]⟩,
  ⟨"operators.registry","move_asset",0,1322,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"options.factory","move_settlement_asset",0,4941,.transfer,12,
    [("source",.reg 24),("destination",.reg 23),("OptFactorySettlementAsset",.state 40 41),("amount",.reg 9)]⟩,
  ⟨"perps.perps_engine","move_asset_if_needed",0,8812,.transfer,6,
    [("from",.reg 24),("to",.reg 23),("asset",.reg 9),("checked_quantity(amount)",.reg 7)]⟩,
  ⟨"referral.registry","move_asset_if_needed",0,1626,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩,
  ⟨"rwa.market","cancel_redemption",0,347,.transfer,9,
    [("context::seiyaku_subject()",.subject),("owner",.reg 8),("share_asset",.stack 24),("shares",.reg 4)]⟩,
  ⟨"rwa.market","request_redemption",0,1510,.transfer,12,
    [("context::authority()",.authority),("context::seiyaku_subject()",.subject),("share_asset",.stack 56),("shares",.stack 32)]⟩,
  ⟨"rwa.market","settle_redemption",0,2420,.transfer,12,
    [("context::authority()",.authority),("owner",.stack 48),("nav_asset",.stack 56),("payout",.dereference 72 8)]⟩,
  ⟨"rwa.market","settle_redemption",1,2448,.transfer,12,
    [("context::seiyaku_subject()",.subject),("context::authority()",.authority),("share_asset",.stack 64),("shares",.stack 24)]⟩,
  ⟨"vaults.manager","claim_redeem",0,390,.transfer,10,
    [("custody_account",.load 3 8),("context::authority()",.authority),("underlying_asset",.reg 5),("shares",.stack 32)]⟩,
  ⟨"vaults.manager","deposit",0,943,.transfer,9,
    [("context::authority()",.authority),("custody_account",.reg 4),("underlying_asset",.reg 8),("amount",.stack 32)]⟩,
  ⟨"vaults.manager","deposit",1,959,.mint,6,
    [("context::authority()",.authority),("share_asset",.reg 6),("amount",.stack 32)]⟩,
  ⟨"vaults.manager","request_redeem",0,2383,.burn,6,
    [("context::authority()",.authority),("share_asset",.load 5 8),("shares",.reg 9)]⟩
]

def publication : Op → Nat
  | .transfer => 15
  | .mint | .burn => 9
  | .register => 13

def first (c : Card) := c.pc - publication c.op - c.count

/-- A service and the selection and publication preceding it occupy a
separate interval in their image. This property concerns addresses only. -/
def separate (a b : Card) :=
  a.owner ≠ b.owner ∨ a.pc < first b ∨ b.pc < first a

instance (a b : Card) : Decidable (separate a b) := by unfold separate; infer_instance

def count (p : Place → Bool) :=
  ((book.flatMap Card.args).filter fun a => p a.2).length

def byOp (cards : List Card) :=
  [Op.transfer,.mint,.burn,.register].map fun op => (cards.filter fun c => decide (c.op = op)).length

/-- State keys and schemas moved with the literal tables. Three stack slots
moved because their functions gained a check since the older image. The SALE
constant is part of publication, outside these inputs. -/
def relocate (owner method : String) : Place → Place
  | .stack n =>
    match owner,method,n with
    | "rwa.market","request_redemption",48 => .stack 56
    | "vaults.manager","deposit",24 => .stack 32
    | _,_,_ => .stack n
  | .state k s =>
    match owner,k,s with
    | "cover.policy_manager",46,47 => .state 46 47
    | "launchpad.sale_factory",32,33 => .state 25 26
    | "options.factory",50,51 => .state 40 41
    | "n3x.n3x_hub",22,23 => .state 17 18
    | "n3x.n3x_hub",24,23 => .state 19 18
    | "n3x.n3x_hub",25,23 => .state 20 18
    | "n3x.n3x_hub",26,23 => .state 21 18
    | _,_,_ => .state k s
  | p => p

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem sources : book.map Card.source = CodeCatalog.book.map Card.source := by decide +kernel
theorem correspondence : book.map Card.source = CodeCatalog.writes :=
  sources.trans CodeCatalog.correspondence
theorem physical : (book.map Card.address).Nodup := by decide +kernel
theorem logical : (book.map Card.key).Nodup := by decide +kernel
theorem sites : (book.map Card.site).Nodup := by decide +kernel
theorem distinct : book.Nodup := by decide +kernel

theorem placements :
    (book.map fun c => (c.count,c.args)) =
    (CodeCatalog.book.map fun c =>
      (c.count,c.args.map fun a => (a.1,relocate c.owner c.method a.2))) := by
  decide +kernel

theorem windows :
    (book.all fun c => decide (0 < first c ∧ first c + c.count + publication c.op = c.pc)) = true ∧
    book.Pairwise separate := by
  decide +kernel

theorem sizes : book.length = 42 ∧
    (book.map (fun c => c.args.length)).sum = 159 ∧
    (book.all fun c => c.terms.length == (AssetBinding.schema c.op).length) = true := by
  decide +kernel

/-- Source visibility is the visibility of the original function. Two
private bridge writes occur inside public entrypoints after inlining. -/
theorem scope :
    (book.map Card.owner).eraseDups.length = 19 ∧
    (book.map Card.name).eraseDups.length = 28 ∧
    byOp book = [34,4,3,1] ∧
    byOp (book.filter fun c => AssetBindings.privateWriters.contains c.name) = [19,1,1,0] ∧
    byOp (book.filter fun c => !AssetBindings.privateWriters.contains c.name) = [15,3,2,1] := by
  decide +kernel

theorem inventory :
    (book.map Card.count).sum = 449 ∧
    (book.map fun c => publication c.op).sum = 586 ∧
    (book.flatMap Card.terms).length = 162 ∧
    count (fun | .state .. => true | _ => false) = 31 ∧
    count (fun p => decide (p = .authority)) = 7 ∧
    count (fun p => decide (p = .subject)) = 3 ∧
    count (fun | .reg .. => true | _ => false) = 101 ∧
    count (fun | .stack .. => true | _ => false) = 13 ∧
    count (fun | .load .. => true | _ => false) = 3 ∧
    count (fun | .dereference .. => true | _ => false) = 1 := by
  decide +kernel

theorem covers {name : String} {i : Nat} {w : Write} :
    (∃ f ∈ AssetBindings.all, f.name = name ∧ f.writes[i]? = some w) ↔
    ∃ c ∈ book, c.name = name ∧ c.ordinal = i ∧ c.write = w := by
  rw [← CodeCatalog.listed,← correspondence]
  simp [Card.source]

theorem source {c : Card} (mem : c ∈ book) :
    ∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write :=
  covers.mpr ⟨c,mem,rfl,rfl,rfl⟩

private theorem uniqueAt {α : Type} {f : Card → α} {x y : Card} {xs : List Card}
    (nd : (xs.map f).Nodup) (a : x ∈ xs) (b : y ∈ xs) (same : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl | after
    · rcases List.mem_cons.mp b with rfl | later
      · rfl
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,later,same.symm⟩))
    · rcases List.mem_cons.mp b with rfl | later
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,after,same⟩))
      · exact ih nd.2 after later

theorem address {a b : Card} (ha : a ∈ book) (hb : b ∈ book)
    (eq : a.address = b.address) : a = b :=
  uniqueAt physical ha hb eq

theorem key {a b : Card} (ha : a ∈ book) (hb : b ∈ book) (eq : a.key = b.key) : a = b :=
  uniqueAt logical ha hb eq

end SoraSwap.CodeC10Catalog
