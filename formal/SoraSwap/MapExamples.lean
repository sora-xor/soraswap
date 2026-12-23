/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MapRead
import SoraSwap.AssetPermitExamples

/-! Kernel checks of source selectors and typed map lookup. The fixtures supply
    synthetic observations and make no assertion about branch feasibility. -/
namespace SoraSwap.MapExamples
open AssetIntent (Ticket)
open AssetValues (Value)
open AssetPermitExamples (approve)

theorem unambiguous :
    (AssetMaps.all.map fun r => (r.root,r.writer,r.expression)).Nodup := by
  decide +kernel

def entries : String → String → Value → Option (Option Value)
  | "vaults.manager", "RequestVault", .name "first" => some (some (.name "pool"))
  | "vaults.manager", "RequestVault", .name "pool" => some none
  | "vaults.manager", "RequestVault", .name "bad" => some (some (.account "pool"))
  | "vaults.manager", "VaultCustodyAccount", .name "pool" => some (some (.account "vault"))
  | "vaults.manager", "VaultUnderlyingAsset", .name "pool" => some (some (.asset "base"))
  | "launchpad.sale_factory", "AllocationSale", .name "a" => some (some (.name "s"))
  | "launchpad.sale_factory", "AllocationSale", .name "b" => some none
  | "launchpad.sale_factory", "SaleAsset", .name "s"
  | "launchpad.sale_factory", "SaleAsset", .name "missing"
  | "launchpad.sale_factory", "PaymentAsset", .name "missing" => some none
  | "launchpad.sale_factory", "PaymentAsset", .name "s" => some (some (.asset "quote"))
  | "bridge.sccp_bridge", "RouteVaultAccount", .name "absent" => some none
  | "bridge.sccp_bridge", "RouteVaultAccount", .name "wrong" => some (some (.asset "base"))
  | "bridge.sccp_bridge", "RouteVaultAccount", .name "known" => some (some (.account "vault"))
  | "bridge.sccp_bridge", "RouteVaultAccount", .name "unresolved" => some (some (.account "other"))
  | "escrow.conditional_escrow", "EscrowAsset", .name "event" => some (some (.asset "share"))
  | "escrow.conditional_escrow", "EscrowTaker", .name "event" => some none
  | "perps.perps_engine", "PerpsPositionOwner", .integer 17 => some (some (.account "treasury"))
  | "perps.perps_engine", "PerpsPositionOwner", .integer 19 => some (some (.account "vault"))
  | _, _, _ => none

def observations (t : Ticket) (address label : String) (i : Nat) : Option Value :=
  match t.method,address,label,i with
  | "native_by_call_settle","escrow.conditional_escrow","trigger.escrow_id",0 => some (.name "event")
  | "run_liquidation_pass","perps.perps_engine","scan.position_id",1 => some (.integer 17)
  | "run_liquidation_pass","perps.perps_engine","scan.position_id",2 => some (.integer 19)
  | "run_liquidation_pass","perps.perps_engine","scan.position_id",3 => some (.name "17")
  | _,_,_,_ => none

def resolver : AssetInstruction.Resolution 3 :=
  let db := AssetPermitExamples.resolve
  { db with
    asset := fun s => if s = "62Fk4FPcMuLvW5QjDGNF2a4jAmjM" then some 40 else db.asset s
    storage := { db.storage with
      accountAt := fun addr field =>
        if addr = "bridge.sccp_bridge" ∧ field = "TreasuryAccount" then some 2 else none
      mapAt := entries
      observed := observations } }

def atSite (t : Ticket) (stack : List String) (slot : String) (i : Nat) :=
  (AssetBinding.bind AssetBindings.all ⟨stack ++ [t.root],0,.transfer⟩).bind
    fun b => MapRead.value resolver t b slot i

def claim (request slot : String) :=
  let t := (approve "vaults.manager" "claim_redeem" [⟨"request_id",.name⟩]
    [("request_id",request)] []).ticket
  atSite t [] slot 0

theorem indirect :
    claim "first" "source" = some (some (.inl 1)) ∧
    claim "first" "asset_definition" = some (some (.inr 10)) ∧
    claim "pool" "source" = some (some (.inl 1)) ∧
    claim "bad" "source" = some none ∧ claim "unknown" "source" = some none ∧
    claim "first" "destination" = none := by
  decide +kernel

def allocation (id : String) :=
  let t := (approve "launchpad.sale_factory" "claim_allocation" [⟨"allocation",.name⟩]
    [("allocation",id)] []).ticket
  atSite t ["launchpad.sale_factory.move_asset_if_needed#0"] "asset_definition" 0

theorem alternate :
    allocation "a" = some (some (.inr 11)) ∧ allocation "b" = some (some (.inr 40)) ∧
    allocation "c" = some none := by
  decide +kernel

def vault (route : String) :=
  let t := (approve "bridge.sccp_bridge" "lock_to_remote"
    [⟨"route",.name⟩,⟨"transfer",.name⟩,⟨"recipient",.name⟩,⟨"amount",.quantity⟩]
    [("route",route),("transfer","tx"),("recipient","remote"),("amount","1")] []).ticket
  atSite t ["bridge.sccp_bridge.move_asset_if_needed#0","bridge.sccp_bridge.spend_outbound#0"]
    "destination" 0

theorem absence :
    vault "absent" = some (some (.inl 2)) ∧ vault "known" = some (some (.inl 1)) ∧
    vault "wrong" = some none ∧ vault "unresolved" = some none ∧ vault "unknown" = some none := by
  decide +kernel

def escrow (slot : String) (i : Nat) :=
  let t := (approve "escrow.conditional_escrow" "native_by_call_settle" [] [] []).ticket
  atSite t ["escrow.conditional_escrow.move_asset_if_needed#0",
    "escrow.conditional_escrow.accept_impl#0"] slot i

def keeper (i : Nat) :=
  let t := (approve "perps.perps_engine" "run_liquidation_pass"
    [⟨"market_id",.integer⟩,⟨"max_positions",.integer⟩]
    [("market_id","5"),("max_positions","4")] []).ticket
  atSite t ["perps.perps_engine.move_asset_if_needed#0","perps.perps_engine.settle_collateral#1",
    "perps.perps_engine.liquidate_position#0","perps.perps_engine.process_liquidation_candidate#0"]
    "destination" i

theorem observed :
    escrow "destination" 0 = some (some (.inl 0)) ∧
    escrow "asset_definition" 0 = some (some (.inr 30)) ∧ escrow "destination" 1 = some none ∧
    keeper 0 = some none ∧ keeper 1 = some (some (.inl 2)) ∧
    keeper 2 = some (some (.inl 1)) ∧ keeper 3 = some none := by
  decide +kernel

end SoraSwap.MapExamples
