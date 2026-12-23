/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeHelper
import SoraSwap.Ledger

/-!
The private transfer helpers in the reviewed write catalogue. Sending means
the helper invokes the ledger. Ledger admission remains a separate decision.
-/
namespace SoraSwap.CodeMoveSpec

inductive Kind where
  | auction | bridge | cover | pool | hooks | escrow | farm | intents
  | seed | sale | margin | operators | options | perps | referral
  deriving DecidableEq, Repr

def kinds : List Kind :=
  [.auction, .bridge, .cover, .pool, .hooks, .escrow, .farm, .intents,
   .seed, .sale, .margin, .operators, .options, .perps, .referral]

def Kind.name : Kind → String
  | .auction => "batch_amm.epoch_auction.move_asset_if_needed"
  | .bridge => "bridge.sccp_bridge.move_asset_if_needed"
  | .cover => "cover.policy_manager.move_asset"
  | .pool => "dlmm.dlmm_pool.move_asset_if_needed"
  | .hooks => "dlmm_hooks.hook_manager.move_asset_if_needed"
  | .escrow => "escrow.conditional_escrow.move_asset_if_needed"
  | .farm => "farms.farm.move_asset_if_needed"
  | .intents => "intents.settlement_router.move_asset"
  | .seed => "launchpad.liquidity_executor.move_seed"
  | .sale => "launchpad.sale_factory.move_asset_if_needed"
  | .margin => "margin.portfolio_margin.move_market_collateral"
  | .operators => "operators.registry.move_asset"
  | .options => "options.factory.move_settlement_asset"
  | .perps => "perps.perps_engine.move_asset_if_needed"
  | .referral => "referral.registry.move_asset_if_needed"

/-- Codes are local to the helper's contract. The seed helper never rejects. -/
def Kind.error : Kind → Nat
  | .auction => 36
  | .bridge => 28
  | .cover => 42
  | .pool => 44
  | .hooks => 30
  | .escrow => 15
  | .farm => 10
  | .intents => 16
  | .seed => 0
  | .sale => 44
  | .margin => 15
  | .operators => 19
  | .options => 42
  | .perps => 1627965731
  | .referral => 14

inductive Outcome where
  | send | skip | reject (id : Nat)
  deriving DecidableEq, Repr

structure Flags where
  positive : Bool
  different : Bool
  asset : Bool
  vault : Bool
  fetched : Bool
  converted : Bool
  deriving DecidableEq, Repr

def expected (k : Kind) (c : Flags) : Outcome :=
  match k with
  | .cover | .operators => if c.different then .send else .reject k.error
  | .margin => if c.asset && c.vault && c.fetched then .send else .reject k.error
  | .seed => if c.positive && c.different then .send else .skip
  | .perps => if c.positive && c.different then
      if c.converted then .send else .reject k.error
    else .skip
  | _ => if c.positive then
      if c.different then .send else .reject k.error
    else .skip

def Kind.params : Kind → List String
  | .cover | .options => ["source","destination","amount"]
  | .margin => ["market_id","source","destination","amount"]
  | .perps => ["from","to","asset","amount"]
  | _ => ["source","destination","asset","amount"]

def Kind.terms : Kind → List String
  | .cover => ["source","destination","CoverSettlementAsset","amount"]
  | .options => ["source","destination","OptFactorySettlementAsset","amount"]
  | .margin => ["source","destination","collateral_asset","amount"]
  | .perps => ["from","to","asset","checked_quantity(amount)"]
  | _ => ["source","destination","asset","amount"]

theorem complete (k : Kind) : k ∈ kinds := by cases k <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem catalog :
    (CodeCatalog.book.filter CodeHelper.helper).map
      (fun c => (c.name, CodeHelper.params c, c.terms)) =
      kinds.map (fun k => (k.name, k.params, k.terms)) ∧
    (kinds.map Kind.name).Nodup := by decide +kernel

open Ledger (Asset Op)

/-- Immutable observations for a transaction. The two contains checks and
the subsequent map read are separate to include a failed fetch. -/
structure Host where
  cover : Asset
  options : Asset
  asset : String → Bool
  vault : String → Bool
  market : String → Option Asset
  convert : Int → Option Nat

/-- Successful conversion of positive whole units to the ledger's fixed scale.
The host may refuse a conversion, for instance on a range error. -/
def Host.Sound (h : Host) : Prop :=
  ∀ z q, 0 < z → h.convert z = some q → q = z.toNat * 10^28

/-- The argument record projects the fields in `Kind.params`. Perps uses
`whole` for amount, all other helpers take `quantity` in units of 10⁻²⁸.
Only margin receives the market key. -/
structure Call (n : Nat) where
  kind : Kind
  source : Fin n
  destination : Fin n
  asset : Asset
  quantity : Nat
  market : String
  whole : Int
  deriving DecidableEq, Repr

variable {n : Nat}

def flags (h : Host) (c : Call n) : Flags where
  positive := if c.kind = .perps then decide (0 < c.whole) else decide (0 < c.quantity)
  different := decide (c.source ≠ c.destination)
  asset := h.asset c.market
  vault := h.vault c.market
  fetched := (h.market c.market).isSome
  converted := (h.convert c.whole).isSome

def outcome (h : Host) (c : Call n) := expected c.kind (flags h c)

/-- Total projections for the send branch. The two getD defaults are
unreachable there by `margin_send` and `perps_send`. -/
def selected (h : Host) (c : Call n) : Asset :=
  match c.kind with
  | .cover => h.cover
  | .options => h.options
  | .margin => (h.market c.market).getD 0
  | _ => c.asset

def amount (h : Host) (c : Call n) : Nat :=
  if c.kind = .perps then (h.convert c.whole).getD 0 else c.quantity

def op (h : Host) (c : Call n) : Op n :=
  ⟨selected h c, .transfer c.source c.destination (amount h c)⟩

variable {h : Host} {c : Call n}

private theorem branch (p : Prop) [Decidable p] (a b z : Outcome) :
    (if p then a else b) = z ↔ p ∧ a = z ∨ ¬ p ∧ b = z := by
  by_cases yes : p <;> simp [yes]

theorem send_iff : outcome h c = .send ↔
    match c.kind with
    | .cover | .operators => c.source ≠ c.destination
    | .margin => h.asset c.market = true ∧ h.vault c.market = true ∧
        (h.market c.market).isSome = true
    | .perps => 0 < c.whole ∧ c.source ≠ c.destination ∧ (h.convert c.whole).isSome = true
    | _ => 0 < c.quantity ∧ c.source ≠ c.destination := by
  cases e : c.kind <;> simp [outcome, expected, flags, e, branch, and_assoc,
    Option.isSome_iff_ne_none]

theorem skip_iff : outcome h c = .skip ↔
    match c.kind with
    | .cover | .operators | .margin => False
    | .perps => c.whole ≤ 0 ∨ c.source = c.destination
    | .seed => c.quantity = 0 ∨ c.source = c.destination
    | _ => c.quantity = 0 := by
  cases e : c.kind <;> simp [outcome, expected, flags, e, branch, Nat.pos_iff_ne_zero]
  all_goals by_cases eq : c.source = c.destination <;> simp [eq]

theorem reject_iff {id : Nat} : outcome h c = .reject id ↔
    c.kind.error = id ∧ match c.kind with
    | .seed => False
    | .cover | .operators => c.source = c.destination
    | .margin => ¬(h.asset c.market = true ∧ h.vault c.market = true ∧
        (h.market c.market).isSome = true)
    | .perps => 0 < c.whole ∧ c.source ≠ c.destination ∧ (h.convert c.whole).isSome = false
    | _ => 0 < c.quantity ∧ c.source = c.destination := by
  cases e : c.kind <;> simp [outcome, expected, flags, e, branch, Option.isSome_iff_ne_none,
    and_assoc, and_left_comm, and_comm]

theorem margin_send (k : c.kind = .margin) (yes : outcome h c = .send) :
    h.asset c.market = true ∧ h.vault c.market = true ∧
    h.market c.market = some (selected h c) ∧
    op h c = ⟨selected h c, .transfer c.source c.destination c.quantity⟩ := by
  rw [send_iff, k] at yes
  refine ⟨yes.1, yes.2.1, ?_, by simp [op, amount, k]⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp yes.2.2
  simp [selected, k, ha]

theorem perps_send (k : c.kind = .perps) (yes : outcome h c = .send) :
    0 < c.whole ∧ c.source ≠ c.destination ∧ h.convert c.whole = some (amount h c) ∧
    op h c = ⟨c.asset, .transfer c.source c.destination (amount h c)⟩ := by
  rw [send_iff, k] at yes
  refine ⟨yes.1, yes.2.1, ?_, by simp [op, selected, k]⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp yes.2.2
  simp [amount, k, hq]

theorem scaled (sound : h.Sound) (k : c.kind = .perps) (yes : outcome h c = .send) :
    op h c = ⟨c.asset, .transfer c.source c.destination (c.whole.toNat * 10^28)⟩ := by
  obtain ⟨pos, _, converted, eq⟩ := perps_send k yes
  rw [eq, sound _ _ pos converted]

end SoraSwap.CodeMoveSpec
