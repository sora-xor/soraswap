/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeBatch
import NativeScale

/-!
Cross-check an independently supplied route and message registry against
both sides of a retirement. Resolve a local XOR vault to the full native
asset key. A route escrow address alone does not identify a balance.

SCCP fixes one asset per network, and it need not be XOR. The registry
lists the networks it covers and the catalog refuses any that pays another
coin. `pays` recovers the same equality from an accepted mandate. That the
registry's XOR is the chain's real XOR definition is an input.
-/
namespace SoraSwap.NativeBridgeLink
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation Evidence)
open BridgeRetirement (Book Item Permit Retired)
open BridgeClaims (units)
open NativeScale (Layout)
set_option Elab.async false

structure Registry (n : Nat) where
  localRoutes : Settlement.Registry n
  layout : Layout n
  xor : SoraSwap.Ledger.Asset
  keys : List Nat
  networks : List Nat
  route : Nat → Nat → Option Nat
  message : Nat → Option Nat

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w v : World (State P)} {s t : Book n} {m : Mandate n} {o : Observation P n}
  {k : Nat} {a : AssetKey}

def vault (b : Registry n) (k : Nat) :=
  b.layout.key b.xor (b.localRoutes.vault k)

/-- `asset` is the coin that each SCCP network pays. Listing at least one
network keeps this comparison meaningful when there are no mandates. -/
def catalog (b : Registry n) (asset : Nat → AssetDefId) :=
  decide ((b.networks ≠ [] ∧ ∀ i ∈ b.networks, asset i = b.layout.id b.xor) ∧ b.keys.Nodup) &&
    b.keys.all fun k => decide (b.localRoutes.asset k = b.xor ∧
      b.localRoutes.homeDomain k = 0 ∧ (vault b k).scope = .global)

def link (b : Registry n) (asset : Nat → AssetDefId) (m : Mandate n) :=
  let p := m.permit
  decide (p.key ∈ b.keys ∧ m.network ∈ b.networks ∧
    b.route p.payout.network p.payout.revision = some p.route ∧
    b.message p.payout.burn = some p.message ∧
    vault b p.key = ⟨m.escrow,asset m.network,.global⟩)

theorem catalog_iff {asset : Nat → AssetDefId} :
    catalog b asset = true ↔
      (b.networks ≠ [] ∧ ∀ i ∈ b.networks, asset i = b.layout.id b.xor) ∧ b.keys.Nodup ∧
      ∀ k ∈ b.keys, b.localRoutes.asset k = b.xor ∧ b.localRoutes.homeDomain k = 0 ∧
        (vault b k).scope = .global := by
  simp only [catalog,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact and_assoc

theorem link_iff {asset : Nat → AssetDefId} :
    link b asset m = true ↔ m.permit.key ∈ b.keys ∧ m.network ∈ b.networks ∧
      b.route m.permit.payout.network m.permit.payout.revision = some m.permit.route ∧
      b.message m.permit.payout.burn = some m.permit.message ∧
      vault b m.permit.key = ⟨m.escrow,asset m.network,.global⟩ :=
  decide_eq_true_iff

/-- An accepted mandate's route pays the registry's XOR. A KUSD route, for
example, cannot pass, since the full vault key includes the asset. -/
theorem pays {asset : Nat → AssetDefId} (one : link b asset m = true) :
    asset m.network = b.layout.id b.xor := by
  rw [← b.layout.definition b.xor (b.localRoutes.vault m.permit.key)]
  exact (congrArg AssetKey.definition (link_iff.mp one).2.2.2.2).symm

structure Bound (b : Registry n) (e : Env P) (m : Mandate n) (o : Observation P n) : Prop where
  tracked : m.permit.key ∈ b.keys
  route : b.route o.item.paid.network o.item.paid.revision = some o.item.call.route
  message : b.message o.item.paid.burn = some o.item.call.id
  coin : b.layout.id (b.localRoutes.asset m.permit.key) = e.asset m.network
  account : b.layout.key b.xor m.permit.vault = ⟨m.escrow,e.asset m.network,.global⟩
  direction : o.item.call.direction = .receive o.item.controls.proofAuthority m.permit.vault
  escrow : ∃ r, o.prior.fam.routes.get o.item.paid.network = some r ∧
    vault b m.permit.key = escrowKey e o.item.paid.network r
  noSecond : Settlement.operation b.localRoutes o.item.call = none
  loss : o.later.ledger.amount (vault b m.permit.key) + o.item.call.amount =
    o.prior.ledger.amount (vault b m.permit.key)
  positive : 0 < o.item.call.amount

theorem bound (matchKey : link b e.asset m = true)
    (payment : Evidence e b.localRoutes b.xor v m o) : Bound b e m o := by
  obtain ⟨tracked,_,route,message,account⟩ := link_iff.mp matchKey
  obtain ⟨same,positive,id,path,_,asset,_,owner,amount,direction⟩ :=
    BridgeRetirement.assigned_iff.mp payment.localCall
  obtain ⟨r,_,read,_,who,_,_⟩ := payment.backing
  refine ⟨tracked,by rwa [← same,← path],by rwa [← same,← id],?_,?_,?_,?_,
    payment.only,?_,amount.symm ▸ (BridgeClaims.positive _).mpr positive⟩
  · rw [asset]
    exact (pays matchKey).symm
  · rw [owner]
    exact account
  · rw [← payment.approved]
    exact direction
  · exact ⟨r,same ▸ read,by rw [account,escrowKey,who,Mandate.network,same]⟩
  · rw [account,amount,← same]
    exact payment.escrow

theorem excludes_other {asset : Nat → AssetDefId} (different : vault b m.permit.key ≠
    ⟨m.escrow,asset m.network,.global⟩) : link b asset m = false := by
  exact Bool.eq_false_iff.mpr fun pass => different (link_iff.mp pass).2.2.2.2

theorem shared {other : Mandate n} {asset : Nat → AssetDefId} (one : link b asset m = true)
    (two : link b asset other = true) :
    m.escrow = other.escrow ↔
      b.localRoutes.vault m.permit.key = b.localRoutes.vault other.permit.key := by
  have left := (link_iff.mp one).2.2.2.2
  have right := (link_iff.mp two).2.2.2.2
  rw [pays one] at left
  rw [pays two] at right
  have eq : vault b m.permit.key = vault b other.permit.key ↔ m.escrow = other.escrow := by
    rw [left,right]
    simp
  rw [← eq,vault,vault,b.layout.sameKey]
  simp

/-- The application ledger in a retirement has no local payment.
    It cannot serve unchanged as a snapshot of both native worlds. -/
theorem stale (paired : Bound b e m o)
    (note : Retired b.localRoutes b.xor s t m.permit o.item)
    (before : NativeScale.Matches b.layout s.cash.ledger o.prior.ledger) :
    ¬ NativeScale.Matches b.layout t.cash.ledger o.later.ledger := by
  intro after
  have a := before.balances b.xor (b.localRoutes.vault m.permit.key)
  have z := after.balances b.xor (b.localRoutes.vault m.permit.key)
  rw [note.balances] at z
  have loss := paired.loss
  have pos := paired.positive
  unfold vault at loss
  omega

end SoraSwap.NativeBridgeLink

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeLink.catalog_iff,
      `SoraSwap.NativeBridgeLink.link_iff,
      `SoraSwap.NativeBridgeLink.pays,
      `SoraSwap.NativeBridgeLink.bound,
      `SoraSwap.NativeBridgeLink.excludes_other,
      `SoraSwap.NativeBridgeLink.shared,
      `SoraSwap.NativeBridgeLink.stale] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

