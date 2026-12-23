/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeBatch
import NativeScale

/-!
Cross-check an independently supplied route and message registry against
both sides of a retirement. Resolve a local XOR vault to the full native
asset key. A route escrow address alone does not identify a balance.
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
  route : Nat → Nat → Option Nat
  message : Nat → Option Nat

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {w v : World (State P)} {s t : Book n} {m : Mandate n} {o : Observation P n}
  {k : Nat} {a : AssetKey}

def vault (b : Registry n) (k : Nat) :=
  b.layout.key b.xor (b.localRoutes.vault k)

def catalog (b : Registry n) (coin : AssetDefId) :=
  decide (b.layout.id b.xor = coin ∧ b.keys.Nodup) &&
    b.keys.all fun k => decide (b.localRoutes.asset k = b.xor ∧
      b.localRoutes.homeDomain k = 0 ∧ (vault b k).scope = .global)

def link (b : Registry n) (coin : AssetDefId) (m : Mandate n) :=
  let p := m.permit
  decide (p.key ∈ b.keys ∧ b.route p.payout.network p.payout.revision = some p.route ∧
    b.message p.payout.burn = some p.message ∧
    vault b p.key = ⟨m.escrow,coin,.global⟩)

theorem catalog_iff {coin : AssetDefId} :
    catalog b coin = true ↔ b.layout.id b.xor = coin ∧ b.keys.Nodup ∧
      ∀ k ∈ b.keys, b.localRoutes.asset k = b.xor ∧ b.localRoutes.homeDomain k = 0 ∧
        (vault b k).scope = .global := by
  simp only [catalog,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]

theorem link_iff {coin : AssetDefId} :
    link b coin m = true ↔ m.permit.key ∈ b.keys ∧
      b.route m.permit.payout.network m.permit.payout.revision = some m.permit.route ∧
      b.message m.permit.payout.burn = some m.permit.message ∧
      vault b m.permit.key = ⟨m.escrow,coin,.global⟩ := by
  simp [link]

structure Bound (b : Registry n) (e : Env P) (m : Mandate n) (o : Observation P n) : Prop where
  tracked : m.permit.key ∈ b.keys
  route : b.route o.item.paid.network o.item.paid.revision = some o.item.call.route
  message : b.message o.item.paid.burn = some o.item.call.id
  coin : b.layout.id (b.localRoutes.asset m.permit.key) = e.xor
  account : b.layout.key b.xor m.permit.vault = ⟨m.escrow,e.xor,.global⟩
  direction : o.item.call.direction = .receive o.item.controls.proofAuthority m.permit.vault
  escrow : ∃ r, o.prior.fam.routes.get o.item.paid.network = some r ∧
    vault b m.permit.key = escrowKey e r
  noSecond : Settlement.operation b.localRoutes o.item.call = none
  loss : o.later.ledger.amount (vault b m.permit.key) + o.item.call.amount =
    o.prior.ledger.amount (vault b m.permit.key)
  positive : 0 < o.item.call.amount

theorem bound (matchKey : link b e.xor m = true)
    (payment : Evidence e b.localRoutes b.xor v m o) : Bound b e m o := by
  obtain ⟨tracked,route,message,account⟩ := link_iff.mp matchKey
  obtain ⟨same,positive,id,path,_,asset,_,owner,amount,direction⟩ :=
    BridgeRetirement.assigned_iff.mp payment.localCall
  obtain ⟨r,_,read,_,who,_,_⟩ := payment.backing
  refine ⟨tracked,by rwa [← same,← path],by rwa [← same,← id],?_,?_,?_,?_,
    payment.only,?_,amount.symm ▸ (BridgeClaims.positive _).mpr positive⟩
  · rw [asset,← b.layout.definition b.xor (b.localRoutes.vault m.permit.key)]
    exact congrArg AssetKey.definition account
  · rw [owner]
    exact account
  · rw [← payment.approved]
    exact direction
  · exact ⟨r,same ▸ read,by rw [account,escrowKey,who]⟩
  · rw [account,amount,← same]
    exact payment.escrow

theorem excludes_other {coin : AssetDefId} (different : vault b m.permit.key ≠
    ⟨m.escrow,coin,.global⟩) : link b coin m = false := by
  exact Bool.eq_false_iff.mpr fun pass => different (link_iff.mp pass).2.2.2

theorem shared {other : Mandate n} {coin : AssetDefId} (one : link b coin m = true)
    (two : link b coin other = true) :
    m.escrow = other.escrow ↔
      b.localRoutes.vault m.permit.key = b.localRoutes.vault other.permit.key := by
  have left := (link_iff.mp one).2.2.2
  have right := (link_iff.mp two).2.2.2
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
      `SoraSwap.NativeBridgeLink.bound,
      `SoraSwap.NativeBridgeLink.excludes_other,
      `SoraSwap.NativeBridgeLink.shared,
      `SoraSwap.NativeBridgeLink.stale] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

