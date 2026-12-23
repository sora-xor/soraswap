/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeReserve
import NativeEscrowGuards

/-! What a shared vault implies for an ordinary Kotodama payment.
Route membership is by account, regardless of balance partition.
A dedicated SCCP payout uses a separate program and world family. -/
namespace SoraSwap.NativeBridgeExclusion
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open Iroha.Isi.Asset.Numeric (W)
open NativeBridgeLink (Registry vault Bound)
open NativeBridgeBatch (Mandate Observation)
open NativeBridgeReserve (Receipt)
open BridgeRetirement (Book)
set_option Elab.async false

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P} {o : Observation P n}
    {m : Mandate n} {s t : Book n} {v : World (State P)} {w : W} {a : AccountId}

def accounts (g : State P) := g.routes.map fun pair => pair.2.escrow

/-- Membership agreement allows a projection with duplicates removed or
a different table iteration order. Authentic world conversion is external. -/
def Mirrors (g : State P) (w : W) :=
  ∀ id, id ∈ w.fam.custody.sccpRoutes ↔ id ∈ accounts g

def project (v : World (State P)) (family : Iroha.Isi.Asset.Numeric.State) : W :=
  ⟨v.ledger,v.authz,{family with custody := {family.custody with sccpRoutes := accounts v.fam}}⟩

theorem projected (v : World (State P)) (family : Iroha.Isi.Asset.Numeric.State) :
    Mirrors v.fam (project v family) ∧ (project v family).ledger = v.ledger ∧
      (project v family).authz = v.authz :=
  ⟨fun _ => Iff.rfl,rfl,rfl⟩

theorem listed {g : State P} {r : Route} {network : Nat} (same : Mirrors g w)
    (found : g.routes.get network = some r) :
    r.escrow ∈ w.fam.custody.sccpRoutes :=
  (same r.escrow).mpr (List.mem_map.mpr ⟨(network,r),get_mem found,rfl⟩)

theorem reserved (bound : Bound b e m o) (same : Mirrors o.prior.fam w) :
    (vault b m.permit.key).account ∈ w.fam.custody.sccpRoutes := by
  obtain ⟨r,read,eq⟩ := bound.escrow
  rw [eq]
  exact listed same read

/-- All ordinary handlers, including payments in another asset, must
refuse the listed account. No particular failure code is promised. -/
def Excluded (w : W) (a : AccountId) :=
  ∀ (actor : AccountId) (src : AssetKey) (dst : AccountId) (q : Nat),
    (src.account = a ∨ dst = a →
      ∃ err, (Iroha.Isi.Asset.Numeric.Transfer.exec actor src dst q).run w = .error err) ∧
    (src.account = a →
      (∃ err, (Iroha.Isi.Asset.Numeric.Mint.exec actor src q).run w = .error err) ∧
      (∃ err, (Iroha.Isi.Asset.Numeric.Burn.exec actor src q).run w = .error err))

private theorem error {r : Except Err (Unit × W)} (no : ∀ v, r ≠ .ok ((),v)) :
    ∃ err, r = .error err := by
  cases r with
  | error e => exact ⟨e,rfl⟩
  | ok pair =>
    obtain ⟨⟨⟩,v⟩ := pair
    exact False.elim (no v rfl)

theorem excluded (mem : a ∈ w.fam.custody.sccpRoutes) : Excluded w a := by
  intro actor src dst q
  constructor
  · intro hit
    apply error
    intro u ok
    have outside := NativeEscrowGuards.transfer ok
    rcases hit with same | same
    · exact outside.1 (same.symm ▸ mem)
    · exact outside.2 (same.symm ▸ mem)
  intro same
  exact ⟨error (fun _ ok => NativeEscrowGuards.mint ok (same.symm ▸ mem)),
    error (fun _ ok => NativeEscrowGuards.burn ok (same.symm ▸ mem))⟩

def Ordinary (layout : NativeScale.Layout n) (w : W) (op : SoraSwap.Ledger.Op n) :=
  match op.action with
  | .transfer i j q =>
    ∃ (actor : AccountId) (u : W), (Iroha.Isi.Asset.Numeric.Transfer.exec actor (layout.key op.asset i)
      (layout.key op.asset j).account q).run w = Except.ok ((),u)
  | _ => False

theorem home (c : Settlement.Registry n) (layout : NativeScale.Layout n) (x : Settlement.Call n)
    (localAsset : c.homeDomain (c.key x.route) = 0)
    (held : (layout.key (c.asset (c.key x.route)) (c.vault (c.key x.route))).account ∈
      w.fam.custody.sccpRoutes) :
    ∀ op, Settlement.operation c x = some op → ¬ Ordinary layout w op := by
  intro op chosen
  unfold Settlement.operation at chosen
  cases direction : x.direction <;> simp only [direction,localAsset,if_true] at chosen
  · cases chosen
    rintro ⟨_,_,ok⟩
    exact (NativeEscrowGuards.transfer ok).2 held
  · split at chosen
    · contradiction
    cases chosen
    rintro ⟨_,_,ok⟩
    exact (NativeEscrowGuards.transfer ok).1 held

theorem settlement (receipt : Receipt b e v s t m o) (same : Mirrors o.prior.fam w) :
    Excluded w (vault b m.permit.key).account ∧
    Settlement.operation b.localRoutes o.item.call = none ∧
    o.later.ledger.amount (vault b m.permit.key) < o.prior.ledger.amount (vault b m.permit.key) ∧
    ∀ (x : Settlement.Call n), b.localRoutes.key x.route = m.permit.key →
      ∀ op, Settlement.operation b.localRoutes x = some op → ¬ Ordinary b.layout w op := by
  have bound := receipt.binding
  have mem := reserved bound same
  have loss := bound.loss
  have pos := bound.positive
  have catalog := (NativeBridgeLink.catalog_iff.mp receipt.catalogued).2.2 _ bound.tracked
  refine ⟨excluded mem,bound.noSecond,by omega,?_⟩
  intro x key
  apply home
  · rw [key,catalog.2.1]
  · rw [key,catalog.1]
    exact mem

end SoraSwap.NativeBridgeExclusion

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeExclusion.projected,
      `SoraSwap.NativeBridgeExclusion.listed,
      `SoraSwap.NativeBridgeExclusion.reserved,
      `SoraSwap.NativeBridgeExclusion.excluded,
      `SoraSwap.NativeBridgeExclusion.home,
      `SoraSwap.NativeBridgeExclusion.settlement] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked NativeBridgeExclusion under the Iroha toolchain"
