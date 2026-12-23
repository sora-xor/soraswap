/- SPDX-License-Identifier: Apache-2.0 -/
import NativeMintFrame

/-! The custody exclusions are tested on resolved keys. Transport them
to the requested accounts and the handler's entry world, even if
admission registered an account or charged a fee. -/
namespace SoraSwap.NativeEscrowGuards
open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric

variable {w u : W} {a t : AccountId} {s dst : AssetKey} {q : Nat}

private theorem done {α β : Type} (x : Except Err α) (f : α → Except Err β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ z, x = .ok z ∧ f z = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

private theorem absent {xs : List AccountId} {i : AccountId}
    (ok : check (!xs.contains i) = .ok ()) : i ∉ xs := by
  intro hit
  simp [check,hit] at ok

theorem movement {keys : AssetKey × AssetKey} (ok : checkMovement w s dst q = .ok keys) :
    s.account ∉ w.fam.custody.sccpRoutes ∧ dst.account ∉ w.fam.custody.sccpRoutes := by
  unfold checkMovement at ok
  rw [done] at ok
  obtain ⟨⟨src,tgt⟩,route,rest⟩ := ok
  simp only [Routing.transferKeys,done,pure,Except.pure,Except.ok.injEq] at route
  obtain ⟨_,_,_,_,x,first,_,_,y,second,eq⟩ := route
  cases eq
  rw [← (Routing.resolve_preserves_identity first).1,← (Routing.resolve_preserves_identity second).1]
  simp only [done] at rest
  repeat' obtain ⟨_,guard,rest⟩ := rest
  exact ⟨absent (by assumption),absent (by assumption)⟩

theorem transfer (ok : (Transfer.exec a s t q).run w = .ok ((),u)) :
    s.account ∉ w.fam.custody.sccpRoutes ∧ t ∉ w.fam.custody.sccpRoutes := by
  obtain ⟨_,_,_,_,_,prep,_,_⟩ := (Transfer.ok ..).mp ok
  obtain ⟨_,_,_,_,_,receive,checked,_⟩ := prep
  unfold ordinaryReceive at receive
  rw [← NativeMintFrame.admission_routes receive]
  exact movement checked

theorem supply {k : AssetKey} (ok : routedSupply w s = .ok k) :
    k.account = s.account := by
  simp only [routedSupply,done,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨_,_,_,_,_,resolved,_,_,rfl⟩ := ok
  exact (Routing.resolve_preserves_identity resolved).1

theorem mint (ok : (Mint.exec a s q).run w = .ok ((),u)) :
    s.account ∉ w.fam.custody.sccpRoutes := by
  obtain ⟨_,_,_,_,_,start,_⟩ := (Mint.ok ..).mp ok
  simp only [mintPre,done] at start
  obtain ⟨_,_,_,routed,_,_,_,_,_,passed,_⟩ := start
  rw [← supply routed]
  exact absent passed

theorem burn (ok : (Burn.exec a s q).run w = .ok ((),u)) :
    s.account ∉ w.fam.custody.sccpRoutes := by
  obtain ⟨_,_,_,start,_⟩ := (Burn.ok ..).mp ok
  simp only [ordinaryBurnPre,done] at start
  obtain ⟨_,routed,rest⟩ := start
  rw [← supply routed]
  repeat' obtain ⟨_,guard,rest⟩ := rest
  exact absent (by assumption)

end SoraSwap.NativeEscrowGuards

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeEscrowGuards.movement,
      `SoraSwap.NativeEscrowGuards.transfer,
      `SoraSwap.NativeEscrowGuards.supply,
      `SoraSwap.NativeEscrowGuards.mint,
      `SoraSwap.NativeEscrowGuards.burn] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked NativeEscrowGuards under the Iroha toolchain"
