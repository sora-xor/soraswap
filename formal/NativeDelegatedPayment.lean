/- SPDX-License-Identifier: Apache-2.0 -/
import NativeActors
import NativeHandlerPayment

/-!
An exact transfer permission gives a second successful execution with
the same ledger and principal event as the synthetic owner payment.
The modeled actor and the staged authority digest differ.
-/
namespace SoraSwap.NativeDelegatedPayment

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open NativeFunding (initial payer vault transfer)
open SignedFunding (unit)
open NativeActors (Executed)
open NativeHandlerSegments (Posting)

def permission : Perm := ⟨"CanTransferAsset",tokenKey payer⟩

def world : W :=
  let w := NativeHandlerPayment.world
  { w with authz := {w.authz with direct := fun a =>
      if a = vault.account then [permission] else []} }

def payment := Transfer.exec vault.account payer vault.account unit

def occurrence : Transcript.Occurrence :=
  {NativeHandlerPayment.occurrence with authorityDigest := vault.account.id}

set_option maxRecDepth 6144 in
private theorem computed :
    (payment.run world).toOption.map (fun x => x.2.fam.transcript.pending) = some [occurrence] ∧
    payment.trace world = [transfer] := by decide +kernel

/-- Hold the entire world fixed apart from the direct permission.
    Without that grant the same delegate is rejected. -/
theorem permission_required :
    vault.account ≠ payer.account ∧ world.authz.holds vault.account permission = true ∧
    occurrence.authorityDigest ≠ NativeHandlerPayment.occurrence.authorityDigest ∧
    payment.run NativeHandlerPayment.world = .error .unauthorized := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem executed :
    ∃ u : W, payment.run world = .ok ((),u) ∧ payment.trace world = [transfer] ∧
      Posting payment world u ⟨[],transfer,[]⟩ ∧ u.fam.transcript.pending = [occurrence] ∧
      Executed initial vault.account ⟨[],transfer,[]⟩ u.ledger := by
  obtain ⟨staged, events⟩ := computed
  cases ok : payment.run world with
  | error _ => simp [ok, Except.toOption] at staged
  | ok pair =>
    obtain ⟨⟨⟩,u⟩ := pair
    simp only [ok, Except.toOption, Option.map_some, Option.some.injEq] at staged
    obtain ⟨⟨pre,op,post⟩, witness, actual⟩ := NativeHandlerSegments.posting (.send ..) ok
    have same := actual.symm.trans events
    simp [NativeEffects.Segment.trace, List.append_eq_singleton_iff] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    exact ⟨u,rfl,events,witness,staged,NativeActors.send ok witness events⟩

theorem runs : ∃ v, Executed initial vault.account ⟨[],transfer,[]⟩ v := by
  obtain ⟨u,_,_,_,_,run⟩ := executed
  exact ⟨u.ledger,run⟩

/-- Even the opening and closing ledgers together with the full event
    trace leave the actor undetermined. The permission inputs differ. -/
theorem same_ledger :
    ∃ v, Executed initial payer.account ⟨[],transfer,[]⟩ v ∧
      Executed initial vault.account ⟨[],transfer,[]⟩ v ∧ vault.account ≠ payer.account ∧
      v.bal payer = none ∧ v.bal vault = some unit ∧ v.supply payer.definition = unit := by
  obtain ⟨v,delegated⟩ := runs
  obtain ⟨u,ok,events,post,_⟩ := NativeHandlerPayment.executed
  have owner := NativeActors.send ok post events
  have paid : replay [transfer] initial = .ok v := delegated.grant.replayed
  have own : replay [transfer] initial = .ok u.ledger := owner.grant.replayed
  rw [Except.ok.inj (own.symm.trans paid)] at owner
  exact ⟨v,owner,delegated,permission_required.1,NativeFunding.final_balances paid⟩

end SoraSwap.NativeDelegatedPayment

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeDelegatedPayment.permission_required,
      `SoraSwap.NativeDelegatedPayment.executed, `SoraSwap.NativeDelegatedPayment.runs,
      `SoraSwap.NativeDelegatedPayment.same_ledger] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked distinct authorized actors with identical ledger trace and balances"
