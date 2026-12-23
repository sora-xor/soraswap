/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Delegation
import NativeDelegatedPayment
import NativeHandlerIssuance

/-!
The retained actor is the vault, distinct from the synthetic payer.
Exercise native transfer and burn using the payment fixture's actual
numeric world. These examples leave the contract address and grant
snapshot identifiers opaque and make no assumption of signer consent.
-/
namespace SoraSwap.NativeC10DelegationExample

open Iroha (LedgerEvent Perm)
open Iroha.Isi.Asset.Numeric
open NativeFunding (payer vault transfer)
open NativeHandlerIssuance (registry)
open SignedFunding (unit)
open NativeProgram (Store Call perform writes Step)
open NativeC10Host.Example (layout)
open NativeC10Routing (dispatch)
open NativeC10Delegation (Basis Delegated Exact dispatched delegated)
open CodeC10HostQueue (Effect stamp)

def source : Store := ⟨NativeDelegatedPayment.world,registry⟩
def absent : Store := ⟨NativeHandlerPayment.world,registry⟩

def viaRole (p : Perm) : Store :=
  let w := NativeHandlerPayment.world
  ⟨{w with authz := ⟨fun _ => [], fun a => if a = vault.account then [⟨8⟩] else [], fun r =>
    if r.id = 8 then some [p] else none⟩},registry⟩

def roleBurn := viaRole ⟨"CanBurnAsset",tokenKey payer⟩
def broad := viaRole ⟨"CanTransferAssetWithDefinition",[payer.definition.id]⟩

def origin := stamp ⟨0,some ⟨1,41⟩,some 18⟩
def debit : Effect 2 := ⟨origin,.move 7 0 1 unit .global⟩
def destroy : Effect 2 := ⟨origin,.burn 7 0 unit⟩
def pay : Call := .transfer vault.account payer vault.account unit
def remove : Call := .burn vault.account payer unit
def burned : LedgerEvent := .burn payer unit
def row (event : LedgerEvent) : NativeDirect.Row := ⟨vault.account,⟨[],event,[]⟩⟩

theorem retained :
    dispatch layout (fun _ => none) debit = some pay ∧
    dispatch layout (fun _ => none) destroy = some remove ∧
    vault.account ≠ payer.account ∧
    0 < NativeWallet.paid payer transfer ∧ 0 < NativeWallet.paid payer burned := by
  exact ⟨rfl,rfl,NativeDelegatedPayment.permission_required.1,by decide +kernel,by decide +kernel⟩

theorem posted {w : Store} {c : Call} {event : LedgerEvent}
    (start : w.consistent) (actor : c.actor = vault.account)
    (success : (perform w c).toOption.isSome = true) (actual : writes w c = [event]) :
    ∃ v, Step w c (row event) v := by
  cases ok : perform w c with
  | error err => simp [ok,Except.toOption] at success
  | ok v =>
    obtain ⟨⟨a,⟨pre,op,post⟩⟩,step⟩ := NativeProgram.step ok start
    have same : a = vault.account := step.actor.trans actor
    have eq := step.actual.symm.trans actual
    simp [NativeEffects.Segment.trace,List.append_eq_singleton_iff] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    subst a
    exact ⟨v,step⟩

theorem payment :
    ∃ v, Step source pay (row transfer) v ∧
      Delegated source vault.account payer transfer ∧
      Basis source vault.account payer payer transfer ∧ Exact source vault.account payer transfer = true := by
  obtain ⟨_,run,trace,_⟩ := NativeDelegatedPayment.executed
  have success : (perform source pay).toOption.isSome = true := by
    change (NativeProgram.numericResult source
      (NativeDelegatedPayment.payment.run NativeDelegatedPayment.world)).toOption.isSome = true
    rw [run]
    rfl
  have start : source.consistent := MintCache.empty_coherent _ (fun _ => rfl) rfl
  obtain ⟨v,step⟩ := posted start rfl success (event := transfer) trace
  obtain ⟨hit,_,diff,charge,_⟩ := retained
  have facts := dispatched hit (w := source) rfl step (k := payer) charge diff
  have no : ¬ NativeC10Delegation.Alternative source vault.account payer transfer := by
    simp only [NativeC10Delegation.Alternative,transfer]
    decide +kernel
  exact ⟨v,step,delegated step charge diff,facts.2.2.1,facts.2.2.2.resolve_right no⟩

set_option maxRecDepth 6144

theorem role :
    ∃ v, Step roleBurn remove (row burned) v ∧ roleBurn.numeric.authz.direct vault.account = [] ∧
      Basis roleBurn vault.account payer payer burned ∧ Exact roleBurn vault.account payer burned = true := by
  have start : roleBurn.consistent := MintCache.empty_coherent _ (fun _ => rfl) rfl
  have ok : (perform roleBurn remove).toOption.isSome = true ∧ writes roleBurn remove = [burned] := by
    decide +kernel
  obtain ⟨v,step⟩ := posted start rfl ok.1 ok.2
  obtain ⟨_,hit,diff,_,charge⟩ := retained
  have facts := dispatched hit (w := roleBurn) rfl step (k := payer) charge diff
  have no : ¬ NativeC10Delegation.Alternative roleBurn vault.account payer burned := by
    simp only [NativeC10Delegation.Alternative,burned]
    decide +kernel
  exact ⟨v,step,rfl,facts.2.2.1,facts.2.2.2.resolve_right no⟩

theorem definitionOnly :
    ∃ v, Step broad pay (row transfer) v ∧
      NativeC10Delegation.Alternative broad vault.account payer transfer ∧
      Exact broad vault.account payer transfer = false := by
  have start : broad.consistent := MintCache.empty_coherent _ (fun _ => rfl) rfl
  have ok : (perform broad pay).toOption.isSome = true ∧ writes broad pay = [transfer] := by
    decide +kernel
  obtain ⟨v,step⟩ := posted start rfl ok.1 ok.2
  obtain ⟨hit,_,diff,charge,_⟩ := retained
  have facts := dispatched hit (w := broad) rfl step (k := payer) charge diff
  have no : Exact broad vault.account payer transfer = false := by decide +kernel
  exact ⟨v,step,facts.2.2.2.resolve_left (by decide +kernel),no⟩

theorem rejected :
    perform absent pay = .error .unauthorized ∧
    perform absent remove = .error .unauthorized ∧
    Exact source vault.account payer burned = false ∧
    Exact source vault.account vault transfer = false ∧
    Exact roleBurn vault.account payer transfer = false := by
  refine ⟨?_,rfl,by decide +kernel⟩
  change NativeProgram.numericResult absent
    (NativeDelegatedPayment.payment.run NativeHandlerPayment.world) = _
  rw [NativeDelegatedPayment.permission_required.2.2.2]
  rfl

/-- The account and definition alone are insufficient. A grant for
dataspace zero cannot substitute for the global balance's two-field token. -/
theorem wrongScope :
    let other := {payer with scope := Iroha.Scope.dataspace ⟨0⟩}
    let moveGrant := viaRole ⟨"CanTransferAsset",tokenKey other⟩
    let burnGrant := viaRole ⟨"CanBurnAsset",tokenKey other⟩
    Exact moveGrant vault.account payer transfer = false ∧
    Exact burnGrant vault.account payer burned = false ∧
    perform moveGrant pay = .error .unauthorized ∧
    perform burnGrant remove = .error .unauthorized := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end SoraSwap.NativeC10DelegationExample
