/- SPDX-License-Identifier: Apache-2.0 -/
import NativePolicy
import NativeDirectExample
import NativeProgramExample

/-!
Use the generated fund_reserve origin and its synthetic signed request.
The numeric handler executes in the opening store, with the matching
closed issuance policy. Also test a change in the registration grant
that has no effect on the resulting physical ledger.
-/
namespace SoraSwap.NativePolicyExample

open NativePolicy (Result audit words saleWords Aligned)
open NativeProgram (Store Call Executes)
open NativeDirectExample (decision payment)
open NativeFunding (initial payer vault transfer)
open NativeOwnerPayment (users history allow accepted encoding protect)
open NativeOwnerDelivery (delivery)
open PermitFunding (people)
open NativeScaleExamples (m)
open SignedFunding (start root unit)
open AssetAccess (Entry)
open Iroha.Isi.Asset.Numeric.MintCache (empty_coherent)

def opening : Store := ⟨NativeHandlerPayment.world,NativeHandlerIssuance.registry⟩
def pay : Call := .transfer payer.account payer vault.account unit
def rows := [payment payer.account]

theorem aligned : Aligned m start opening := by
  intro a
  by_cases h : a = 7
  · simp only [start,h,ite_true]; rfl
  · simp only [start,ite_eq_right h]; trivial

theorem executed : ∃ v, Executes opening [pay] rows v ∧
    v.numeric.ledger.bal payer = none ∧ v.numeric.ledger.bal vault = some unit ∧
    v.numeric.ledger.supply payer.definition = unit := by
  obtain ⟨u,ok,actual,_,_,_,_,_,_,balances⟩ := NativeHandlerPayment.executed
  let v : Store := {opening with numeric := u}
  have success : NativeProgram.perform opening pay = .ok v := by
    change NativeProgram.numericResult opening (NativeHandlerPayment.payment.run
      NativeHandlerPayment.world) = _
    rw [ok]
    rfl
  have coherent : opening.consistent := empty_coherent _ (fun _ => rfl) rfl
  obtain ⟨⟨a,⟨pre,op,post⟩⟩,step⟩ := NativeProgram.step success coherent
  have same : a = payer.account := step.actor
  have eq := step.actual.symm.trans actual
  simp [NativeEffects.Segment.trace, List.append_eq_singleton_iff] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  subst a
  exact ⟨v,.cons step (.empty _),balances⟩

theorem grant_change :
    saleWords (words (NativeProgramExample.calls 1)) = true ∧
    saleWords (words (NativeProgramExample.calls 7)) = false ∧
    (NativeProgramExample.burned 1).numeric.ledger =
      (NativeProgramExample.burned 7).numeric.ledger :=
  ⟨rfl,rfl,NativeProgramExample.same_ledger.1⟩

def Example (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ v, Executes opening [pay] rows v ∧
    (∀ chain, audit people users start (SignerAudit.inputs (history e delivery))
      (allow (accepted delivery)) chain encoding protect m initial rows (words [pay]) = true ↔
      chain = 369) ∧
    Result users start (history e delivery) (allow (accepted delivery)) 369 encoding protect
      m opening [pay] rows v ∧ v.numeric.ledger.bal payer = none ∧
    v.numeric.ledger.bal vault = some unit ∧ v.numeric.ledger.supply payer.definition = unit

theorem example_accepted {entries : List Entry} (approved : AssetAccess.approved entries)
    (included : root ∈ AssetAccess.origins entries .transfer) : Example entries := by
  obtain ⟨e,mem,name,reachable⟩ := (AssetAccess.origins_iff _).mp included
  have origin : root ∈ AssetAccess.origins [e] .transfer :=
    (AssetAccess.origins_iff _).mpr ⟨e,by simp,name,reachable⟩
  have pass : AssetAccess.approved [e] := by
    exact List.all_eq_true.mpr (fun f h => by
      obtain rfl := List.mem_singleton.mp h
      exact List.all_eq_true.mp approved _ mem)
  obtain ⟨x,single,_,test,_⟩ := NativeDirectExample.example_accepted pass origin
  have identified := List.mem_singleton.mp single
  subst x
  have result (chain : UInt16) :
      audit people users start (SignerAudit.inputs (history e delivery))
        (allow (accepted delivery)) chain encoding protect m initial rows (words [pay]) = true ↔
        chain = 369 := by
    change (true && decision e chain payer.account) = true ↔ _
    simp only [Bool.true_and,test,and_true]
  obtain ⟨v,exec,balances⟩ := executed
  refine ⟨e,mem,name,v,exec,result,?_,balances⟩
  have same : MultiSigner.invocations (history e delivery) =
      MultiSigner.invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  exact NativePolicy.verified approved users start (history e delivery) (allow (accepted delivery))
    369 encoding protect m opening [pay] rows v
    (SignedFunding.mapped_payment mem reachable (accepted delivery)) NativeFunding.matches_initial
    aligned NativeFunding.safe (by rw [same]; exact NativeFunding.budget e) exec ((result _).mpr rfl)

end SoraSwap.NativePolicyExample
