/- SPDX-License-Identifier: Apache-2.0 -/
import NativeDirect
import NativeDelegatedPayment

/-!
Two successful executions have the same principal event and final ledger.
The owner-execution policy distinguishes them using the supplied actors.
-/
namespace SoraSwap.NativeDirectExample

open NativeFunding (initial payer vault transfer)
open NativeOwnerPayment (users history allow accepted encoding protect)
open NativeOwnerDelivery (delivery)
open PermitFunding (people)
open NativeScaleExamples (m)
open NativeDirect (Row History)
open SignedFunding (start root unit)
open AssetAccess (Entry)

def payment (actor : Iroha.AccountId) : Row := ⟨actor, ⟨[],transfer,[]⟩⟩

def decision (e : Entry) (chain : UInt16) (actor : Iroha.AccountId) :=
  NativeDirect.audit people users start (SignerAudit.inputs (history e delivery))
    (allow (accepted delivery)) chain encoding protect m initial [payment actor]

theorem pair :
    ∃ v, History initial [payment payer.account] v ∧ History initial [payment vault.account] v ∧
      v.bal payer = none ∧ v.bal vault = some unit ∧ v.supply payer.definition = unit := by
  obtain ⟨v,owner,other,_,balances⟩ := NativeDelegatedPayment.same_ledger
  exact ⟨v,.cons owner (.empty _),.cons other (.empty _),balances⟩

theorem policy (actor : Iroha.AccountId) :
    NativeDirect.direct protect [payment actor] = true ↔ actor = payer.account := by
  change ((decide (0 < unit → true = true → payer.account = actor) && true) = true) ↔ _
  simp [show 0 < unit from by decide +kernel,eq_comm]

def Example (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    (∀ chain actor, decision e chain actor = true ↔ chain = 369 ∧ actor = payer.account) ∧
    decision e 369 vault.account = false ∧
    ∃ v, History initial [payment payer.account] v ∧ History initial [payment vault.account] v ∧
      NativeDirect.Bound users start (history e delivery) (allow (accepted delivery)) 369 encoding m
        [] (payment payer.account) [] initial payer ∧
      v.bal payer = none ∧ v.bal vault = some unit ∧ v.supply payer.definition = unit

theorem example_accepted {entries : List Entry} (approved : AssetAccess.approved entries)
    (included : root ∈ AssetAccess.origins entries .transfer) : Example entries := by
  obtain ⟨e,mem,name,reachable⟩ := (AssetAccess.origins_iff _).mp included
  have paid := NativeOwnerPayment.paid approved mem name reachable NativeOwnerDelivery.account_eq
    NativeOwnerDelivery.target
  have test (chain : UInt16) (actor : Iroha.AccountId) :
      decision e chain actor = true ↔ chain = 369 ∧ actor = payer.account := by
    rw [decision, NativeDirect.audit, Bool.and_eq_true, policy, NativeSignedCheck.audit_iff,
      paid.1 chain]
    have pass : NativeEffectCheck.check initial (NativeDirect.segments [payment actor])
        (NativeRealization.expected m start (history e delivery)) (fun _ => 0) = true := by
      rw [NativeRealization.expected, paid.2.2.2.2.2.2.1]
      exact NativeHandlerReceipt.controls.1
    rw [pass]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,rfl⟩⟩
  have no : decision e 369 vault.account = false := by
    rw [← Bool.not_eq_true, test]
    exact fun h => NativeOwnerPayment.vault_id.2.2 h.2
  obtain ⟨v,own,delegated,balances⟩ := pair
  refine ⟨e,mem,name,test,no,v,own,delegated,?_,balances⟩
  have same : MultiSigner.invocations (history e delivery) =
      MultiSigner.invocations (PermitFunding.history e) := by
    exact Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  have result := NativeDirect.verified approved users start (history e delivery)
    (allow (accepted delivery)) 369 encoding protect m initial [payment payer.account] v
    (SignedFunding.mapped_payment mem reachable (accepted delivery))
    NativeFunding.matches_initial NativeFunding.safe (by rw [same]; exact NativeFunding.budget e) own
    ((test _ _).mpr ⟨rfl,rfl⟩)
  obtain ⟨x,y,first,_,_,bound⟩ := result.2 [] (payment payer.account) [] rfl
  cases first
  exact bound payer (show 0 < unit from by decide +kernel) rfl

end SoraSwap.NativeDirectExample

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeDirectExample.pair, `SoraSwap.NativeDirectExample.policy,
      `SoraSwap.NativeDirectExample.example_accepted] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked distinct actor decisions on identical native payments and final ledgers"
