/- SPDX-License-Identifier: Apache-2.0 -/
import NativePolicyExample
import NativeDisclosure

/-! Concrete read set and signature-bound decision for the reserve payment. -/
namespace SoraSwap.NativeDisclosureExample

open NativeDisclosure (Receipt verifier capture audit)
open NativePolicyExample (rows pay opening)
open NativeFunding (initial payer vault)
open NativeOwnerPayment (users history allow accepted encoding protect)
open NativeOwnerDelivery (delivery)
open PermitFunding (people)
open NativeScaleExamples (m)
open SignedFunding (start root unit)
open AssetAccess (Entry)

def receipt (e : Entry) :=
  capture start (SignerAudit.inputs (history e delivery)) protect initial rows [pay]

def decision (chain : UInt16) (x : Receipt 2) :=
  audit (verifier people) users (allow (accepted delivery)) chain encoding protect m x

theorem fields (e : Entry) :
    (receipt e).opening = ⟨[(payer,some unit),(vault,none)],[(payer.definition,some (m.spec 7))],
      [],[(vault.account,true)]⟩ ∧ (receipt e).postings.map (·.actor) = [some payer.account] := by
  exact ⟨rfl,rfl⟩

/-- Reject missing, duplicate and extraneous ledger readings before
    testing the signature or the payment. -/
theorem rejected (e : Entry) (chain : UInt16) :
    let x := receipt e
    decision chain {x with opening := {x.opening with bal := []}} = false ∧
    decision chain {x with opening := {x.opening with bal := x.opening.bal ++ x.opening.bal}} = false ∧
    decision chain {x with opening := {x.opening with supply := [(payer.definition,unit)]}} = false := by
  exact ⟨rfl,rfl,rfl⟩

def Example (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    (∀ chain, decision chain (receipt e) = true ↔ chain = 369) ∧
    ∃ v, NativeProgram.Executes opening [pay] rows v ∧
      NativePolicy.Result users start (history e delivery) (allow (accepted delivery))
        369 encoding protect m opening [pay] rows v

theorem example_accepted {entries : List Entry} (approved : AssetAccess.approved entries)
    (included : root ∈ AssetAccess.origins entries .transfer) : Example entries := by
  obtain ⟨e,mem,name,v,exec,pass,result,_⟩ :=
    NativePolicyExample.example_accepted approved included
  exact ⟨e,mem,name,fun chain => by rw [decision,receipt,NativeDisclosure.equivalent]; exact pass chain,
    v,exec,result⟩

end SoraSwap.NativeDisclosureExample
