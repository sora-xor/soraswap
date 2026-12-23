/- SPDX-License-Identifier: Apache-2.0 -/
import NativePath

/-! A nonempty signed handler trace accepted by the generated route table. -/
namespace SoraSwap.NativePath.Reserve

open NativeFunding (transfer)
open NativePolicyExample (opening pay rows)
open NativeDisclosureExample (receipt)
open NativeOwnerPayment (users history allow accepted encoding protect)
open NativeOwnerDelivery (delivery)
open PermitFunding (people)
open NativeScaleExamples (m)
open SignedFunding (start root)
open AssetAccess (Entry)
open AssetPath (Rule Certified)

def present (table : List Rule) :=
  table.any fun r => decide (r.entry.name = root) && r.accept [.transfer]

def decideReceipt (table : List Rule) (e : Entry) (chain : UInt16) :=
  audit table (NativeDisclosure.verifier people) users (allow (accepted delivery))
    chain encoding protect m (receipt e)

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    AssetPath.internal table start (MultiSigner.invocations (history e delivery)) = true ∧
    (∀ chain, decideReceipt table e chain = true ↔ chain = 369) ∧
    ∃ v, NativePhysical.Located opening [pay] rows v [] transfer [] ∧
      Source table start (history e delivery) (allow (accepted delivery)) m [] transfer [] ∧
      NativeStorage.reconstruct (NativeDisclosure.verifier people) (allow (accepted delivery))
        369 encoding protect m opening.numeric.ledger (receipt e) = .ok v.numeric.ledger

theorem accepted_payment {entries : List Entry} {table : List Rule}
    (approved : AssetAccess.approved entries) (cert : Certified entries table)
    (found : present table = true) : Example entries table := by
  simp only [present,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at found
  obtain ⟨r,mem,name,pass⟩ := found
  have included : r.entry ∈ entries := by
    rw [← cert.inventory]
    exact List.mem_map.mpr ⟨r,mem,rfl⟩
  have single : AssetAccess.approved [r.entry] := List.all_eq_true.mpr fun e seen => by
    obtain rfl := List.mem_singleton.mp seen
    exact List.all_eq_true.mp approved _ included
  have listed : root ∈ AssetAccess.origins [r.entry] .transfer := by
    obtain ⟨word,path,eq⟩ := (AssetPath.accepts_iff ..).mp pass
    apply (AssetAccess.origins_iff _).mpr
    refine ⟨r.entry,by simp,name,?_⟩
    exact (Rule.allowed (List.all_eq_true.mp cert.checks _ mem) path).mapped _
      (by rw [← eq]; simp)
  obtain ⟨e,seen,_,test,v,exec,_⟩ := NativeDisclosureExample.example_accepted single listed
  obtain rfl := List.mem_singleton.mp seen
  have host : AssetPath.internal table start
      (MultiSigner.invocations (history r.entry delivery)) = true := rfl
  have reduced (chain : UInt16) : decideReceipt table r.entry chain = true ↔ chain = 369 := by
    have matchOne : AssetPath.matchesRule table r.entry [.transfer] = true :=
      List.any_eq_true.mpr ⟨r,mem,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,pass⟩⟩
    change (AssetPath.matchesRule table r.entry [.transfer] && true &&
      NativeDisclosureExample.decision chain (receipt r.entry)) = true ↔ _
    rw [matchOne,Bool.and_true,Bool.true_and]
    exact test chain
  have same : MultiSigner.invocations (history r.entry delivery) =
      MultiSigner.invocations (PermitFunding.history r.entry) :=
    Eq.trans (b := [(PermitFunding.request r.entry).inv]) rfl rfl
  have result := verified approved cert users start (history r.entry delivery) (allow (accepted delivery))
    369 encoding protect m opening [pay] rows v NativeFunding.matches_initial NativeFunding.safe
    (by rw [same]; exact NativeFunding.budget _) (NativePhysical.fixed exec) host ((reduced _).mpr rfl)
  have event := result.2.2.2 [] transfer [] rfl (by decide +kernel)
  exact ⟨r.entry,included,name,host,reduced,v,event.1,event.2,result.2.1⟩

end SoraSwap.NativePath.Reserve
