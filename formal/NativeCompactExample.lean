/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCompactResult
import NativePathExample
import NativeFocus

/-! The signed payment can survive omission of an unrelated request.
    Disclosing the signing key instead invalidates the private check. -/
namespace SoraSwap.NativeCompact.Reserve

open NativePolicyExample (opening)
open NativeDisclosureExample (receipt)
open NativeOwnerPayment (users history allow encoding protect)
open NativeOwnerDelivery (delivery)
open NativePath.Reserve (present)
open PermitFunding (people)
open NativeScaleExamples (m)
open SignedFunding (start root)
open AssetAccess (Entry)
open AssetPath (Rule Certified)
open CanonicalRequest (Request)
open NativeDisclosure (verifier Receipt)

def run (table : List Rule) (chain : UInt16) (x : Receipt 2) :=
  produce table true (verifier people) users (allow (NativeOwnerPayment.accepted delivery)) chain encoding protect m x

def other (r : Request) (x : Receipt 2) :=
  { x with notices := .release 1 r false :: x.notices }

def exposed (x : Receipt 2) := { x with notices := .exposure 0 :: x.notices }

theorem unrelated (table : List Rule) (chain : UInt16) (e : Entry) (r : Request) :
    run table chain (other r (receipt e)) = run table chain (receipt e) := by
  apply NativeFocus.independent
  rfl

theorem denied (table : List Rule) (chain : UInt16) (e : Entry) :
    run table chain (exposed (receipt e)) = none := by
  apply refused.mpr
  have bad : NativeInput.replay (verifier people).sha (verifier people).fields users
      (exposed (receipt e)).notices
      (NativeDisclosure.restrict (verifier people) chain encoding protect m (allow (NativeOwnerPayment.accepted delivery))) =
      false := by
    dsimp only [NativeInput.replay]
    apply Bool.and_eq_false_iff.mpr
    right
    change (false && true) = false
    rfl
  simp only [NativePath.audit,NativeDisclosure.audit,bad,Bool.false_and,Bool.and_false]

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    AssetPath.internal table start (MultiSigner.invocations (history e delivery)) = true ∧
    ∃ out, run table 369 (receipt e) = some out ∧ inspect table out = true ∧
      out.groups = [(e,NativeDirect.segments NativePolicyExample.rows)] ∧
      out.opening = (receipt e).opening ∧
      (∀ r, run table 369 (other r (receipt e)) = some out) ∧
      run table 369 (exposed (receipt e)) = none ∧
      (∀ chain, chain ≠ 369 → run table chain (receipt e) = none) ∧
      ∃ v, NativePhysical.Located opening [NativePolicyExample.pay] NativePolicyExample.rows v
        [] NativeFunding.transfer [] ∧ reconstruct opening.numeric.ledger out = .ok v.numeric.ledger

theorem accepted_payment {entries : List Entry} {table : List Rule}
    (approved : AssetAccess.approved entries) (cert : Certified entries table)
    (found : present table = true) : Example entries table := by
  obtain ⟨e,mem,name,host,test,v,located,_,closed⟩ :=
    NativePath.Reserve.accepted_payment approved cert found
  have made : run table 369 (receipt e) = some (group m (receipt e)) :=
    accepted.mpr ⟨⟨rfl,(test _).mpr rfl⟩,rfl⟩
  refine ⟨e,mem,name,host,_,made,(contents made).1,rfl,rfl,
    fun r => (unrelated _ _ _ r).trans made,denied _ _ _,?_,v,located,(stored _ made).trans closed⟩
  intro chain hn
  apply refused.mpr
  rw [Bool.true_and,Bool.eq_false_iff]
  exact fun ok => hn ((test _).mp ok)

end SoraSwap.NativeCompact.Reserve
