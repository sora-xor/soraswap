/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRequest
import NativeEdFileExample
import NativeEdInlineExample

/-! All six source forms authorize the very same payment and digests. -/
namespace SoraSwap.NativeRequestExample
open EdPublic (derive)
open SignedExample (sk)
open NativeOwnerDelivery (delivery)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (keys log inspection covered chosen)
open NativeEdInlineExample (Four four)
open NativePrivateHistory (Linked)
open NativeRequest (passed release Report Checked)
open InlineEnrollment (Provided)
open AssetAccess (Entry)
open AssetPath (Rule)

set_option maxRecDepth 8192 in
theorem genuine : RequestDigests.check (RequestDigests.project delivery.sent) = true := by
  apply RequestDigests.concrete delivery.sent _ rfl rfl
  · have bound : NativeOwnerDelivery.body.length < 2^61 := by rw [NativeHttpBody.length]; decide
    dsimp only [SignedCalls.Sent.req,RequestSigning.Projection.request,DetachedSigning.Projection.target,
      BrowserSubmission.Delivery.sent,delivery,BodyCodec.delivery,NativeOwnerDelivery.wire]
    exact bound

theorem arguments : ArgumentDelivery.browser delivery = true := by
  change ArgumentCheck.check ⟨some SignedExample.arguments,SignedExample.argumentDigest,
    SignedExample.argumentDigest,some SignedExample.argumentDigest⟩ && decide
      (SignedExample.artifactHash = BrowserExample.code.codeHash) = true
  decide +kernel

theorem hashes (lf : Bool) : passed (log sk lf) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (RequestDigests.check (RequestDigests.project delivery.sent) && true) = true
    rw [genuine]
    rfl
  · change (ArgumentDelivery.browser delivery && true) = true
    rw [arguments]
    rfl

theorem inline_hashes : passed NativeInlineExample.log = true :=
  hashes false

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let publish := release table fs d [main,idle] start opening bs
    let proof := Report entries table fs d [main,idle] start opening bs z [out]
    events [out] = [transfer] ∧ NativeFundingExample.Values [out] ∧
    (∀ lf, let xs := log sk lf
           proof xs (inspection true) ∧ publish xs (inspection true) = some [out] ∧
           publish xs (inspection false) = none ∧
           ∀ cut, publish xs (NativeEdFileExample.echo cut) = none) ∧
    Four fun text =>
      let xs := NativeInlineExample.log
      let a := NativeInlineExample.inspection text (ClientEcho.utf8 "ok")
      proof xs a ∧ publish xs a = some [out] ∧
      publish xs (NativeInlineExample.inspection text sk.val) = none

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have audit (xs) (a : NativePrivateRelease.Inspection)
      (seen : Linked derive bs xs) (inputs : Provided derive a.credentials xs)
      (stable : PrivateHistory.Stable xs) (sigs : NativeEdVerify.passed xs = true)
      (fresh : passed xs = true) (extra : NativeInlineRelease.extra PermitFunding.people a = true)
      (safe : NativeInlineRelease.scanned a = true) :
      Report entries table fs d [main,idle] start opening bs z [out] xs a := by
    refine full d [main,idle] start opening bs z [out] xs a seen inputs (fun _ => rfl)
      NativeFunding.matches_initial NativeFunding.safe exec
      ((NativeRequest.exact_release inputs).mpr ⟨fresh,?_,extra,safe⟩)
    refine NativeEdVerify.output_iff.mpr ⟨sigs,?_⟩
    apply (NativePrivateHistory.output_iff seen).mpr
    refine ⟨stable,?_⟩
    have yes := (NativeCredentialExample.exact_key e k v h z).mpr NativeEdExample.pair
    rw [NativeCredentialPrivacy.output,yes,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  refine ⟨movement,NativeFundingExample.values movement,?_,four.mpr ?_⟩
  · intro lf
    have stable : PrivateHistory.Stable (log sk lf) := by
      intro i sent a hit
      have same := List.mem_singleton.mp hit
      cases same
      exact chosen keys.1 lf
    have proof := audit _ (inspection true) (NativeEdExample.linked lf e k v h z)
      (NativeEdFileExample.provided lf) stable (NativeEdChecked.signatures lf)
      (hashes lf) rfl (covered lf true).1
    refine ⟨proof,proof.released,?_,?_⟩
    · rw [release,hashes,ite_eq_left rfl,NativeEdRelease.filtered,(covered lf false).2]
      rfl
    · intro cut
      rw [release,hashes,ite_eq_left rfl,NativeEdFileExample.suppressed]
  · intro text form
    have proof := audit _ (NativeInlineExample.inspection text (ClientEcho.utf8 "ok"))
      (NativeEdInlineExample.linked e k v h z) (NativeEdInlineExample.provided form _)
      NativeEdInlineExample.stable NativeEdInlineExample.signatures inline_hashes rfl
      (NativeEdInlineExample.clean form)
    refine ⟨proof,proof.released,?_⟩
    rw [release,inline_hashes,ite_eq_left rfl,
      NativeEdRelease.denied (NativeEdInlineExample.suppressed form)]

end SoraSwap.NativeRequestExample
