/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RequestPairs
import SoraSwap.EdVerifyVectors
import SoraSwap.EdSentExample

/-! Public controls for the equivalence on raw and encoded signatures. -/
namespace SoraSwap.ReuseControls
open EdVerifyVectors (signature1 first other_message)
open EdVectors (public1)
open EdReuse (input reduced)
open SignedExample (pk sig transaction inner httpMessage outer)
open SignatureEncoding (candidate encode)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem changed :
    reduced public1 [] signature1 ≠ reduced public1 [0] signature1 := by
  intro eq
  have ok := (EdVerify.correct ..).mp first
  have again := (EdReuse.reuse (other := [0]) EdVectors.conforms.1 ok).mpr ⟨by decide,eq⟩
  have accepted := (EdVerify.correct ..).mpr again
  rw [other_message] at accepted
  contradiction

theorem payment : candidate sig = some inner ∧ EdDelivery.verify pk transaction sig = true :=
  ⟨SignatureEncoding.candidate_iff.mpr ⟨rfl,rfl⟩,EdDelivery.verify_iff.mpr EdSentExample.payment⟩

theorem separate : reduced pk transaction inner ≠ reduced pk httpMessage inner := by
  rw [SignedExample.httpMessage,CanonicalRequest.signed]
  dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
  rw [FixedDigests.direct_ok]
  decide +kernel

theorem mixed : EdDelivery.verify pk httpMessage sig = false := by
  have key : EdPublic.Conforms SignedExample.sk pk := EdVectors.conforms.1
  rw [Bool.eq_false_iff,ne_eq,SignatureReuse.recheck key
    EdSentExample.payment payment.1]
  exact fun ok => separate ok.2

theorem direct : EdDelivery.verify pk httpMessage (encode outer) = true := by
  apply EdDelivery.verify_iff.mpr
  have h := EdSentExample.submitted.2
  dsimp only [EdDelivery.project,SignedCalls.Sent.req] at h
  rw [EdSentExample.network SignedExample.sent rfl] at h
  exact h

theorem swapped :
    reduced pk httpMessage outer ≠ reduced pk BrowserExample.httpMessage outer := by
  intro eq
  have dec : candidate (encode outer) = some outer := SignatureEncoding.candidate_iff.mpr ⟨rfl,rfl⟩
  have firstOK := SignatureReuse.recover (EdDelivery.verify_iff.mp direct) dec
  have fits : (input pk BrowserExample.httpMessage outer).length < 2^125 := by
    rw [BrowserExample.httpMessage,CanonicalRequest.signed]
    dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
    rw [FixedDigests.browser_ok]
    decide +kernel
  have accepted := (EdVerify.correct ..).mpr
    ((EdReuse.reuse EdVectors.conforms.1 firstOK).mpr ⟨fits,eq⟩)
  change EdVerify.check pk BrowserExample.httpMessage outer = true at accepted
  rw [EdSentExample.swapped] at accepted
  contradiction

end SoraSwap.ReuseControls
