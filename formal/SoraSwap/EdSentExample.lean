/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdDelivery
import SoraSwap.FixedDigests

/-! Kernel evaluation on the public fixture key and test messages with computed digests. -/
namespace SoraSwap.EdSentExample
open SignedExample (transaction inner pk sig)
open EdDelivery (Evidence project Correct)
open SignatureEncoding (encode)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem evidence {msg raw : List UInt8} (ok : EdVerify.check pk msg raw = true) :
    Evidence pk msg (encode raw) :=
  ⟨raw,rfl,(EdVerify.correct ..).mp ok⟩

theorem payment : Evidence pk transaction sig := by
  apply evidence
  decide +kernel

theorem network {c : SignedCalls.Context} (s : SignedCalls.Sent c)
    (same : s.call.network = RequestSigning.identifier SignedExample.network) :
    s.net = SignedExample.network :=
  Option.some.inj (s.network_ok.symm.trans (RequestSigning.network_iff.mpr same))

theorem submitted : Correct (project SignedExample.sent) := by
  refine ⟨⟨sig,SignedExample.attached,payment⟩,?_⟩
  dsimp only [project,SignedCalls.Sent.req]
  rw [network SignedExample.sent rfl]
  change Evidence pk SignedExample.httpMessage (encode SignedExample.outer)
  apply evidence
  rw [SignedExample.httpMessage,CanonicalRequest.signed]
  dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
  rw [FixedDigests.direct_ok]
  decide +kernel

theorem browser : Correct (project BrowserExample.delivery.sent) := by
  refine ⟨⟨sig,BrowserExample.bound.evidence.signature,payment⟩,?_⟩
  dsimp only [project,SignedCalls.Sent.req]
  rw [network BrowserExample.delivery.sent rfl]
  change Evidence pk BrowserExample.httpMessage (encode BrowserExample.outer)
  apply evidence
  rw [BrowserExample.httpMessage,CanonicalRequest.signed]
  dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
  rw [FixedDigests.browser_ok]
  decide +kernel

theorem swapped : EdVerify.check pk BrowserExample.httpMessage SignedExample.outer = false := by
  rw [BrowserExample.httpMessage,CanonicalRequest.signed]
  dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
  rw [FixedDigests.browser_ok]
  decide +kernel

theorem placeholder : EdVerify.check pk transaction (List.replicate 64 102) = false := by
  decide +kernel

end SoraSwap.EdSentExample
