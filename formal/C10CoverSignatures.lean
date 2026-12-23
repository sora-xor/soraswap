/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverBody
import C10CoverHistory
import NativeC10User

/-! Verify both signatures independently, then check the complete
one-delivery credential trace for the published test controller. -/
namespace CoverPayment
open SoraSwap
open SignedExample (sha pk)
open SignatureEncoding (encode)
open SignerTimeline (Population Event)
open NativeC10User (packets localCheck verify)
open NativeOwnerRules (bigEndian owner)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

theorem outerValid : EdDelivery.Evidence pk message (encode outer) := by
  apply EdSentExample.evidence
  rw [message,CanonicalRequest.signed]
  dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
  rw [hashed]
  decide +kernel

theorem network : delivery.sent.net = SignedExample.network :=
  EdSentExample.network delivery.sent rfl

private theorem authored {s : SignedCalls.Sent BrowserExample.context}
    (net : s.net = SignedExample.network) (ts : s.call.timestamp = submission.timestamp)
    (nonce : s.call.nonce = submission.nonce) (bytes : s.wire.body = body) :
    s.req = RequestSigning.Projection.request SignedExample.network
      (DetachedSigning.Projection.target submission body) := by
  simp only [SignedCalls.Sent.req,net,DetachedSigning.Projection.target,ts,nonce,bytes]

theorem http :
    delivery.sent.req = RequestSigning.Projection.request SignedExample.network
      (DetachedSigning.Projection.target submission body) :=
  authored network rfl rfl rfl

private theorem verified {s : SignedCalls.Sent BrowserExample.context}
    {sig : String} {tx msg : List UInt8} {header : String}
    (bodySig : BrowserExample.context.fields s.req.body "signature_b64" = some sig)
    (innerEq : DetachedSigning.Projection.digest SignedExample.blake s.exchange.localPayload = tx)
    (outerEq : CanonicalRequest.signed sha s.req = msg)
    (headEq : s.wire.headers.signature = header)
    (one : EdDelivery.Evidence pk tx sig) (two : EdDelivery.Evidence pk msg header) :
    EdDelivery.Correct (EdDelivery.project s) := by
  subst tx msg header
  exact ⟨⟨sig,bodySig,one⟩,two⟩

theorem signed : EdDelivery.Correct (EdDelivery.project delivery.sent) :=
  verified (s := delivery.sent) (tx := transaction) (msg := message) (header := encode outer) attached rfl
    (congrArg (CanonicalRequest.signed sha) http) rfl innerValid outerValid

theorem localOK : localCheck [sent] = true := by
  rw [localCheck,CredentialBinding.accept_iff]
  exact ⟨CredentialGuard.all_iff.mp rfl,fun _ _ => EdVectors.published.1.symm⟩

theorem publicOK : verify (packets bigEndian (owner bigEndian pk) [sent]) = true := by
  apply NativeC10User.verified.mpr
  intro e mem i view _
  cases List.mem_singleton.mp mem
  obtain rfl := Option.some.inj view
  exact signed

end CoverPayment
