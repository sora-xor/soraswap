/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverPermit

/-! Use the signed executable and the actual guest entry point. -/
namespace CoverPayment
open SoraSwap
open GuestCover (seed guest)
open CodeC10ArgumentBrowser (prepare launch)
open IdentifierSamples (profile)
open AssetIntent (Ticket)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000


private theorem rebuild {d : BrowserSubmission.Delivery BrowserExample.context}
    {t : Ticket} {file : List UInt8} {cs : CallPayload.Parts} {c : CallFrame.Call}
    (size : file.length ≤ CallBinding.maximum)
    (agree : CallArtifact.literal file = d.prep.stable.code.codeHash)
    (built : MixedBinding.expected profile chain t = some (some record))
    (same : CallBinding.make t file (some record) = c)
    (price : PayloadBinding.quote d = some fee)
    (bodyEq : PayloadBinding.parts d t file (some record) fee = cs)
    (fits : CallFrame.Fits c) (bound : CallPayload.Fits cs) :
    PayloadBinding.rebuild profile chain d t file = some cs := by
  rw [PayloadBinding.rebuild,ite_eq_right (Nat.not_lt_of_le size),
    ite_eq_right (fun h => h agree),built]
  simp only [Option.bind_eq_bind,Option.bind_some,same,fits,↓reduceIte,price,bodyEq,bound]

theorem rebuilt :
    PayloadBinding.rebuild profile chain delivery ticket image = some parts := by
  have size : image.length ≤ CallBinding.maximum := by
    rw [image,NoritoChecksum.length]; decide
  have agree : CallArtifact.literal image = delivery.prep.stable.code.codeHash := by
    rw [CallArtifact.literal,artifact]
    rfl
  have same : CallBinding.make ticket image (some record) = call := by
    rw [CallBinding.make,artifact]
    rfl
  have price : PayloadBinding.quote delivery = some fee := rfl
  have bodyEq : PayloadBinding.parts delivery ticket image (some record) fee = parts := by
    rw [PayloadBinding.parts,same]
    have net := EdSentExample.network delivery.sent (show delivery.sent.call.network =
      RequestSigning.identifier SignedExample.network from rfl)
    dsimp only [SignedCalls.Sent.req,RequestSigning.Projection.request]
    rw [net]
    rfl
  exact rebuild size agree generated same price bodyEq limits.1 limits.2.1

theorem inspected : PayloadBinding.inspect profile chain delivery ticket image = true := by
  simp only [PayloadBinding.inspect,rebuilt,Option.any_some,decide_eq_true_eq]
  exact ⟨rfl,rfl⟩

private theorem beginCall {d : BrowserSubmission.Delivery BrowserExample.context}
    {e : CodeC10ArgumentBrowser.Seed} {j : CodeC10GuestCalls.Invocation}
    {t : Ticket} {c : CallFrame.Call}
    (rest : WriterBody.restore directory 0 d.sent.req = some t)
    (names : t.root = e.source.name ∧ t.method = e.root.method)
    (ok : PayloadBinding.inspect profile chain d t (CodeC10ArgumentBrowser.image e) = true)
    (read : CodeC10ArgumentBrowser.unpack d.exchange.localPayload = some c)
    (enter : launch e c.arguments = some j) :
    prepare profile chain directory 0 d e = some j := by
  simp only [prepare,rest,bind,Option.bind_some,names.1,names.2,guard,ok,read,enter,
    ↓reduceIte,pure, true_and]

theorem prepared : prepare profile chain directory 0 delivery seed = some guest :=
  beginCall recovered ⟨rfl,rfl⟩ inspected exposed GuestCover.launched

end CoverPayment
