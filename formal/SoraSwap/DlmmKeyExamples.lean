/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmAuditExamples
import SoraSwap.SharedSafety
import SoraSwap.KeyContinuityExamples

/-!
The same modeled browser seed_bin request passes the public-key audit
and uses the secret selected by the shared configuration fixture. There
is one observed signing profile. All profiles in this synthetic population
share the same key pair.
-/
namespace SoraSwap.DlmmKeyExamples

open DlmmAuditExamples (deposit history before accepted paidOnce delivery policy)
open KeyContinuityExamples (decode file key frozen stage emittedKey)
open PermitFunding (people)
open LiquidityPostedExamples (opening)
open PostedHistory (posted batch)
open MultiSigner (events)

theorem coherent : SharedSafety.Coherent (events history) :=
  fun _ _ _ _ _ => rfl

private theorem single {n : Nat} {x : MultiSigner.Call n} {k : Nat}
    {r : CanonicalRequest.Accepted} (tag : x.tag = some (k,r)) :
    SharedCheck.check people.verification people.sha
      [.release k r.val true,.invoke x] [batch x] = true := by
  refine SharedCheck.check_iff.mpr ⟨?_,by simp,by simp⟩
  intro b mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨k,r.val,by simp [batch,tag],by simp,?_⟩
  intro j req browser seen _ _
  simp at seen
  exact ⟨seen.2.2,seen.2.1⟩

theorem checked :
    SharedSafety.accept policy.users opening history (WriterAudit.permits policy) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,paidOnce⟩
  change SharedCheck.accepted opening history = true
  rw [SharedCheck.accepted,show posted opening history = [batch deposit] from rfl]
  exact single (x := deposit) (k := 0) (r := accepted) rfl

theorem loaded : KeyContinuity.Loaded decode false file file key delivery :=
  ⟨frozen.client,frozen.browser,frozen.order,frozen.literal,frozen.present,frozen.selected⟩

theorem only {j : Nat} {d : BrowserSubmission.Delivery (people.context j)}
    (hit : .send j (.browser d) ∈ events before) : j = 0 ∧ d = delivery := by
  have same : SignerTimeline.Event.send (p := people) j (.browser d) =
      .send 0 (.browser delivery) := List.mem_singleton.mp hit
  cases same
  exact ⟨rfl,rfl⟩

/-- The exported lowercase spelling parses for both browser operations,
    even though the canonical native-file reader refuses that spelling. -/
theorem signing :
    PrivateRecord.chars (KeyContinuity.written (stage key)) = some (key ++ "\n") ∧
    PrivateAdmission.read (KeyContinuity.written (stage key)) = none ∧
    ∃ sig, BrowserSubmission.Bound delivery sig ∧
      DetachedSigning.Attested delivery.sent.tx SignedExample.sk SignedExample.pk
        (DetachedSigning.Projection.digest SignedExample.blake delivery.exchange.localPayload) sig ∧
      DetachedSigning.Attested delivery.sent.http SignedExample.sk SignedExample.pk
        (CanonicalRequest.signed SignedExample.sha accepted.val) delivery.wire.headers.signature := by
  obtain ⟨literal,_,sig,_,rfl,bound,tx,http,_⟩ :=
    KeyContinuity.delivered loaded rfl emittedKey
  exact ⟨literal,KeyContinuityExamples.lowerCase.2.1,sig,bound,tx,http⟩

end SoraSwap.DlmmKeyExamples
