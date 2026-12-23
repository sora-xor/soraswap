/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherBinding
import SoraSwap.QueueSigner
import SoraSwap.QueueConsent

/-! The manifest registration can already be in the queue when local
output handling fails. Authenticate the fee limits independently of the
wait result. The storage payment is separate. Queue observations and
pricing are required to conclude anything about an actual hold. -/
namespace SoraSwap.PublisherAuthorization

open SigningBoundary (Seed)
open KeyCustody (Staged Stored)
open KeyContinuity (written content)
open ManifestCustody (Ready)
open ManifestSigning (Tools Job Post)
open ManifestReceipt (session attempt Linked Protected)
open PublisherCapture (Capture output release submit)
open PublisherCleanup (Plan result)

variable {a : Staged} {k : Seed} {pub scan clean : Nat} {t : Tools} {j : Job}
  {q : ManifestFees.Quote} {post : Post} {name : String} {p : Plan} {c : Capture}

theorem signed (stored : Stored k a)
    (ready : Ready (session a pub scan clean) a.key a.file a.events)
    (sent : attempt (session a pub scan clean) a.events t j q = some post) :
    ManifestKey.read t.derive (written a.file) = some k ∧
    ManifestSigning.register t j k q = some post ∧
    ManifestSigning.Bound t j.pin k ∧ ManifestFees.Authorized j.pin.authority q ∧
    post.payload = ⟨j.pin,q.intent⟩ ∧ post.witness = t.derive k ∧
    t.txSign k post.payload = some post.signature ∧
    post.body = t.versioned post.payload post.witness post.signature := by
  obtain ⟨sk,load,reg⟩ := (ManifestReceipt.post_iff ready).mp sent
  have identical : written a.file = content a.key := stored.emitted.symm.trans stored.secret
  have same := (ManifestKey.agreement stored.selected).mp
    (identical ▸ load : ManifestKey.read t.derive (content a.key) = some sk)
  obtain ⟨rfl,_⟩ := same
  obtain ⟨auth,bound,_,payload,_,witness,sig,wire⟩ := ManifestSigning.accepted reg
  exact ⟨load,reg,bound,auth,payload,witness,sig,wire⟩

/-- Covers both a successful wait and diagnostics on the failure path. -/
theorem disclosure (stored : Stored k a)
    (ready : Ready (session a pub scan clean) a.key a.file a.events)
    (sent : attempt (session a pub scan clean) a.events t j q = some post) (c : Capture)
    (name : String) (p : Plan) :
    let s := session a pub scan clean
    let target : PublisherCleanup.Target := ⟨name,a.file.initial⟩
    let o := output a.user c (result a.user target p)
    let log := PublisherCustody.trace s a.file a.events name p
    PrivateStage.Protected a.user a.writer log ∧
    (release s a.events c target p = none ∨ Protected k o) ∧
    ((submit s a.events c target p).advance = true →
      Linked t j q post k a o ∧
      (PrivateCleanup.Removed a.user (ManifestCustody.stage s log) ↔ p.first ≠ .missing)) := by
  dsimp only
  refine ⟨(PublisherCustody.closed ready name p).1,?_,?_⟩
  · cases h : release (session a pub scan clean) a.events c ⟨name,a.file.initial⟩ p with
    | none => exact .inl rfl
    | some pair => exact .inr (PublisherCapture.released ready (signed stored ready sent).1 h).2
  · intro next
    exact ⟨ManifestReceipt.linked stored ready sent (PublisherCapture.waited.mp next).2,
      PublisherCapture.deletion ready next⟩

theorem consent (stored : Stored k a)
    (ready : Ready (session a pub scan clean) a.key a.file a.events)
    (sent : attempt (session a pub scan clean) a.events t j q = some post)
    (next : (submit (session a pub scan clean) a.events c ⟨name,a.file.initial⟩ p).advance = true)
    (rank : QueueConsent.Wire → Nat) :
    QueueConsent.Checked rank (rank (.publisher post.body)) (QueueConsent.publisher post.payload) ∧
    QueueConsent.publisher post.payload = ⟨j.pin.authority,q.intent⟩ ∧
    (QueueConsent.publisher post.payload).fees.limits = q.components ∧
    ManifestSigning.Bound t j.pin k ∧
    Protected k (output a.user c (result a.user ⟨name,a.file.initial⟩ p)) := by
  have link := ((disclosure stored ready sent c name p).2.2 next).1
  exact ⟨.publisher link,QueueConsent.publisher_owner link⟩

/-- No read, cleanup, output or visibility hypothesis occurs here. -/
theorem reserved {n i : Nat} {draft : FeeDraft.Host n} {bill : FeeLimits.Bill} {before after : QueueStore.Store}
    (stored : Stored k a)
    (ready : Ready (session a pub scan clean) a.key a.file a.events)
    (sent : attempt (session a pub scan clean) a.events t j q = some post)
    (priced : FeeDraft.evaluate draft true post.payload.fee = some bill)
    (owner : FeeLedger.Owned (draft.layout bill) post.payload.registration.authority none)
    (valid : QueueStore.Valid before)
    (ok : QueueStore.reserve before i
      (QueueAuthority.account (draft.layout bill) draft.state draft.reserved bill) = some after) :
    ManifestSigning.Bound t j.pin k ∧
    ∃ h, after.live.lookup i = some h ∧ QueueSigner.Bound (draft.layout bill)
      j.pin.authority q.components h := by
  obtain ⟨_,_,bound,auth,payload,_⟩ := signed stored ready sent
  have checked := (FeeDraft.validated priced).limits
  rw [payload] at owner checked
  change FeeLimits.allowed q.intent.limits bill = true at checked
  rw [auth.1] at checked
  exact ⟨bound,QueueSigner.recorded valid ok (QueueSigner.authorized owner auth.2.1 checked)⟩

end SoraSwap.PublisherAuthorization
