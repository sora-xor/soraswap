/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueAuthority
import SoraSwap.FeeDelivery

/-! From a signed browser or manifest intent to a held account bucket.
The observed slot mapping must resolve the signed authority. Storage
for the manifest is a separate body payment. No key bytes are needed
in the charge map to enforce the fee ceiling. -/
namespace SoraSwap.QueueSigner

open SigningFiles (Bytes)
open QueueRows (Hold keys cost)
open QueueStore (Store reserve Valid)
open QueueAuthority (account key)
open FeeLedger (Layout Owned)
open FeeLimits (Bill)
open FeeDraft (components)
open ManifestFees (Canonical Charge)
open FeeFunding (Reserve bucket slot)
open BrowserSubmission (Delivery)

variable {n : Nat}

def Bound (l : Layout n) (who : Bytes) (limits : List Charge) (h : Hold) :=
  ∀ k ∈ keys h, ∃ a w, k = key a w ∧ l.owner w = who ∧
    cost h k ≤ bucket l a w limits

variable {l : Layout n} {r : Reserve n} {s : Ledger.State n} {b : Bill} {who : Bytes}
  {p u : Store} {i : Nat} {ls : List Charge}

theorem amount (l : Layout n) (a : Bytes) (w : Fin n) (b : Bill) :
    bucket l a w (components b) = FeeLedger.paid l none b a w := by
  unfold components FeeLimits.row
  split <;> split <;> simp [bucket,slot,FeeLimits.part,FeeLedger.paid,FeeLedger.storage] <;> grind

theorem authorized {pin : Option FeeLedger.Storage} (owner : Owned l who pin)
    (canonical : Canonical ls) (allowed : FeeLimits.allowed ls b) :
    Bound l who ls (account l s r b).charges := by
  intro k mem
  obtain ⟨x,_,rfl⟩ := QueueAuthority.only k mem
  refine ⟨_,_,rfl,?_,?_⟩
  · cases x.kind
    · exact owner.2.2
    · exact owner.2.1
  · rw [QueueAuthority.amount,amount]
    exact FeeFunding.spent canonical allowed l _ _

theorem recorded (valid : Valid p) (ok : reserve p i (account l s r b) = some u)
    (bound : Bound l who ls (account l s r b).charges) :
    ∃ h, u.live.lookup i = some h ∧ Bound l who ls h :=
  ⟨_,by simp [(QueueStore.posted valid ok).2],bound⟩

variable {c : SignedCalls.Context} {profile : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
  {ticket : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String} {image fee : Bytes}
  {args : Option Bytes} {draft : FeeDraft.Host n}

theorem browser (signed : PayloadReceipt.Signed profile chain d ticket vs sig image args fee)
    (priced : FeeDraft.evaluate draft true (FeeBrowser.decoded d.exchange.draft.payload) = some b)
    (owner : Owned (draft.layout b) (FeeDelivery.authority d) none)
    (valid : Valid p)
    (ok : reserve p i (account (draft.layout b) draft.state draft.reserved b) = some u) :
    FeeBrowser.Authentic d.prep.stable.fee ∧
    ∃ h, u.live.lookup i = some h ∧ Bound (draft.layout b)
      (AccountHeader.identifier (EdPublic.derive c.sk).val) (FeeBrowser.limits d.prep.stable.fee) h := by
  obtain ⟨eq,_,auth,canonical⟩ := FeeBrowser.recover signed
  have approved := (FeeDraft.validated priced).limits
  have binding : FeeDelivery.authority d = AccountHeader.identifier (EdPublic.derive c.sk).val := by
    rw [FeeDelivery.authority,← signed.linked.submitted,CallPayload.recovered signed.linked.fits]
    exact signed.owner
  rw [binding] at owner
  rw [eq] at canonical approved
  exact ⟨auth,recorded valid ok (authorized owner canonical approved)⟩

theorem publisher {t : ManifestSigning.Tools} {j : ManifestSigning.Job}
    {post : ManifestSigning.Post} {q : ManifestFees.Quote} {k : SigningBoundary.Seed}
    {a : KeyCustody.Staged} {o : ManifestReceipt.Output}
    (link : ManifestReceipt.Linked t j q post k a o)
    (priced : FeeDraft.evaluate draft true post.payload.fee = some b)
    (owner : Owned (draft.layout b) post.payload.registration.authority none)
    (valid : Valid p)
    (ok : reserve p i (account (draft.layout b) draft.state draft.reserved b) = some u) :
    ManifestReceipt.Protected k o ∧ ManifestSigning.Bound t j.pin k ∧
    ∃ h, u.live.lookup i = some h ∧ Bound (draft.layout b) j.pin.authority q.components h := by
  obtain ⟨allowed,_,_,payload,_⟩ := ManifestSigning.accepted link.sent
  have checked := (FeeDraft.validated priced).limits
  rw [payload] at owner checked
  change FeeLimits.allowed q.intent.limits b = true at checked
  rw [allowed.1] at checked
  exact ⟨link.guards,link.authority,recorded valid ok (authorized owner allowed.2.1 checked)⟩

end SoraSwap.QueueSigner
