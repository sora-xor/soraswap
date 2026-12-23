/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionDelivery

/-! A shortened diagnostic hides the two reason strings in the returned
report when both original rows exceed budget. A full rejection carries
the chosen reason in clear. Publisher output screening is separate. -/
namespace SoraSwap.RejectionPrivacy

open RejectionOutput (Terminal Report row publish complete)
open RejectionDelivery (Observation Bound Linked Posted outcome)
open RejectionBudget (fits)
open SigningFiles (Bytes)

variable {n : Nat} {r : Terminal} {z : Observation n} {y : Report n}

def diagnostic (r : Terminal) (actual : Nat) (first second : String) : Terminal :=
  {r with original := first, replacement := second, sizes := {r.sizes with actual := actual}}

theorem hidden {len : Nat} (large : fits r.reservation.budget r.sizes.actual = false)
    (other : fits r.reservation.budget len = false)
    (a b : String) (change : Bool) (fee : Option RejectionReceipt.Receipt) :
    row r change fee = row (diagnostic r len a b) change fee := by
  simp only [row, diagnostic]
  by_cases valid : r.validStructure = true
  · simp only [valid,ite_true]
    exact RejectionBudget.omitted (z' := {r.sizes with actual := len}) large other rfl rfl _ _
  · simp [valid]

theorem published {len : Nat} (large : fits r.reservation.budget r.sizes.actual = false)
    (other : fits r.reservation.budget len = false) (a b : String)
    (x : RejectionSource.Source) (s : Ledger.State n) (d : RejectionOverlay.Decision n) :
    publish x r s d = publish x (diagnostic r len a b) s d := by
  cases d with
  | abort => rfl
  | discard c => rw [publish,publish,hidden large other a b]
  | funded p => rw [publish,publish,hidden large other a b]; rfl

theorem confidential {len : Nat}
    (large : fits z.terminal.reservation.budget z.terminal.sizes.actual = false)
    (other : fits z.terminal.reservation.budget len = false) (a b : String) :
    outcome z = outcome {z with terminal := diagnostic z.terminal len a b} := by
  simp only [outcome,complete]
  split
  · rfl
  · exact published large other a b _ _ _

theorem visible {change : Bool} {fee : Option RejectionReceipt.Receipt}
    {o : RejectionBudget.Output RejectionReceipt.Receipt}
    (ok : row r change fee = some o) :
    (o.detail = .original (if change then r.replacement else r.original) ↔
      fits r.reservation.budget r.sizes.actual) ∧
    (o.detail = .omitted ↔ fits r.reservation.budget r.sizes.actual = false) := by
  unfold row at ok
  split at ok
  · have spec := RejectionBudget.receipt ok
    grind
  · contradiction

theorem authorized (ok : Bound z y) {recd : RejectionMeter.Record} (h : y.controller = some recd) :
    recd.authority = z.source.authority ∧ recd.controller = z.publicController := by
  rcases (RejectionDelivery.reported ok).2 with no | ⟨_,paid⟩
  · rw [no.2.1] at h; contradiction
  exact (RejectionDelivery.credential ok paid).2.2.1 recd h

theorem custody {tools : ManifestSigning.Tools} {j : ManifestSigning.Job} {post : ManifestSigning.Post}
    {q : ManifestFees.Quote} {a : KeyCustody.Staged} {k : SigningBoundary.Seed}
    {o : ManifestReceipt.Output} (link : ManifestReceipt.Linked tools j q post k a o)
    (ok : Linked z y) (who : z.source.authority = post.payload.registration.authority)
    (intent : z.source.intent = post.payload.fee) (key : z.publicController = post.witness.val) :
    ManifestReceipt.Protected k o ∧ ManifestSigning.Bound tools j.pin k ∧ Bound z y ∧
    ∀ recd, y.controller = some recd →
      recd.authority = j.pin.authority ∧ recd.controller = (tools.derive k).val := by
  have sent := ManifestSigning.submitted.mpr ⟨k,link.file,link.sent⟩
  obtain ⟨valid,id,_⟩ := RejectionDelivery.publisher sent ok who intent
  refine ⟨link.guards,link.authority,valid,?_⟩
  intro recd h
  simpa [id,key,link.witness] using authorized valid h

theorem browser {c : SignedCalls.Context} {profile : IdSyntax.Profile} {chain : UInt16}
    {d : BrowserSubmission.Delivery c} {t : AssetIntent.Ticket} {vs : AssetValues.Values}
    {sig : String} {image fee : Bytes} {args : Option Bytes}
    (signed : PayloadReceipt.Signed profile chain d t vs sig image args fee)
    (ok : Linked z y) (who : z.source.authority = FeeDelivery.authority d)
    (intent : z.source.intent = FeeBrowser.decoded d.exchange.draft.payload)
    (key : z.publicController = (EdPublic.derive c.sk).val) :
    Bound z y ∧ ∀ recd, y.controller = some recd →
      recd.authority = AccountHeader.identifier recd.controller ∧
      recd.controller = (EdPublic.derive c.sk).val := by
  obtain ⟨valid,id,_⟩ := RejectionDelivery.browser signed ok who intent
  refine ⟨valid,?_⟩
  intro recd h
  obtain ⟨payer,pubkey⟩ := authorized valid h
  rw [payer,pubkey,key,id]
  exact ⟨rfl,rfl⟩

end SoraSwap.RejectionPrivacy
