/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueMixed

/-! Read fee authority and limits from a signed browser transaction or
manifest registration. The observer supplies a faithful mapping from
signed wire records to the queue's ordered identifiers. The manifest
scan covers the checked publisher output for this attempt. -/
namespace SoraSwap.QueueConsent

open SigningFiles (Bytes)
open ManifestFees (Intent total)
open BrowserSubmission (Delivery)
open QueueMixed (Entry)
open ManifestSigning (Post Tools Job)

inductive Wire where
  | browser (raw : Bytes) (signature : String)
  | publisher (body : Bytes)

structure Statement where
  owner : Bytes
  fees : Intent

def browser (raw : Bytes) : Statement :=
  ⟨(CallPayload.restore raw).authority,FeeBrowser.decoded raw⟩

def publisher (p : ManifestSigning.Payload) : Statement :=
  ⟨p.registration.authority,p.fee⟩

inductive Checked (rank : Wire → Nat) : Nat → Statement → Prop
  | browser {c : SignedCalls.Context} {p : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
      {t : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String} {image fee : Bytes}
      {args : Option Bytes} :
      PayloadReceipt.Signed p chain d t vs sig image args fee →
      Checked rank (rank (.browser d.exchange.draft.payload sig)) (browser d.exchange.draft.payload)
  | publisher {tools : Tools} {job : Job} {q : ManifestFees.Quote} {post : Post}
      {k : SigningBoundary.Seed} {file : KeyCustody.Staged} {out : ManifestReceipt.Output} :
      ManifestReceipt.Linked tools job q post k file out →
      Checked rank (rank (.publisher post.body)) (publisher post.payload)

abbrev Table := Nat → Option Statement

variable {n : Nat}

def record (x : QueuePayers.Row n) : Statement := ⟨x.who,x.intent⟩

def Matches (rank : Wire → Nat) (book : Table) : Entry n → Prop
  | .direct x => book x.id = some (record x) ∧ Checked rank x.id (record x)
  | .program _ _ => True

def cap (who a : Bytes) (s : Statement) :=
  if s.owner = who then total a s.fees.limits else 0

def limit (book : Table) (who a : Bytes) : Entry n → Nat
  | .direct x => ((book x.id).map (cap who a)).getD 0
  | .program _ _ => 0

variable {rank : Wire → Nat} {j : Nat} {v : Statement}

theorem payer (ok : Checked rank j v) : v.fees.sponsor = none ∧ ManifestFees.Canonical v.fees.limits := by
  cases ok with
  | browser signed => exact ⟨rfl,(FeeBrowser.recover signed).2.2.2⟩
  | publisher linked =>
    rw [linked.payload,linked.exactFees.1]
    exact ⟨rfl,linked.exactFees.2.1⟩

theorem browser_owner {c : SignedCalls.Context} {p : IdSyntax.Profile} {chain : UInt16}
    {d : Delivery c} {t : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String}
    {image fee : Bytes} {args : Option Bytes}
    (signed : PayloadReceipt.Signed p chain d t vs sig image args fee) :
    browser d.exchange.draft.payload =
      ⟨AccountHeader.identifier (EdPublic.derive c.sk).val,
        ⟨none,some d.prep.stable.gas,FeeBrowser.limits d.prep.stable.fee⟩⟩ ∧
    browser d.exchange.localPayload = browser d.exchange.draft.payload := by
  obtain ⟨decoded,same,_⟩ := FeeBrowser.recover signed
  have owner : FeeDelivery.authority d = AccountHeader.identifier (EdPublic.derive c.sk).val := by
    rw [FeeDelivery.authority,← signed.linked.submitted,CallPayload.recovered signed.linked.fits]
    exact signed.owner
  unfold FeeDelivery.authority at owner
  rw [browser,decoded,owner,browser,same,decoded,← signed.linked.localBytes]
  rw [← signed.linked.submitted] at owner
  rw [owner]
  exact ⟨rfl,rfl⟩

theorem publisher_owner {tools : Tools} {job : Job} {q : ManifestFees.Quote} {post : Post}
    {k : SigningBoundary.Seed} {file : KeyCustody.Staged} {out : ManifestReceipt.Output}
    (linked : ManifestReceipt.Linked tools job q post k file out) :
    publisher post.payload = ⟨job.pin.authority,q.intent⟩ ∧
    (publisher post.payload).fees.limits = q.components ∧
    ManifestSigning.Bound tools job.pin k ∧ ManifestReceipt.Protected k out := by
  rw [linked.payload,linked.exactFees.1]
  exact ⟨rfl,rfl,linked.authority,linked.guards⟩

theorem visible {book : Table} {x : QueuePayers.Row n} (ok : Matches rank book (.direct x))
    (who a : Bytes) :
    limit book who a (.direct x) =
      if x.who = who then total a x.intent.limits else 0 := by
  simp [limit,ok.1,record,cap]

def directIds (xs : List (Entry n)) :=
  xs.filterMap fun e => match e with
    | .direct x => some x.id
    | .program _ _ => none

def ceiling (book : Table) (who a : Bytes) (i : Nat) :=
  ((book i).map (cap who a)).getD 0

theorem totals (book : Table) (who a : Bytes) (xs : List (Entry n)) :
    (xs.map (limit book who a)).sum = ((directIds xs).map (ceiling book who a)).sum := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases e <;> simp [directIds,limit,ceiling]

theorem same {left right : Table} {xs ys : List (Entry n)} {who a : Bytes}
    (ids : (directIds xs).Perm (directIds ys))
    (visible : ∀ i ∈ directIds xs, ceiling left who a i = ceiling right who a i) :
    (xs.map (limit left who a)).sum = (ys.map (limit right who a)).sum := by
  rw [totals,totals,List.map_congr_left visible]
  exact QueueRows.sum_perm (ids.map _)

end SoraSwap.QueueConsent
