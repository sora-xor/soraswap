/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserDisclosure
import SoraSwap.BrowserHistory

/-!
What can be derived by pooling ideal signing observations across accounts?
The observer already knows every ordinary byte string. Secrets and signatures
are typed atoms. For successful estimated browser submissions reconstruct the
two signed messages from the explicit public fields, signatures and network.
Other signing software and transactions without a completed HTTP call must
supply their own signed messages. This is a statement about the symbolic
model, with no assumption of exclusive access to the signer.
-/
namespace SoraSwap.BrowserKnowledge

open SignerIsolation (World Known Item Bytes)
open SignedCalls (Context)
open BrowserSubmission (Event)
open BrowserDisclosure (Public visible released publish)
open DetachedSigning.Projection (digest)

variable {c : Context}

/-- Outside the browser flow, retain just the signed messages. For a
    browser delivery the network bytes are an additional public input
    because they are included in the HTTP signature preimage. -/
inductive Output
  | browser (network : Bytes) (fields : Public) (signatures : String × String)
  | external (http : Bytes) (transaction : Option Bytes)

def output : Event c → Output
  | .browser d => .browser d.sent.req.network (visible d) (released d)
  | .other event => .external (CanonicalRequest.signed c.sha event.req)
      (event.transaction.map fun x => x.draft.signingMessage)

def messages (json : Submission.Fields → Bytes) (sha blake : Bytes → Bytes) :
    Output → Bytes × Option Bytes
  | .browser network fields signatures =>
    let request : CanonicalRequest.Request :=
      ⟨network, Submission.post, Submission.callPath, [], (publish json fields signatures).body,
        fields.timestamp, fields.nonce⟩
    (CanonicalRequest.signed sha request, some (digest blake fields.transaction))
  | .external http transaction => (http, transaction)

theorem recover (event : Event c) :
    messages c.json c.sha c.blake (output event) =
      (CanonicalRequest.signed c.sha event.project.req,
       event.project.transaction.map fun x => x.draft.signingMessage) := by
  cases event with
  | other => rfl
  | browser d =>
    have eq := (Privacy.reaches_signing ..).mp ((Privacy.reaches_submission ..).mp d.gates).1
    have tx : d.exchange.draft.signingMessage = digest c.blake (visible d).transaction := by
      rw [d.draft]
      exact eq.2.2.1
    have body : (publish c.json (visible d) (released d)).body = d.sent.req.body :=
      congrArg (fun w => w.body) (BrowserDisclosure.reconstruct d).symm
    simp only [output, messages, body, Event.project, SignedCalls.Event.transaction,
      Option.map_some, BrowserSubmission.Delivery.sent, tx]
    rfl

structure Releases where
  outputs : List Output
  extra : List Bytes

def view (events : List (Event c)) (extra : SignedCalls.Extra c) : Releases :=
  ⟨events.map output, extra.map fun x => x.draft.signingMessage⟩

def Released (json : Submission.Fields → Bytes) (sha blake : Bytes → Bytes)
    (v : Releases) (m : Bytes) : Prop :=
  m ∈ v.extra ∨ ∃ out ∈ v.outputs,
    (messages json sha blake out).1 = m ∨ (messages json sha blake out).2 = some m

variable {w : World (digest c.blake)} {k : Nat}
  {events : List (Event c)} {extra : SignedCalls.Extra c}

/-- Preserve both directions. The signature set includes detached
    transactions even if no HTTP signature was released. -/
theorem signature (complete : w.history k = BrowserSubmission.history events extra) (m : Bytes) :
    Known w (.signature k m) ↔ w.exposedKey k ∨
      Released c.json c.sha c.blake (view events extra) m := by
  rw [SignerIsolation.signature_iff, complete]
  apply or_congr_right
  unfold Released view BrowserSubmission.history SignedCalls.history
  simp only [List.mem_append, List.mem_map, List.mem_filterMap]
  constructor
  · rintro (⟨r,⟨event,⟨x,hx,rfl⟩,rfl⟩,eq⟩ | ⟨ex,mem,eq⟩)
    · refine .inr ⟨output x,⟨x,hx,rfl⟩,?_⟩
      rw [recover]
      exact .inl (eq.trans x.project.message).symm
    · rcases mem with ⟨event,⟨x,hx,rfl⟩,tx⟩ | more
      · refine .inr ⟨output x,⟨x,hx,rfl⟩,?_⟩
        rw [recover,tx]
        exact .inr (congrArg some eq.symm)
      · exact .inl ⟨ex,more,eq.symm⟩
  · rintro (⟨ex,mem,rfl⟩ | ⟨_,⟨x,hx,rfl⟩,ok⟩)
    · exact .inr ⟨ex,.inr mem,rfl⟩
    rw [recover] at ok
    rcases ok with http | tx
    · exact .inl ⟨x.project.record,⟨_,⟨x,hx,rfl⟩,rfl⟩,http.symm.trans x.project.message.symm⟩
    · obtain ⟨ex,accepted,eq⟩ := Option.map_eq_some_iff.mp tx
      exact .inr ⟨ex,.inl ⟨_,⟨x,hx,rfl⟩,accepted⟩,eq.symm⟩

/-- Public signing algorithms and inputs can vary per account. This
    record has no secret key, password, verification result or tool. -/
structure Profile where
  json : Submission.Fields → Bytes
  sha : Bytes → Bytes
  blake : Bytes → Bytes
  releases : Releases

def profile (events : List (Event c)) (extra : SignedCalls.Extra c) : Profile :=
  ⟨c.json,c.sha,c.blake,view events extra⟩

def Profile.contains (p : Profile) := Released p.json p.sha p.blake p.releases

/-- Each account supplies its own complete record. Distinct signers
    need not use the same keys, codecs, flags or browser software. -/
inductive Describes : {hash : Bytes → Bytes} → Protocol.History hash → Profile → Prop
  | record {c : Context} (events : List (Event c)) (extra : SignedCalls.Extra c) :
      Describes (BrowserSubmission.history events extra) (profile events extra)

variable {hash hash' : Bytes → Bytes} {a : World hash} {b : World hash'}
  {profiles : Nat → Profile}

theorem described {p : Profile} (ok : Describes (a.history k) p) (m : Bytes) :
    Known a (.signature k m) ↔ a.exposedKey k ∨ p.contains m := by
  generalize eq : a.history k = h at ok
  cases ok with
  | record events extra => exact signature eq m

/-- Capabilities for arbitrary pairs, including mixed-user terms. No
    arbitrary data secrecy follows from this model of ideal atoms. -/
def observable (keys passwords : Nat → Prop) (publicLogs : Nat → Profile) : Item → Prop
  | .data _ => True
  | .key k => keys k
  | .password p => passwords p
  | .signature k m => keys k ∨ (publicLogs k).contains m
  | .pair x y => observable keys passwords publicLogs x ∧ observable keys passwords publicLogs y

theorem pooled (complete : ∀ k, Describes (a.history k) (profiles k)) (x : Item) :
    Known a x ↔ observable a.exposedKey a.exposedPassword profiles x := by
  induction x with
  | data => exact ⟨fun _ => trivial,fun _ => .data _⟩
  | key => exact SignerIsolation.key_iff
  | password => exact SignerIsolation.password_iff
  | signature k m => exact described (complete k) m
  | pair x y l r =>
    exact ⟨fun h => ⟨l.mp (.left h),r.mp (.right h)⟩,
      fun h => .pair (l.mpr h.1) (r.mpr h.2)⟩

/-- Compare two populations, allowing unrelated histories and exposures.
    Only accounts mentioned in the queried item need agree. -/
def agreed (a : World hash) (b : World hash') (left right : Nat → Profile) : Item → Prop
  | .data _ => True
  | .key k => a.exposedKey k ↔ b.exposedKey k
  | .password p => a.exposedPassword p ↔ b.exposedPassword p
  | .signature k _ => (a.exposedKey k ↔ b.exposedKey k) ∧
                        (¬ a.exposedKey k → left k = right k)
  | .pair x y => agreed a b left right x ∧ agreed a b left right y

theorem independent {right : Nat → Profile}
    (leftLog : ∀ k, Describes (a.history k) (profiles k))
    (rightLog : ∀ k, Describes (b.history k) (right k)) (x : Item)
    (same : agreed a b profiles right x) : Known a x ↔ Known b x := by
  rw [pooled leftLog, pooled rightLog]
  induction x with
  | pair _ _ l r => exact and_congr (l same.1) (r same.2)
  | data => exact Iff.rfl
  | signature k m =>
    obtain ⟨keys,logs⟩ := same
    change (a.exposedKey k ∨ (profiles k).contains m) ↔
      (b.exposedKey k ∨ (right k).contains m)
    rw [← keys]
    by_cases leak : a.exposedKey k
    · simp [leak]
    · rw [logs leak]
  | _ => exact same

open SignedHistory (Channel Tagged Call log amount)
open AssetAccess (approved)
open AssetTrace (Mapped Attributed execute)
open Ledger (State debit credit)

variable {ch : Channel c}
  {entries : List AssetAccess.Entry}

/-- Only a matching HTTP preimage counts. No transaction-only output
    can satisfy this test, even if another application signed it. -/
def Matches (events : List (Event c)) (r : CanonicalRequest.Accepted) : Prop :=
  ∃ out ∈ events.map output,
    (messages c.json c.sha c.blake out).1 = CanonicalRequest.signed c.sha r.val

theorem request (full : ch.events = events.map Event.project) (r : CanonicalRequest.Accepted) :
    Known ch.world (.signature ch.key (CanonicalRequest.signed c.sha r.val)) ↔
      ch.world.exposedKey ch.key ∨ Matches events r := by
  rw [SignedCalls.known_iff ch.complete, full]
  apply or_congr_right
  constructor
  · rintro ⟨_,mem,eq⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    refine ⟨output x, List.mem_map_of_mem hx, ?_⟩
    rw [recover]
    exact eq.symm
  · rintro ⟨_,mem,eq⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    rw [recover] at eq
    exact ⟨x.project,List.mem_map_of_mem hx,eq.symm⟩

/-- The complete HTTP output list suffices to bound a user's losses
    without excluding hash collisions or assuming that tags prevent
    replays. An observed match can itself be due to a collision. -/
def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n c} (ch : Channel c) (events : List (Event c)) (s : State n) (xs : List (Call n)),
    ch.events = events.map Event.project → Mapped entries (xs.map Call.inv) → Tagged ch xs →
    ¬ ch.world.exposedKey ch.key →
    (¬ Known ch.world (.key ch.key)) ∧
    (∀ row ∈ log s xs, Attributed entries row.entry row.op ∧
      ∀ r, row.tag = some r → Matches events r ∧
        (SignedHistory.Collision ch r ∨ BrowserHistory.Elsewhere events r ∨
          BrowserHistory.FromBrowser ch events row.entry r)) ∧
    ∀ asset user, (∀ row ∈ log s xs, ∀ r, row.tag = some r → row.op.asset = asset →
      credit user row.op.action < debit user row.op.action → ¬ Matches events r) →
      s.balance asset user ≤ (execute s (xs.map Call.inv)).balance asset user +
        amount false true asset user (log s xs)

theorem checked (pass : approved entries) : Checked entries := by
  intro n c ch events s xs full mapped tagged safe
  obtain ⟨loss,records⟩ := BrowserHistory.checked pass ch events s xs full mapped tagged
  have seen (row) (mem : row ∈ log s xs) r (tag : row.tag = some r) : Matches events r := by
    obtain ⟨before,after,split⟩ := List.append_of_mem mem
    obtain ⟨prior,x,later,_,_,_,_,_,calls,same,_⟩ := SignedHistory.occurrence split
    have used : x ∈ xs := by rw [calls]; simp
    have routed := tagged x used r (same.symm.trans tag)
    exact ((request full r).mp routed.2.1).resolve_left safe
  refine ⟨fun h => safe (SignerIsolation.key_iff.mp h),?_,?_⟩
  · intro row mem
    obtain ⟨attr,why⟩ := records row mem
    exact ⟨attr,fun r tag => ⟨seen row mem r tag,(why r tag).resolve_left safe⟩⟩
  · intro asset user excluded
    apply Nat.le_of_not_lt
    intro drop
    obtain ⟨row,mem,r,tag,coin,spent,_⟩ := loss asset user drop
    exact excluded row mem r tag coin spent (seen row mem r tag)

end SoraSwap.BrowserKnowledge
