/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochSigned
import SoraSwap.CodeRoutePublication

/-!
Trace each auction deposit, cancellation, payout or refund to its signer,
transaction creation time and browser deadlines. The observer and
the output scanner have different scopes. Keys and passwords are private in the observer model.
The scan also excludes the specified sensitive text in the checked bytes.
-/
namespace SoraSwap.CodeEpochOrigins
open AuctionPosted (Manager Applied Route At State Action Ready Retained)
open AssetPermit (Approval)
open MultiSigner (Step Row events journal)
open PostedHistory (Policy)
open SignerTimeline (Population Event)
open CanonicalRequest (Bytes Accepted signed)
open BrowserSubmission (Delivery)
open CodeEpochSigned (decode prepare)
open SharedObserver (Before)
open CodeRoutePublication (Safe)

/-- Read only a positive, canonically spelled transaction creation time
with the browser's fixed lifetime. This does not read the host slot. -/
def issued (body : Bytes) : Option Nat := do
  let fields := BodyCodec.decode body
  let time ← fields "creation_time_ms"
  let start ← time.toNat?
  guard (0 < start ∧ time = toString start ∧ fields "transaction_ttl_ms" = some (toString CallBudget.window))
  return start

theorem issued_iff {body : Bytes} {time : Nat} :
    issued body = some time ↔ 0 < time ∧
      BodyCodec.decode body "creation_time_ms" = some (toString time) ∧
      BodyCodec.decode body "transaction_ttl_ms" = some (toString CallBudget.window) := by
  constructor
  · intro ok
    obtain ⟨text,created,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨start,_,last⟩ := Option.bind_eq_some_iff.mp next
    simp only [guard,Option.bind_eq_bind] at last
    split at last <;> cases last
    rename_i h
    exact ⟨h.1,by rw [created,h.2.1],h.2.2⟩
  · rintro ⟨positive,created,ttl⟩
    simp [issued,created,ttl,positive,guard]

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n}
  {s v start finish : State n} {x : MultiSigner.Call n} {a : Approval n}
  {r : Route} {actor : Fin n} {id : Nat} {i : Action} {j : Nat} {req : Accepted}
  {xs l tail : List (Step p n)} {before after : List (Row n)} {row : Row n}
  {left right : List (Ledger.Op n)} {u w t : Ledger.State n} {delivery : Delivery (p.context j)}

structure Source (d : Policy n) (c : Manager n) (a : Approval n) (req : Accepted)
    (actor : Fin n) (r : Route) (id : Nat) (i : Action) (j : Nat) (delivery : Delivery (p.context j)) : Prop where
  release : SharedSafety.Released p a.ticket.key req j delivery
  evidence : WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery
  prepared : prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,id,i)
  account : delivery.prep.raw.scope.account = (d.users a.ticket.key).account
  resolved : d.resolve.account delivery.exchange.selected = some actor
  route : a.ticket.signature = r.signature
  phase : AuctionPosted.allowed c a.ticket.signature.root = true
  granted : c.assetOps a.ticket = true
  fields : CodeEpochSigned.Exact c a.ticket r id i
  target : delivery.prep.stable.target.address = c.address
  entry : delivery.prep.stable.target.entrypoint = a.ticket.method
  arguments : delivery.prep.payload = AssetPayload.encode a.ticket.args
  transaction : a.ticket.fields "transaction_payload_b64" =
    some (SignatureEncoding.encode delivery.prep.raw.payload)
  created : issued req.val.body = some delivery.prep.created
  positive : 0 < delivery.prep.created
  verified : delivery.prep.raw.beforeVerify < delivery.prep.created + CallBudget.window
  signedAt : delivery.prep.raw.beforeSign < delivery.prep.created + CallBudget.window
  sentAt : delivery.prep.raw.beforeSend < delivery.prep.created + CallBudget.window

theorem timing {sig : String} (codec : p.fields j = BodyCodec.decode)
    (request : req.val = delivery.sent.req) (bound : BrowserSubmission.Bound delivery sig) :
    issued req.val.body = some delivery.prep.created := by
  have created := bound.created
  have ttl := bound.ttl
  rw [bound.budget.2.1] at created
  rw [bound.budget.2.2.2.1] at ttl
  have fields : BodyCodec.decode req.val.body = (p.context j).fields delivery.sent.req.body := by
    rw [request,← codec]; rfl
  simp [issued,fields,created,guard,bound.budget.2.2.1,ttl]

theorem source
    (codec : p.fields j = BodyCodec.decode)
    (receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req)
    (app : Applied d c s x v a r actor id i) (read : AuctionPosted.read c a.ticket r = some (id,i))
    (release : SharedSafety.Released p a.ticket.key req j delivery) :
    Source (p := p) d c a req actor r id i j delivery := by
  have evidence := WriterKey.signedBy receipt.decoded release codec
  obtain ⟨_,bound,_⟩ := evidence.messages
  obtain ⟨who,prepared⟩ := CodeEpochSigned.prepared (c := c) (ρ := d.resolve) evidence.preparation
  have fields : (p.context j).fields delivery.sent.req.body = a.ticket.fields := by
    rw [← evidence.request,← receipt.request]
    exact congrFun codec _
  obtain ⟨_,_,_,_,approval⟩ := app.approved
  have entry := bound.entry
  have target := bound.address
  have payload := bound.payload
  have tx := bound.transaction
  rw [fields] at tx
  rw [fields,approval.valid.entry] at entry
  rw [fields,app.address] at target
  rw [fields,← (CodeEpochSigned.payload app).2.1] at payload
  refine ⟨release,evidence,prepared.trans (CodeEpochSigned.parsed app read),who,
    by rw [bound.selected,who]; exact CodeEpochSigned.account app,
    app.signature,CodeEpochSigned.allowed app,app.granted,CodeEpochSigned.payload app,
    (Option.some.inj target).symm,(Option.some.inj entry).symm,payload.symm,tx,
    timing codec evidence.request bound,bound.budget.2.2.1,?_,?_,?_⟩
  all_goals rw [← bound.budget.2.1,← bound.budget.2.2.2.1]
  · exact bound.verifyTime
  · exact bound.signTime
  · exact bound.sendTime

/-- An exiting user's original browser payload encodes only the
global name. Epoch, settlement index and proceeds come from the book. -/
theorem exitPayload (app : Applied d c s x v a r actor id i)
    (exit : i = .cancel ∨ i = .settle)
    (sent : Source (p := p) d c a req actor r id i j delivery) :
    delivery.prep.payload = AssetPayload.encode [("order_id",c.name id)] ∧
      c.identify (c.name id) = some id := by
  rw [sent.arguments,CodeEpochSigned.orderOnly app exit]
  exact ⟨rfl,app.key.2⟩

theorem agree {k : Nat} {other : Delivery (p.context k)}
    (left : Source (p := p) d c a req actor r id i j delivery)
    (right : Source (p := p) d c a req actor r id i k other) :
    p.secret j = p.secret k ∧ p.verification j = p.verification k ∧
    delivery.prep.created = other.prep.created ∧ delivery.prep.payload = other.prep.payload ∧
    delivery.prep.raw.payload = other.prep.raw.payload ∧
    delivery.prep.raw.scope.account = other.prep.raw.scope.account ∧
    delivery.prep.stable.target = other.prep.stable.target := by
  refine ⟨left.evidence.same.symm.trans right.evidence.same,
    left.evidence.publicKey.symm.trans right.evidence.publicKey,
    Option.some.inj (left.created.symm.trans right.created),
    left.arguments.trans right.arguments.symm,
    SignatureEncoding.encode_injective (Option.some.inj (left.transaction.symm.trans right.transaction)),
    left.account.trans right.account.symm,?_⟩
  have addr := left.target.trans right.target.symm
  have name := left.entry.trans right.entry.symm
  cases h : delivery.prep.stable.target
  cases k : other.prep.stable.target
  rw [h,k] at addr name
  congr

/-- At every event cutoff, the exact signing message is obtainable
iff a corresponding browser submission has already occurred. -/
theorem available (codec : ∀ k, p.fields k = BodyCodec.decode)
    (receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req)
    (secure : SharedSafety.Secure xs l tail t a.ticket.key req)
    (app : Applied d c s x v a r actor id i) (read : AuctionPosted.read c a.ticket r = some (id,i)) (cut : Nat) :
    Before (events xs) cut (.signature a.ticket.key (signed (p.sha a.ticket.key) req.val)) ↔
      ∃ k msg, Event.send k (.browser msg) ∈ (events xs).take cut ∧
        Source (p := p) d c a req actor r id i k msg := by
  rw [secure.all]
  constructor
  · rintro ⟨k,msg,hit,sent⟩
    exact ⟨k,msg,hit,source (codec k) receipt app read sent⟩
  · rintro ⟨k,msg,hit,proof⟩
    exact ⟨k,msg,hit,proof.release⟩

abbrev Chunks := List (Bool × Bytes)

/-- A passing scan of these bytes and this event log covers both the
charged account and the releasing profile, including across chunks. -/
def Protected (xs : List (Step p n)) (k j : Nat) (delivery : Delivery (p.context j))
    (codecs : ResponseTokens.Codecs) (creds : ClientEcho.Credentials) (texts : List String)
    (idle : List Nat) (files : Chunks) :=
  let raw := (files.map Prod.snd).flatten
  Safe p k codecs texts raw ∧ Safe p j codecs texts raw ∧
  (∀ id, CredentialBinding.Uses (events xs) id ∨ id ∈ idle → Safe p id codecs texts raw) ∧
  (∀ cut id, ¬ Before (events xs) cut (.password id) ∧ ¬ Before (events xs) cut (.key id)) ∧
  ∀ (parse : Bytes → Option String) prod first second key user out,
    KeyContinuity.Loaded parse prod first second key delivery →
    KeyContinuity.SameClock first second → KeyContinuity.Published user key out →
    creds.privateKey = parse first.raw →
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) = some (p.secret k) ∧
    ∀ stream ∈ [raw,OutputEscapes.decode raw],
      ¬ List.IsInfix (KeyContinuity.written out) stream ∧
      ¬ List.IsInfix (SigningBoundary.der (p.secret k)) stream

theorem protectedOutput {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
    {idle : List Nat} {texts : List String} {files : Chunks}
    (receipt : WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req)
    (early : SharedSafety.Earliest l a.ticket.key req j delivery)
    (sent : Source (p := p) d c a req actor r id i j delivery)
    (pass : PrivateCoverage.scan codecs creds (events xs) idle texts files = true) :
    Protected xs a.ticket.key j delivery codecs creds texts idle files := by
  obtain ⟨complete,safe⟩ := PrivateCoverage.scan_iff.mp pass
  have profile (id : Nat) (h : CredentialBinding.Uses (events xs) id ∨ id ∈ idle) :
      Safe p id codecs texts (files.map Prod.snd).flatten :=
    ⟨PrivateCoverage.signer pass h,PrivateCoverage.signer_text pass h,
      fun _ hit _ live choices => PrivateCoverage.sensitive pass hit live choices⟩
  have covered (id : Nat) (msg : BrowserSubmission.Event (p.context id))
      (seen : Event.send id msg ∈ events l) :
      Safe p id codecs texts (files.map Prod.snd).flatten := by
    have used : CredentialBinding.Uses (events xs) id := by
      refine .inl ⟨msg,?_⟩
      rw [receipt.history]
      simpa [events] using Or.inl (b := Event.send id msg ∈ events tail) seen
    exact profile id (.inl used)
  obtain ⟨direct,_,hit,_⟩ := receipt.browser
  obtain ⟨_,_,split,_⟩ := early.2
  refine ⟨covered _ (.browser direct) hit,covered j (.browser delivery) (by rw [split]; simp),profile,?_,?_⟩
  · intro cut id
    rw [SharedObserver.password,SharedObserver.key]
    refine ⟨fun h => (complete.1 id).2 (List.mem_of_mem_take h),?_⟩
    rintro ⟨k,_,h⟩
    exact (complete.1 k).1 (List.mem_of_mem_take h)
  · intro parse prod first second key user out loaded clock published config
    obtain ⟨bound,_,excluded⟩ :=
      WriterKey.protectedOutput sent.evidence loaded clock published config safe
    exact ⟨bound,excluded⟩

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor id i j delivery,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      Applied d c s x v a r actor id i ∧
      At c start s (MultiSigner.ledger start.ledger l) ∧ At c start v t ∧ Retained v finish ∧
      CodeEpochSigned.Paid c s v finish a.ticket actor left row.op right r id i ∧
      AuctionPosted.read c a.ticket r = some (id,i) ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,id,i) ∧
      CodeEpochSigned.restore d.users c d.resolve a.ticket.key req.val =
        some (c.now a.ticket,actor,r,id,i) ∧
      SharedSafety.Earliest l a.ticket.key req j delivery ∧
      Source (p := p) d c a req actor r id i j delivery ∧
      (∀ cut, Before (events xs) cut (.signature a.ticket.key (signed (p.sha a.ticket.key) req.val)) ↔
        ∃ k msg, Event.send k (.browser msg) ∈ (events xs).take cut ∧
          Source (p := p) d c a req actor r id i k msg) ∧
      CodeEpochSigned.Position d c start s v finish l x tail left row.op right u w ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        Protected xs a.ticket.key j delivery codecs creds texts idle files := by
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,id,i,receipt,secure,⟨j,delivery,early,_⟩,app,
    prior,post,later,_,decoded,_,_,read,restored,paid,position⟩ :=
    CodeEpochSigned.atRow directory accepted codec initial scanned split
  have sent := source (codec j) receipt app read early.1
  exact ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,id,i,j,delivery,receipt,secure,app,prior,post,later,paid,
    read,decoded,restored,early,sent,available codec receipt secure app read,position,
    fun _ _ _ _ _ pass => protectedOutput receipt early sent pass⟩

end SoraSwap.CodeEpochOrigins
