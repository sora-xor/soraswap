/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmTicket
import SoraSwap.FarmClock
import SoraSwap.WriterKey

/-!
A committed farm transfer has one caller, named action and browser
preparation under the charged profile's directory. The signed HTTP
timestamp and nonce are distinct from the host-provided slot. The
slot is evaluated on the restored ticket. Claim payments additionally
depend on the position and farm index at that call.
-/
namespace SoraSwap.CodeFarmSigned

open FarmPosted (Manager Applied Ready At signature)
open FarmCalls (Snapshot Action address)
open FarmJournal (Method)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes Accepted signed)

variable {n : Nat}

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Method × Action) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← FarmPosted.route input.signature.root
  return (actor,r,← FarmTicket.parse input.args r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

def restore (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (req : CanonicalRequest.Request) : Option (Nat × Fin n × Method × Action) := do
  let ticket ← WriterBody.restore users k req
  return (c.now ticket,← parse c ρ (users k).account (WriterBody.input ticket))

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Method} {i : Action}
  {q k : Nat} {d : Policy n} {a : Approval n} {s v start finish : Snapshot n}
  {x : MultiSigner.Call n} {req : Accepted} {users : Directory}

def Exact (t : Ticket) (r : Method) (i : Action) :=
  FarmPosted.Fields t r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm (signature r).keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor i q) : Exact a.ticket r i := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ (signature r).keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : (signature r).keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor i q) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

theorem readback (app : Applied d c s x v a r actor i q)
    (input : FarmTicket.decode d a.ticket.key a.ticket.request.body = some (actor,r,i)) :
    FarmPosted.read a.ticket r = some i := by
  obtain ⟨_,_,_,root,issued⟩ := app.approved
  have valid := issued.valid
  have path := valid.name.symm.trans (root.trans app.entry)
  unfold AssetIntent.Ticket.root at path
  have args := valid.read
  rw [app.signature] at args
  change FarmTicket.resolve d _ (a.ticket.fields _) (a.ticket.fields _) (a.ticket.fields _)
    (a.ticket.fields _) = _ at input
  simp only [FarmTicket.resolve,app.authority,valid.address,valid.entry,Option.bind_eq_bind,
    Option.bind_some,valid.resolver,path,FarmPosted.named,args] at input
  cases eq : FarmTicket.parse a.ticket.args r <;> rw [eq] at input <;> cases input
  cases r <;> exact eq

theorem parsed (app : Applied d c s x v a r actor i q)
    (read : FarmPosted.read a.ticket r = some i) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have addr := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : FarmPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact FarmPosted.named r
  have args : FarmTicket.parse a.ticket.args r = some i := by cases r <;> exact read
  simp [parse,WriterBody.input,addr,guard,account app,route,args]

theorem prepared {prep : BrowserSubmission.Preparation} {input : WriterBody.Input}
    (h : WriterBody.prepared users k prep = some input) :
    prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k prep = parse c ρ (users k).account input := by
  have who : prep.raw.scope.account = (users k).account := by
    by_cases bad : prep.raw.scope.account = (users k).account
    · exact bad
    simp [WriterBody.prepared,WriterBody.parse,bad] at h
  exact ⟨who,by rw [prepare,h,Option.bind_some,who]⟩

theorem unique {who : Fin n} {method : Method} {body : Bytes} {call : Action}
    (one : decode users c ρ k body = some (actor,r,i))
    (two : decode users c ρ k body = some (who,method,call)) :
    actor = who ∧ r = method ∧ i = call := by
  simpa only [Prod.mk.injEq] using Option.some.inj (one.symm.trans two)

/-- Equal signing messages agree on the HTTP timestamp and nonce. A
different accepted body with the same message requires a hash collision. -/
theorem message {other : Accepted} {who : Fin n} {method : Method} {call : Action}
    (one : decode users c ρ k req.val.body = some (actor,r,i))
    (two : decode users c ρ k other.val.body = some (who,method,call))
    (sha : Bytes → Bytes) (same : signed sha req.val = signed sha other.val) :
    req.val.timestamp = other.val.timestamp ∧ req.val.nonce = other.val.nonce ∧
      ((req.val.body = other.val.body ∧ actor = who ∧ r = method ∧ i = call) ∨
       (req.val.body ≠ other.val.body ∧ sha req.val.body = sha other.val.body)) := by
  obtain ⟨_,_,_,_,digest,time,nonce⟩ := (CanonicalRequest.signed_iff req.property other.property sha).mp same
  refine ⟨time,nonce,?_⟩
  by_cases eq : req.val.body = other.val.body
  · rw [eq] at one
    exact .inl ⟨eq,unique one two⟩
  · exact .inr ⟨eq,digest⟩

/-- The claim carries exactly one name and no price or payout field. -/
theorem claimArgs {key : String} {t : Ticket} (exact : Exact t .claim (.claim key)) :
    t.args = [("position",key)] := by
  obtain ⟨name,_,shape,_⟩ := exact
  change t.args.lookup "position" = some key at name
  have len : t.args.length = 1 := (List.length_map (f := Prod.fst) (as := t.args)).symm.trans shape.length_eq
  obtain ⟨⟨k,v⟩,eq⟩ := List.length_eq_one_iff.mp len
  rw [eq] at name shape ⊢
  have pos : k = "position" := (List.cons.inj (List.perm_singleton.mp shape)).1
  simp [pos] at name
  rw [pos,name]

def Paid (c : Manager n) (s v : Snapshot n) (t : Ticket) (actor : Fin n) (q : Nat)
    (op : Ledger.Op n) : Method → Action → Prop
  | .fund,.fundRewards m =>
    q = m ∧ c.venue.tick ∣ q ∧ op = ⟨c.venue.reward,.transfer actor c.venue.treasury m⟩
  | .stake,.stake _ m =>
    q = m ∧ op = ⟨c.venue.principal,.transfer actor c.venue.treasury m⟩
  | .unstake,.unstake key m =>
    q = m ∧ op = ⟨c.venue.principal,.transfer c.venue.treasury actor m⟩ ∧
      ∃ site, FarmCalls.find key s.positions = some (actor,site) ∧ m ≤ site.position.stake
  | .claim,.claim key =>
    t.args = [("position",key)] ∧ op = ⟨c.venue.reward,.transfer c.venue.treasury actor q⟩ ∧
      (∃ site, FarmCalls.find key s.positions = some (actor,site) ∧
        q = FarmCustody.reward c.venue (FarmPosted.owed c s (c.now t) site.position)) ∧
      v.totals.distributed = s.totals.distributed + q ∧
      ∀ grant who, FarmCalls.attempt c.venue v ⟨c.now t,who,grant,.claim key⟩ = none
  | _,_ => False

theorem paid {op : Ledger.Op n} (app : Applied d c s x v a r actor i q)
    (ready : Ready c s) (single : x.inv.ops = [op]) :
    Paid c s v a.ticket actor q op r i := by
  have eq := (List.cons.inj (single.symm.trans app.payment)).1
  have requested := (FarmTicket.exactPayment app ready).1
  have ran := app.executed
  have kind := app.fields
  cases r <;> cases i <;> try contradiction
  · cases Option.some.inj (requested (by decide))
    simp only [FarmCalls.attempt] at ran
    split at ran
    · rename_i h
      exact ⟨rfl,h.2.2,eq⟩
    contradiction
  · cases Option.some.inj (requested (by decide))
    exact ⟨rfl,eq⟩
  · cases Option.some.inj (requested (by decide))
    simp only [FarmCalls.attempt] at ran
    split at ran <;> try contradiction
    rename_i owner site found
    split at ran <;> try contradiction
    rename_i allowed
    exact ⟨rfl,eq,site,by rwa [← allowed.1],allowed.2.2.2⟩
  · obtain ⟨site,found,amount,total,_⟩ := app.claimed
    exact ⟨claimArgs (payload app),eq,⟨site,found,amount⟩,total,app.no_repeat⟩

def Named (c : Manager n) (v finish : Snapshot n) (actor : Fin n) (i : Action) :=
  ∀ key, FarmTicket.position i = some key →
    ∃ j, address v.positions key = some (actor,j) ∧ address finish.positions key = some (actor,j) ∧
      ∀ who, actor ≠ who → ∀ slot qty grant,
        FarmCalls.attempt c.venue finish ⟨slot,who,grant,.stake key qty⟩ = none ∧
        FarmCalls.attempt c.venue finish ⟨slot,who,grant,.unstake key qty⟩ = none ∧
        FarmCalls.attempt c.venue finish ⟨slot,who,grant,.claim key⟩ = none

theorem named (app : Applied d c s x v a r actor i q)
    (ready : Ready c s) (keep : FarmCalls.Extends v.positions finish.positions) :
    Named c v finish actor i := by
  intro key pos
  obtain ⟨j,owner⟩ := (FarmTicket.exactPayment app ready).2 key pos
  have final := keep _ _ owner
  exact ⟨j,owner,final,fun _ away => FarmCalls.nonOwner final away _⟩

variable {p : Population} {xs : List (Step p n)}

def Origins (users : Directory) (c : Manager n) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : Accepted) (actor : Fin n) (r : Method) (i : Action) :=
  ∀ j (e : BrowserSubmission.Event (p.context j)),
    SignerTimeline.Event.send j e ∈ events xs → p.verification j = p.verification k →
    signed (p.sha j) e.project.req = signed (p.sha k) req.val →
    ∃ delivery, e = .browser delivery ∧ req.val = delivery.sent.req ∧
      delivery.prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k delivery.prep = some (actor,r,i)

theorem origins (codec : ∀ j, p.fields j = BodyCodec.decode)
    (clear : SharedCheck.Clear xs k req)
    (read : decode users c ρ k req.val.body = some (actor,r,i)) :
    Origins users c ρ xs k req actor r i := by
  intro j e hit key same
  obtain ⟨delivery,rfl,eq⟩ := clear.browser j e hit key same
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  obtain ⟨raw,body,parsed⟩ := Option.bind_eq_some_iff.mp read
  have fields : BodyCodec.decode req.val.body = (p.context j).fields delivery.sent.req.body := by
    rw [eq,← codec]; rfl
  simp only [WriterBody.decode,fields,bound.authority,bound.address,bound.entry,bound.payload] at body
  have valid : WriterBody.prepared users k delivery.prep = some raw := body
  exact ⟨delivery,rfl,eq,(prepared (c := c) (ρ := ρ) valid).1,(prepared valid).2.trans parsed⟩

variable {before after : List (Row n)} {row : Row n}

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (FarmPosted.step d c) (FarmPosted.clean start)
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor i q,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,i)) ∧
      Applied d c s x v a r actor i q ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      (∃ z, FarmPosted.clean z = finish ∧ FarmPosted.Follow d c v (FarmPosted.committed t tail) z) ∧
      Exact a.ticket r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r i ∧
      FarmPosted.read a.ticket r = some i ∧
      restore d.users c d.resolve a.ticket.key req.val = some (c.now a.ticket,actor,r,i) ∧
      s.farm.slot ≤ c.now a.ticket ∧ v.farm.slot = c.now a.ticket ∧
      Named c v finish actor i ∧ Paid c s v a.ticket actor q row.op r i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,earliest,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  have ran := receipt.completed
  obtain ⟨_,_,first,one,last⟩ := PostedHistory.atCall scanned receipt.history ran (by simp [receipt.inside])
  obtain ⟨s,rfl,prefixEq,prior⟩ := FarmPosted.linked first
  obtain ⟨ready,keep⟩ := prior.preserved initial
  rw [← prefixEq] at ran
  obtain ⟨v,a,r,actor,i,q,other,rfl,paidAt,app,tag,same,input⟩ := FarmTicket.dispatched ran one
  have eq := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj eq
  have reqEq := (Prod.mk.inj (Option.some.inj (tag.symm.trans receipt.tag))).2
  subst other
  have len := congrArg List.length (app.payment.symm.trans receipt.inside)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have sides : left = [] ∧ right = [] := by
    constructor <;> apply List.length_eq_zero_iff.mp <;> omega
  obtain ⟨rfl,rfl⟩ := sides
  rw [← paidAt] at last
  obtain ⟨z,rfl,_,later⟩ := FarmPosted.linked (s := v) last
  obtain ⟨post,extend⟩ := app.preserved ready
  have keepLater := (later.preserved post).2
  rw [paidAt] at later
  rw [← same] at input
  have back := readback app input
  have parseOK := parsed app back
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (actor,r,i) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  obtain ⟨forward,height,_⟩ := FarmClock.forward app.executed
  refine ⟨l,call,tail,u,w,t,approval,req,s,v,r,actor,i,q,receipt,secure,
    ⟨j,delivery,earliest,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,⟨ready,keep,prefixEq⟩,⟨post,fun k old h => extend _ _ (keep k old h),paidAt⟩,
    ⟨z,rfl,later⟩,payload app,read,account app,origins codec secure.clear read,back,?_,
    forward,height,named app ready keepLater,paid app ready receipt.inside⟩
  simp only [restore,WriterBody.restored app.approved tag,Option.bind_eq_bind,Option.bind_some,parseOK]
  rfl

end SoraSwap.CodeFarmSigned
