/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CoverPosted
import SoraSwap.WriterKey

/-!
Link each paid policy-manager call to the submitted bytes and a single
ledger step. The browser commits to all eight purchase terms. For a
claim it supplies just an integer ID. The policy records the beneficiary
and amount, even when a different user pushes the payment. The host
supplies execution height independently of HTTP signing time.
-/
namespace SoraSwap.CodeCoverSigned
open CoverPosted (Manager Applied Route At)
open CoverExecution (State Call Sound History Payment)
open CoverExecution.Projection (lookup nextId execute issue cash)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes Accepted signed)

variable {n : Nat}

def arguments (ρ : Resolution n) (args : AssetPayload.Fields) (r : Route) :
    Option (Call n) := do
  let quantity := fun field => (args.lookup field).bind AssetNumber.quantity
  let decimal := fun field => (args.lookup field).bind AssetNumber.decimal
  let natural := fun field => (args.lookup field).bind CoverPosted.natural
  match r with
  | .fund => return .fund (← quantity "amount")
  | .withdraw =>
    let recipient ← args.lookup "recipient"
    return .withdraw (← ρ.account recipient) (← quantity "amount")
  | .buy =>
    return .buy ⟨← decimal "lower_bound",← decimal "upper_bound",← quantity "payout_amount",
      ← natural "term_slots",← natural "breach_duration_slots",← natural "required_observations",
      ← quantity "covered_notional",← quantity "premium_paid"⟩
  | .claim => return .claim (← natural "policy_id") false
  | .push => return .claim (← natural "policy_id") true

theorem arguments_eq (ρ : Resolution n) (t : Ticket) (r : Route) :
    arguments ρ t.args r = CoverPosted.read ρ t r := by cases r <;> rfl

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Call n) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← CoverPosted.route input.signature.root
  return (actor,r,← arguments ρ input.args r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

def restore (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (req : CanonicalRequest.Request) : Option (Nat × Fin n × Route × Call n) := do
  let ticket ← WriterBody.restore users k req
  return (c.now ticket,← parse c ρ (users k).account (WriterBody.input ticket))

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Call n}
  {k : Nat} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n} {req : Accepted} {users : Directory}

def Exact (ρ : Resolution n) (t : Ticket) (r : Route) (i : Call n) :=
  CoverPosted.Fields ρ t r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor i) : Exact d.resolve a.ticket r i := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ r.signature.keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : r.signature.keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor i) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

private theorem sameId {u v : Nat} {text : Option String}
    (one : text = some (u : Int).repr) (two : text = some (v : Int).repr) : u = v := by
  have h := AssetNumber.signed_repr (u : Int)
  rw [Option.some.inj (one.symm.trans two),AssetNumber.signed_repr] at h
  exact Int.ofNat_inj.mp (Option.some.inj h).symm

/-- Recover the argument parser's actual result from the posted step.
Amounts and recipients follow from its single operation. The new ticket
fixes every registration term. A claim ID survives integer decoding. -/
theorem readback (app : Applied d c s x v a r actor i)
    (one : CoverPosted.step d c s (PostedHistory.batch x) = some v) :
    CoverPosted.read d.resolve a.ticket r = some i := by
  have path : CoverPosted.route (PostedHistory.batch x).name = some r := by
    change CoverPosted.route x.inv.entry.name = some r
    rw [app.entry,CoverPosted.named]
  simp only [CoverPosted.step,PostedHistory.lookup_iff.mpr app.approved,path,account app,
    Option.bind_eq_bind,Option.bind_some] at one
  obtain ⟨task,read,rest⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨op,line,ran⟩ := Option.bind_eq_some_iff.mp rest
  split at ran <;> try contradiction
  rename_i valid
  obtain ⟨_,_,_,ops,payment,_⟩ := app.payment
  have eq : x.inv.ops = [op] := valid.2
  cases (List.cons.inj (eq.symm.trans ops)).1
  have same := payment.trans line.symm
  have kind := app.fields
  have other := CoverPosted.fields read
  rw [read]
  cases r <;> cases i <;> try contradiction
  all_goals cases task <;> try contradiction
  · simpa [CoverPosted.transfer] using same.symm
  · simpa [CoverPosted.transfer] using same.symm
  · have before := (CoverExecution.registration app.executed).2.2.2.2.2.2.2.1
    have after := (CoverExecution.registration ran).2.2.2.2.2.2.2.1
    have terms := congrArg CoverExecution.Ticket.terms (Option.some.inj (before.symm.trans after))
    simp only [issue] at terms
    rw [terms]
  all_goals
    rename_i id push otherId otherPush
    cases push <;> cases otherPush <;> try contradiction
    rw [sameId (u := id) (v := otherId) (text := a.ticket.args.lookup "policy_id") kind other]

theorem parsed (app : Applied d c s x v a r actor i)
    (read : CoverPosted.read d.resolve a.ticket r = some i) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have addr := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : CoverPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact CoverPosted.named r
  have args := (arguments_eq d.resolve a.ticket r).trans read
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

theorem unique {who : Fin n} {method : Route} {body : Bytes} {call : Call n}
    (one : decode users c ρ k body = some (actor,r,i))
    (two : decode users c ρ k body = some (who,method,call)) :
    actor = who ∧ r = method ∧ i = call := by
  simpa only [Prod.mk.injEq] using Option.some.inj (one.symm.trans two)

/-- Equal signing messages agree on the HTTP timestamp and nonce. A
different accepted body with the same message requires a hash collision. -/
theorem message {other : Accepted} {who : Fin n} {method : Route} {call : Call n}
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


theorem claimArgs {id : Nat} {push : Bool}
    (app : Applied d c s x v a r actor (.claim id push)) :
    r = (if push then .push else .claim) ∧
      a.ticket.args = [("policy_id",(id : Int).repr)] := by
  obtain ⟨fields,_,shape,_⟩ := payload app
  have route : r = (if push then .push else .claim) := by
    cases r <;> cases push <;> first | rfl | contradiction
  have named : a.ticket.args.lookup "policy_id" = some (id : Int).repr := by
    rw [route] at fields
    cases push <;> exact fields
  have keys : r.signature.keys = ["policy_id"] := by rw [route]; cases push <;> rfl
  rw [keys] at shape
  have len : a.ticket.args.length = 1 := (List.length_map (f := Prod.fst)
    (as := a.ticket.args)).symm.trans shape.length_eq
  obtain ⟨⟨key,val⟩,args⟩ := List.length_eq_one_iff.mp len
  rw [args] at named shape ⊢
  have name : key = "policy_id" := (List.cons.inj (List.perm_singleton.mp shape)).1
  simp [name] at named
  rw [name,named]
  exact ⟨route,rfl⟩

def Claimed (c : Manager n) (s v finish : State n) (t : Ticket) (actor : Fin n)
    (op : Ledger.Op n) (r : Route) (id : Nat) (push : Bool) :=
  r = (if push then .push else .claim) ∧ t.args = [("policy_id",(id : Int).repr)] ∧
  ∃ y, lookup s id = some y ∧ y.status = 2 ∧ y.paid = 0 ∧
    (push = false → y.owner = actor) ∧ (push = true → y.ready + 7200 ≤ c.now t) ∧
    0 < y.terms.payout ∧ op = ⟨c.config.asset,.transfer c.config.vault y.owner y.terms.payout⟩ ∧
    Payment c.config s c.config.vault y.owner y.terms.payout v.ledger ∧
    (actor ≠ y.owner → actor ≠ c.config.vault →
      v.ledger.balance c.config.asset actor = s.ledger.balance c.config.asset actor) ∧
    v.reserved + y.terms.payout = s.reserved ∧ v.settled = s.settled + y.terms.payout ∧
    lookup v id = some {y with status := 3,paid := y.terms.payout} ∧
    lookup finish id = some {y with status := 3,paid := y.terms.payout} ∧
    ∀ controls grant who height again, execute c.config controls grant finish who height
      (.claim id again) = none

def Paid (c : Manager n) (s v finish : State n) (t : Ticket) (actor : Fin n)
    (op : Ledger.Op n) (r : Route) : Call n → Prop
  | .fund q =>
    r = .fund ∧ 0 < q ∧ op = ⟨c.config.asset,.transfer actor c.config.vault q⟩ ∧
    Payment c.config s actor c.config.vault q v.ledger ∧ v = {s with ledger := v.ledger}
  | .withdraw dst q =>
    r = .withdraw ∧ actor = c.config.owner ∧ 0 < q ∧ s.reserved + q ≤ cash c.config s ∧
    op = ⟨c.config.asset,.transfer c.config.vault dst q⟩ ∧
    Payment c.config s c.config.vault dst q v.ledger ∧ v = {s with ledger := v.ledger}
  | .buy z =>
    r = .buy ∧ op = ⟨c.config.asset,.transfer actor c.config.vault z.premium⟩ ∧
    Payment c.config s actor c.config.vault z.premium v.ledger ∧
    c.config.tick ∣ z.payout ∧ Pricing.up (z.payout * c.controls.rate) 10000 ≤ z.premium ∧
    lookup s (nextId s) = none ∧ lookup v (nextId s) = some (issue actor (c.now t) z) ∧
    v.premiums = s.premiums + z.premium ∧ v.reserved = s.reserved + z.payout ∧
    v.live = s.live + 1
  | .claim id push => Claimed c s v finish t actor op r id push
  | .observe .. | .expire .. => False

theorem paid {op : Ledger.Op n} (app : Applied d c s x v a r actor i)
    (ready : Sound c.config s) (later : History c.config v finish) (single : x.inv.ops = [op]) :
    Paid c s v finish a.ticket actor op r i := by
  obtain ⟨_,_,_,ops,line,_⟩ := app.payment
  cases (List.cons.inj (single.symm.trans ops)).1
  have kind := app.fields
  cases i with
  | observe | expire => contradiction
  | fund q =>
    have route : r = .fund := by cases r <;> first | rfl | contradiction
    obtain ⟨positive,_,move,rfl⟩ := CoverExecution.funded app.executed
    exact ⟨route,positive,(Option.some.inj line).symm,CoverExecution.payment move,rfl⟩
  | withdraw dst q =>
    have route : r = .withdraw := by cases r <;> first | rfl | contradiction
    obtain ⟨owner,positive,available,_,move,rfl⟩ := CoverExecution.withdrawal app.executed
    exact ⟨route,owner.symm,positive,available,(Option.some.inj line).symm,
      CoverExecution.payment move,rfl⟩
  | buy z =>
    have route : r = .buy := by cases r <;> first | rfl | contradiction
    obtain ⟨_,price,tick,_,_,_,absent,issued,_,move,rfl⟩ := CoverExecution.registration app.executed
    exact ⟨route,(Option.some.inj line).symm,CoverExecution.payment move,tick,price,
      absent,issued,rfl,rfl,rfl⟩
  | claim id push =>
    obtain ⟨route,args⟩ := claimArgs app
    obtain ⟨y,found,status,fresh,owner,window,positive,recorded,reserve,settled,payment⟩ :=
      CoverExecution.payout app.executed
    simp only [CoverPosted.transfer,found,Option.bind_eq_bind,Option.bind_some] at line
    have keep := CoverExecution.accounting (CoverExecution.preserves ready app.executed).sound later
    exact ⟨route,args,y,found,status,fresh,owner,window,positive,(Option.some.inj line).symm,payment,
      fun away vault => payment.other _ vault away,reserve,settled,recorded,
      keep.stable id _ recorded (Nat.le_refl 3),app.no_replay ready later⟩

variable {p : Population} {xs : List (Step p n)}

def Origins (users : Directory) (c : Manager n) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : Accepted) (actor : Fin n) (r : Route) (i : Call n) :=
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

def Position (d : Policy n) (c : Manager n) (start s v : State n)
    (l : List (Step p n)) (x : MultiSigner.Call n) :=
  PostedHistory.scan (CoverPosted.step d c) start (PostedHistory.posted start.ledger l) = some s ∧
  CoverPosted.step d c s (PostedHistory.batch x) = some v

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Sound c.config start)
    (scanned : PostedHistory.scan (CoverPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail t a req s v r actor i,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] s.ledger v.ledger t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,i)) ∧
      Applied d c s x v a r actor i ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧ History c.config v finish ∧
      Exact d.resolve a.ticket r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r i ∧
      CoverPosted.read d.resolve a.ticket r = some i ∧
      restore d.users c d.resolve a.ticket.key req.val = some (c.now a.ticket,actor,r,i) ∧
      Paid c s v finish a.ticket actor row.op r i ∧ Position d c start s v l x := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,early,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  obtain ⟨s,v,a,r,actor,i,first,one,_,prior,post,app,later⟩ :=
    (CoverPosted.verified initial scanned).each l call tail t receipt.history receipt.completed
      (by simp [receipt.inside])
  have eq := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj eq
  obtain ⟨_,_,_,ops,_⟩ := app.payment
  have len := congrArg List.length (ops.symm.trans receipt.inside)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have sides : left = [] ∧ right = [] := by
    constructor <;> apply List.length_eq_zero_iff.mp <;> omega
  obtain ⟨rfl,rfl⟩ := sides
  have atStart : s.ledger = u := prior.2.2.trans (Option.some.inj receipt.first)
  have atEnd : v.ledger = w := post.2.2.trans (Option.some.inj receipt.last).symm
  subst u w
  have back := readback app one
  have parseOK := parsed app back
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (actor,r,i) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  refine ⟨l,call,tail,t,approval,req,s,v,r,actor,i,receipt,secure,
    ⟨j,delivery,early,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,prior,post,later,payload app,read,account app,origins codec secure.clear read,back,?_,
    paid app prior.2.1.sound later receipt.inside,first,one⟩
  simp only [restore,WriterBody.restored app.approved receipt.tag,Option.bind_eq_bind,
    Option.bind_some,parseOK]
  rfl

end SoraSwap.CodeCoverSigned
