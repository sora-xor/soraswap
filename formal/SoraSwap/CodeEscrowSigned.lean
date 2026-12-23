/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowCash
import SoraSwap.WriterKey

/-!
The signed request identifies the caller, contract, route and its ABI
arguments. A native trigger has no arguments. Its host event must select
the ID and condition independently, and its payee comes from the offer.
The proofs assume a fixed credential directory, name and asset resolution,
authenticated height and event delivery, and a checked journal.
-/
namespace SoraSwap.CodeEscrowSigned
open EscrowPosted (Manager State Route Applied Ready At)
open EscrowExecution (Call Result History)
open Escrow (Offer)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes)

variable {n : Nat}

inductive Input (n : Nat) where
  | direct (id : Nat) (i : Call n)
  | event

def signed (id : Nat) : Call n → Input n
  | .trigger => .event
  | i => .direct id i

def arguments (c : Manager n) (ρ : Resolution n) (args : AssetPayload.Fields) :
    Route → Option (Input n)
  | .openEscrow => do
    let id ← (args.lookup "escrow_id").bind c.identify
    let taker ← (args.lookup "taker").bind ρ.account
    let coin ← (args.lookup "asset").bind ρ.asset
    let amount ← (args.lookup "amount").bind AssetNumber.quantity
    let expiry ← (args.lookup "expiry_slot").bind AssetNumber.integer
    let code ← (args.lookup "condition_code").bind AssetNumber.integer
    return .direct id (.openEscrow taker coin amount expiry code)
  | .accept => do
    let id ← (args.lookup "escrow_id").bind c.identify
    let code ← (args.lookup "condition_code").bind AssetNumber.integer
    return .direct id (.accept code)
  | .cancelEscrow => do return .direct (← (args.lookup "escrow_id").bind c.identify) .cancel
  | .refund => do return .direct (← (args.lookup "escrow_id").bind c.identify) .refund
  | .trigger => if args.isEmpty then some .event else none
  | _ => none

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Input n) := do
  guard (input.address = c.address ∧ c.venue = .escrow)
  let actor ← ρ.account caller
  let r ← EscrowPosted.route input.signature.root
  return (actor,r,← arguments c ρ input.args r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

/-- The authenticated event is a distinct input. Direct methods ignore
it entirely, including a supplied event for a different escrow. -/
def bindEvent (c : Manager n) (event : Option (String × Int)) :
    Input n → Option (Nat × Call n × Option Int)
  | .direct id i => some (id,i,none)
  | .event => do
    let (name,code) ← event
    return (← c.identify name,.trigger,some code)

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Call n}
  {id : Nat} {t : Ticket} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n} {out : Result n}

theorem triggered {event : Option (String × Int)} {code : Int} :
    bindEvent c event .event = some (id,.trigger,some code) ↔
      event = some (c.name id,code) ∧ c.identify (c.name id) = some id := by
  constructor
  · intro h
    obtain ⟨⟨name,k⟩,seen,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j,found,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have canonical := c.inverse name id found
    exact ⟨by rw [canonical]; exact seen,by rw [canonical]; exact found⟩
  · rintro ⟨rfl,known⟩
    simp [bindEvent,known]

def Exact (c : Manager n) (ρ : Resolution n) (t : Ticket)
    (id : Nat) (r : Route) (i : Call n) :=
  EscrowPosted.Fields c ρ t id r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor id i out) :
    Exact c d.resolve a.ticket id r i := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ r.signature.keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : r.signature.keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor id i out) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

theorem trigger_empty (app : Applied d c s x v a .trigger actor id i out) :
    a.ticket.args = [] ∧ a.ticket.fields "payload" = none ∧ i = .trigger := by
  obtain ⟨fields,text,shape,_⟩ := payload app
  have len := shape.length_eq
  change (a.ticket.args.map Prod.fst).length = 0 at len
  rw [List.length_map] at len
  have empty := List.length_eq_zero_iff.mp len
  rw [empty] at text
  exact ⟨empty,text.symm,by cases i <;> first | rfl | contradiction⟩

theorem decodedArgs (venue : c.venue = .escrow) (app : Applied d c s x v a r actor id i out) :
    arguments c d.resolve a.ticket.args r = some (signed id i) := by
  have read := app.parsed
  have target := app.venue.trans venue
  cases r with
  | trigger => rw [(trigger_empty app).1,(trigger_empty app).2.2]; rfl
  | cancelIntent | openIntent | fill => contradiction
  | _ =>
    simp only [EscrowPosted.read,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,Prod.mk.injEq] at read
    repeat' first | (obtain ⟨_,h,read⟩ := read) | (obtain ⟨rfl,rfl⟩ := read)
    simp_all only [EscrowPosted.account,EscrowPosted.asset,EscrowPosted.quantity,
      EscrowPosted.identify,EscrowPosted.integer,arguments,Option.bind_eq_bind,
      Option.bind_some,signed]
    rfl

theorem parsed (venue : c.venue = .escrow) (app : Applied d c s x v a r actor id i out) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,signed id i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have address := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : EscrowPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact EscrowPosted.named r
  simp [parse,WriterBody.input,address,guard,venue,account app,route,decodedArgs venue app]

theorem prepared {users : Directory} {k : Nat} {prep : BrowserSubmission.Preparation}
    {input : WriterBody.Input} (h : WriterBody.prepared users k prep = some input) :
    prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k prep = parse c ρ (users k).account input := by
  have who : prep.raw.scope.account = (users k).account := by
    by_cases bad : prep.raw.scope.account = (users k).account
    · exact bad
    simp [WriterBody.prepared,WriterBody.parse,bad] at h
  exact ⟨who,by rw [prepare,h,Option.bind_some,who]⟩

/-- A deposit identifies all terms. A closing payment uses the stored
amount and asset. Both accept paths pay the stored taker while refunds
and cancellations pay the original maker. -/
def Paid (c : Manager n) (t : Ticket) (s v : State n) (actor : Fin n) (id : Nat)
    (o : Offer n) (bill : Ledger.Op n) : Call n → Prop
  | .openEscrow taker coin q expiry code =>
    s.book.book id = none ∧ o = ⟨actor,coin,q,expiry.toNat,.escrow taker code.toNat⟩ ∧
    (expiry = 0 ∨ expiry ≥ c.now t) ∧ code > 0 ∧
    v.book.book id = some ⟨o,c.now t,none⟩ ∧ bill = ⟨coin,.transfer actor c.config.custody q⟩
  | .accept value =>
    ∃ opening code, s.book.book id = some ⟨o,opening,none⟩ ∧
    o.kind = .escrow actor code ∧ value = (code : Int) ∧
    (o.expiry = 0 ∨ c.now t ≤ o.expiry) ∧
    v.book.book id = some ⟨o,opening,some ⟨actor,c.now t,.accepted code false⟩⟩ ∧
    bill = ⟨o.asset,.transfer c.config.custody actor o.amount⟩
  | .trigger =>
    ∃ opening taker code, s.book.book id = some ⟨o,opening,none⟩ ∧
    o.kind = .escrow taker code ∧
    bindEvent c (c.event t) .event = some (id,.trigger,some (code : Int)) ∧
    (o.expiry = 0 ∨ c.now t ≤ o.expiry) ∧
    v.book.book id = some ⟨o,opening,some ⟨actor,c.now t,.accepted code true⟩⟩ ∧
    bill = ⟨o.asset,.transfer c.config.custody taker o.amount⟩
  | .cancel =>
    ∃ opening, s.book.book id = some ⟨o,opening,none⟩ ∧ actor = o.owner ∧
    v.book.book id = some ⟨o,opening,some ⟨actor,c.now t,.cancelled⟩⟩ ∧
    bill = ⟨o.asset,.transfer c.config.custody o.owner o.amount⟩
  | .refund =>
    ∃ opening, s.book.book id = some ⟨o,opening,none⟩ ∧
    0 < o.expiry ∧ o.expiry < c.now t ∧
    v.book.book id = some ⟨o,opening,some ⟨actor,c.now t,.refunded⟩⟩ ∧
    bill = ⟨o.asset,.transfer c.config.custody o.owner o.amount⟩
  | _ => False

section Payments
open EscrowExecution.Projection (perform fund resolve accept finish)
open EscrowJournal (leg booked record)
open EscrowPosted (context)

private theorem issued {who : Fin n} {coin q : Nat} {expiry code : Int}
    (app : Applied d c s x v a r actor id (.openEscrow who coin q expiry code) out) :
    ∃ o bill, x.inv.ops = [bill] ∧ EscrowTerms.offer v id = some o ∧
      0 < o.amount ∧ Paid c a.ticket s v actor id o bill (.openEscrow who coin q expiry code) := by
  have admission := (EscrowExecution.admitted app.executed).2.2
  have paid := app.payments
  rw [app.result,EscrowTerms.offer]
  rw [perform] at admission
  split at admission
  · rename_i guards
    rw [fund] at admission
    split at admission
    · rename_i fresh
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp admission
      obtain ⟨_,pos,live,valid⟩ := guards
      let o : Offer n := ⟨actor,coin,q,expiry.toNat,.escrow who code.toNat⟩
      refine ⟨o,⟨coin,.transfer actor c.config.custody q⟩,?_,?_,pos,
        Option.isNone_iff_eq_none.mp fresh,rfl,live,valid,?_,rfl⟩
      · simpa [record,Escrow.write,booked,leg,Nat.ne_of_gt pos,context] using paid
      · simp [Escrow.write,o,context]
      · simp [Escrow.write,o,context]
    contradiction
  contradiction

private theorem closed (venue : c.venue = .escrow)
    (app : Applied d c s x v a r actor id i out)
    (ready : Ready c s) (exit : EscrowExecution.closing i) :
    ∃ o bill, x.inv.ops = [bill] ∧ EscrowTerms.offer v id = some o ∧
      0 < o.amount ∧ Paid c a.ticket s v actor id o bill i := by
  obtain ⟨⟨o,opening,prior⟩,seen,kind,empty,ok⟩ :=
    EscrowExecution.selected exit app.executed
  cases empty
  have pos : 0 < o.amount := (ready.1.2 id _ seen).1
  have paid := app.payments
  have escrow : EscrowExecution.Projection.venue o.kind = .escrow := kind.trans venue
  rw [app.result,EscrowTerms.offer]
  cases i with
  | openEscrow | openIntent => contradiction
  | trigger =>
    have route : r = .trigger := by
      have shape := app.fields
      cases r <;> first | rfl | contradiction
    subst r
    obtain ⟨o',opening',who,code,event,found,known,terms,live,saved,ops⟩ := app.trigger
    obtain ⟨rfl,rfl,_⟩ := Escrow.Row.mk.inj (Option.some.inj (known.symm.trans seen))
    rw [app.result] at saved
    refine ⟨o',⟨o'.asset,.transfer c.config.custody who o'.amount⟩,?_,?_,pos,opening',who,code,seen,terms,
      triggered.mpr ⟨event,found⟩,live,saved,rfl⟩
    · simpa [leg,Nat.ne_of_gt pos] using ops
    · rw [saved]; rfl
  | cancel =>
    rw [resolve] at ok
    split at ok
    · rename_i maker
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      refine ⟨o,⟨o.asset,.transfer c.config.custody o.owner o.amount⟩,?_,?_,pos,
        opening,seen,maker.symm,?_,rfl⟩
      · simpa [record,finish,Escrow.write,booked,leg,Nat.ne_of_gt pos] using paid
      · simp [finish,Escrow.write]
      · simp [finish,Escrow.write,context]
    contradiction
  | accept value =>
    rw [resolve,accept] at ok
    split at ok
    · rename_i who code terms
      split at ok
      · rename_i guards
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨codeEq,live,auth⟩ := guards
        have taker : who = actor := auth.resolve_left (by decide)
        subst who
        change o.kind = .escrow actor code at terms
        refine ⟨o,⟨o.asset,.transfer c.config.custody actor o.amount⟩,?_,?_,pos,
          opening,code,seen,terms,codeEq.symm,live,?_,rfl⟩
        · simpa [record,finish,Escrow.write,booked,leg,Nat.ne_of_gt pos,terms] using paid
        · simp [finish,Escrow.write]
        · simp [finish,Escrow.write,context]
      contradiction
    contradiction
  | refund =>
    rw [resolve] at ok
    split at ok
    · split at ok
      · rename_i guards
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
        refine ⟨o,⟨o.asset,.transfer c.config.custody o.owner o.amount⟩,?_,?_,pos,
          opening,seen,guards.1,guards.2,?_,rfl⟩
        · simpa [record,finish,Escrow.write,booked,leg,Nat.ne_of_gt pos] using paid
        · simp [finish,Escrow.write]
        · simp [finish,Escrow.write,context]
      contradiction
    contradiction
  | fill =>
    cases h : o.kind <;> simp [EscrowExecution.Projection.venue,resolve,h] at escrow ok

theorem paid {finishState : State n} (venue : c.venue = .escrow)
    (app : Applied d c s x v a r actor id i out) (ready : Ready c s)
    (later : History c.venue c.config v.book finishState.book) :
    ∃ o bill, x.inv.ops = [bill] ∧ EscrowTerms.offer finishState id = some o ∧
      0 < o.amount ∧ Paid c a.ticket s v actor id o bill i := by
  have one : ∃ o bill, x.inv.ops = [bill] ∧ EscrowTerms.offer v id = some o ∧
      0 < o.amount ∧ Paid c a.ticket s v actor id o bill i := by
    cases i with
    | openEscrow => exact issued app
    | openIntent =>
      have args := decodedArgs venue app
      have fields := app.fields
      cases r <;> first | contradiction | cases args
    | _ => exact closed venue app ready trivial
  obtain ⟨o,bill,ops,terms,positive,flow⟩ := one
  exact ⟨o,bill,ops,EscrowCash.retained (EscrowExecution.run later) terms,positive,flow⟩

end Payments

variable {p : Population} {xs : List (Step p n)} {k : Nat} {req : CanonicalRequest.Accepted}

def Origins (users : Directory) (c : Manager n) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : CanonicalRequest.Accepted)
    (actor : Fin n) (r : Route) (input : Input n) :=
  ∀ j (e : BrowserSubmission.Event (p.context j)),
    SignerTimeline.Event.send j e ∈ events xs → p.verification j = p.verification k →
    CanonicalRequest.signed (p.sha j) e.project.req = CanonicalRequest.signed (p.sha k) req.val →
    ∃ delivery, e = .browser delivery ∧ req.val = delivery.sent.req ∧
      prepare users c ρ k delivery.prep = some (actor,r,input)

/-- Across all browser profiles sharing a verification key, release of
the same signed request gives the same signed input. Trigger arguments
are explicitly absent even when the typed body and preparation agree. -/
theorem origins {users : Directory} {input : Input n} (codec : ∀ j, p.fields j = BodyCodec.decode)
    (clear : SharedCheck.Clear xs k req)
    (read : decode users c ρ k req.val.body = some (actor,r,input)) :
    Origins users c ρ xs k req actor r input := by
  intro j e hit key same
  obtain ⟨delivery,rfl,eq⟩ := clear.browser j e hit key same
  obtain ⟨_,bound⟩ := BrowserSubmission.submitted delivery
  obtain ⟨raw,body,parsed⟩ := Option.bind_eq_some_iff.mp read
  have fields : BodyCodec.decode req.val.body = (p.context j).fields delivery.sent.req.body := by
    rw [eq,← codec]; rfl
  simp only [WriterBody.decode,fields,bound.authority,bound.address,bound.entry,bound.payload] at body
  have valid : WriterBody.prepared users k delivery.prep = some raw := body
  exact ⟨delivery,rfl,eq,(prepared valid).2.trans parsed⟩

theorem unique {users : Directory} {who : Fin n} {j : Nat} {other : Route}
    {body : Bytes} {call : Call n}
    (one : decode users c ρ k body = some (actor,r,signed id i))
    (two : decode users c ρ k body = some (who,other,signed j call)) :
    actor = who ∧ r = other ∧ i = call ∧ (id = j ∨ i = .trigger) := by
  obtain ⟨same,rest⟩ := Prod.mk.inj (Option.some.inj (one.symm.trans two))
  obtain ⟨method,args⟩ := Prod.mk.inj rest
  refine ⟨same,method,?_⟩
  cases i <;> cases call <;> simp [signed] at args ⊢ <;> grind

theorem resolved (app : Applied d c s x v a r actor id i out) :
    ∃ code, bindEvent c (c.event a.ticket) (signed id i) = some (id,i,code) := by
  cases i with
  | trigger =>
    have shape := app.fields
    have route : r = .trigger := by cases r <;> first | rfl | contradiction
    subst r
    obtain ⟨value,event,seen⟩ := shape
    exact ⟨some value,triggered.mpr ⟨event,seen⟩⟩
  | _ => exact ⟨none,rfl⟩

/-- A second argument interpretation with the same signed fields has
the same ID, except that the trigger signs no ID. Supplying the same
authenticated event removes that remaining freedom. -/
theorem sameEscrow {users : Directory} {who : Fin n} {j : Nat} {other : Route}
    {body : Bytes} {call : Call n} {u : Ticket} {code otherCode : Option Int}
    (one : decode users c ρ k body = some (actor,r,signed id i))
    (two : decode users c ρ k body = some (who,other,signed j call))
    (event : c.event t = c.event u)
    (first : bindEvent c (c.event t) (signed id i) = some (id,i,code))
    (second : bindEvent c (c.event u) (signed j call) = some (j,call,otherCode)) :
    actor = who ∧ r = other ∧ i = call ∧ id = j ∧ code = otherCode := by
  obtain ⟨same,method,rfl,ids⟩ := unique one two
  refine ⟨same,method,rfl,?_⟩
  rw [event] at first
  have common : signed id i = signed j i := by rcases ids with rfl | rfl <;> rfl
  rw [common] at first
  have eq := Prod.mk.inj (Option.some.inj (first.symm.trans second))
  exact ⟨eq.1,(Prod.mk.inj eq.2).2⟩

/-- Match any two paid rows of one history through the retained offer.
The opening signature fixes every destination and quantity. In particular
a trigger caller cannot substitute an account or condition of its own. -/
theorem counterparty {maker taker : Fin n} {coin q : Nat} {expiry code : Int}
    {opening closed : Offer n} {fund bill : Ledger.Op n}
    {u : Ticket} {first after : State n}
    (deposited : Paid c u first after maker id opening fund (.openEscrow taker coin q expiry code))
    (depositTerms : EscrowTerms.offer finish id = some opening)
    (settled : Paid c t s v actor id closed bill i)
    (exitTerms : EscrowTerms.offer finish id = some closed)
    (exit : EscrowExecution.closing i) :
    fund = ⟨coin,.transfer maker c.config.custody q⟩ ∧
    match i with
    | .accept provided =>
      actor = taker ∧ provided = code ∧ bill = ⟨coin,.transfer c.config.custody taker q⟩
    | .trigger =>
      c.event t = some (c.name id,code) ∧ bill = ⟨coin,.transfer c.config.custody taker q⟩
    | .cancel => actor = maker ∧ bill = ⟨coin,.transfer c.config.custody maker q⟩
    | .refund => 0 < expiry ∧ expiry < c.now t ∧ bill = ⟨coin,.transfer c.config.custody maker q⟩
    | _ => False := by
  cases Option.some.inj (exitTerms.symm.trans depositTerms)
  obtain ⟨_,rfl,_,pos,_,paid⟩ := deposited
  refine ⟨paid,?_⟩
  cases i with
  | openEscrow | openIntent | fill => contradiction
  | accept supplied =>
    obtain ⟨_,_,_,kind,value,_,_,sent⟩ := settled
    cases kind
    exact ⟨rfl,by omega,sent⟩
  | trigger =>
    obtain ⟨_,_,_,_,kind,bound,_,_,sent⟩ := settled
    cases kind
    have exactCode := (triggered.mp bound).1
    rw [Int.toNat_of_nonneg (Int.le_of_lt pos)] at exactCode
    exact ⟨exactCode,sent⟩
  | cancel =>
    obtain ⟨_,_,owner,_,sent⟩ := settled
    exact ⟨owner,sent⟩
  | refund =>
    obtain ⟨_,_,valid,late,_,sent⟩ := settled
    change 0 < expiry.toNat at valid
    change expiry.toNat < c.now t at late
    exact ⟨by omega,by omega,sent⟩

variable {before after : List (Row n)} {row : Row n}

theorem atRow (venue : c.venue = .escrow)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (EscrowPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor id i out,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i out ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      History c.venue c.config v.book finish.book ∧
      Exact c d.resolve a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      (EscrowExecution.closing i → ∀ other action,
        EscrowExecution.Projection.execute c.venue c.config other finish.book id action = none) ∧
      ∃ o, EscrowTerms.offer finish id = some o ∧ 0 < o.amount ∧
        Paid c a.ticket s v actor id o row.op i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,earliest,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := EscrowPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,id,input,out,_,_,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  obtain ⟨o,bill,ops,terms,pos,flow⟩ := paid venue app entry.2.1 later
  have singleton := ops.symm.trans receipt.inside
  have sizes := congrArg List.length singleton
  simp only [List.length_append,List.length_cons,List.length_nil] at sizes
  have noLeft : left = [] := List.length_eq_zero_iff.mp (by omega)
  have noRight : right = [] := List.length_eq_zero_iff.mp (by omega)
  subst left right
  rw [(List.cons.inj singleton).1] at flow
  have parseOK := parsed venue app
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (who,route,signed id input) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  exact ⟨l,call,tail,u,w,t,_,req,pre,post,route,who,id,input,out,receipt,secure,
    ⟨j,delivery,earliest,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,entry,exit,later,payload app,read,account app,origins codec secure.clear read,
    fun h => app.no_replay h later,o,terms,pos,flow⟩

end SoraSwap.CodeEscrowSigned
