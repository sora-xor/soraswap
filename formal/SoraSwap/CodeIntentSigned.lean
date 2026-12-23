/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowSigned

/-!
The signed request identifies the caller, contract, route and its ABI
arguments, including the intent ID for all methods. Payment legs follow
from the retained offer and the solver's signed output. The proofs assume
a fixed credential directory, name and asset resolution, authenticated
height, and a checked journal.
-/
namespace SoraSwap.CodeIntentSigned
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

abbrev Input (n : Nat) := Nat × Call n

def signed (id : Nat) (i : Call n) : Input n := (id,i)

def arguments (c : Manager n) (ρ : Resolution n) (args : AssetPayload.Fields) :
    Route → Option (Input n)
  | .cancelIntent => do return (← (args.lookup "intent_id").bind c.identify,.cancel)
  | .fill => do
    let id ← (args.lookup "intent_id").bind c.identify
    let amount ← (args.lookup "amount_out").bind AssetNumber.quantity
    return (id,.fill amount)
  | .openIntent => do
    let id ← (args.lookup "intent_id").bind c.identify
    let input ← (args.lookup "input_asset").bind ρ.asset
    let output ← (args.lookup "output_asset").bind ρ.asset
    let amount ← (args.lookup "amount_in").bind AssetNumber.quantity
    let minimum ← (args.lookup "min_out").bind AssetNumber.quantity
    let bps ← (args.lookup "solver_fee_bps").bind AssetNumber.integer
    let deadline ← (args.lookup "deadline_slot").bind AssetNumber.integer
    let nonce ← (args.lookup "nonce").bind AssetNumber.integer
    return (id,.openIntent input output amount minimum bps deadline nonce)
  | _ => none

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Input n) := do
  guard (input.address = c.address ∧ c.venue = .router)
  let actor ← ρ.account caller
  let r ← EscrowPosted.route input.signature.root
  return (actor,r,← arguments c ρ input.args r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Call n}
  {id : Nat} {t : Ticket} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n} {out : Result n}

abbrev Exact (c : Manager n) := CodeEscrowSigned.Exact c

theorem payload (app : Applied d c s x v a r actor id i out) :
    Exact c d.resolve a.ticket id r i :=
  CodeEscrowSigned.payload app

theorem account (app : Applied d c s x v a r actor id i out) :
    d.resolve.account (d.users a.ticket.key).account = some actor :=
  CodeEscrowSigned.account app

theorem decodedArgs (venue : c.venue = .router) (app : Applied d c s x v a r actor id i out) :
    arguments c d.resolve a.ticket.args r = some (signed id i) := by
  have read := app.parsed
  have target := app.venue.trans venue
  cases r with
  | trigger | cancelEscrow | openEscrow | accept | refund => contradiction
  | _ =>
    simp only [EscrowPosted.read,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,Prod.mk.injEq] at read
    repeat' first | (obtain ⟨_,h,read⟩ := read) | (obtain ⟨rfl,rfl⟩ := read)
    simp_all only [EscrowPosted.asset,EscrowPosted.quantity,
      EscrowPosted.identify,EscrowPosted.integer,arguments,Option.bind_eq_bind,
      Option.bind_some,signed]
    rfl

theorem parsed (venue : c.venue = .router) (app : Applied d c s x v a r actor id i out) :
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

open EscrowExecution.Projection (perform fund resolve finish)
open EscrowJournal (leg booked record)
open EscrowPosted (context)

/-- The opening records every signed term. Fills and cancellations refer
to the same unchanged terms, including fee rate and deadline. Zero legs
are omitted, including output delivery on a self-fill. -/
def Paid (c : Manager n) (t : Ticket) (s v : State n) (actor : Fin n) (id : Nat)
    (o : Offer n) (ops : List (Ledger.Op n)) : Call n → Prop
  | .openIntent coin output q minimum bps expiry nonce =>
    s.book.book id = none ∧
    o = ⟨actor,coin,q,expiry.toNat,.intent output minimum bps.toNat nonce.toNat⟩ ∧
    coin ≠ output ∧ 0 < q ∧ 0 < minimum ∧ 0 ≤ bps ∧ bps ≤ 10000 ∧
    expiry ≥ c.now t ∧ 0 ≤ nonce ∧ c.config.tick coin ∣ q ∧
    v.book.book id = some ⟨o,c.now t,none⟩ ∧ ops = [⟨coin,.transfer actor c.config.custody q⟩]
  | .cancel =>
    ∃ opening, s.book.book id = some ⟨o,opening,none⟩ ∧ actor = o.owner ∧
    v.book.book id = some ⟨o,opening,some ⟨actor,c.now t,.cancelled⟩⟩ ∧
    ops = [⟨o.asset,.transfer c.config.custody o.owner o.amount⟩]
  | .fill q =>
    ∃ opened output minimum bps nonce cost,
      s.book.book id = some ⟨o,opened,none⟩ ∧ o.kind = .intent output minimum bps nonce ∧
      v.book.book id = some ⟨o,opened,some ⟨actor,c.now t,.filled q cost⟩⟩ ∧
      actor ≠ c.config.custody ∧ minimum ≤ q ∧ c.now t ≤ o.expiry ∧ c.config.tick output ∣ q ∧
      cost = Escrow.fee c.config o bps ∧ cost ≤ o.amount ∧ o.amount - cost + cost = o.amount ∧
      c.config.tick o.asset ∣ cost ∧ c.config.tick o.asset ∣ (o.amount - cost) ∧
      ops = leg output actor o.owner (if actor = o.owner then 0 else q) ++
        leg o.asset c.config.custody actor (o.amount - cost) ++
        leg o.asset c.config.custody c.config.fees cost ∧
      (∀ j, v.ledger.balance o.asset j + (if j = c.config.custody then o.amount else 0) =
        s.ledger.balance o.asset j + (if j = actor then o.amount - cost else 0) +
          (if j = c.config.fees then cost else 0)) ∧
      (∀ j, v.ledger.balance output j + (if j = actor then q else 0) =
        s.ledger.balance output j + (if j = o.owner then q else 0))
  | _ => False

private theorem issued {coin output q minimum : Nat} {bps expiry nonce : Int}
    (app : Applied d c s x v a r actor id (.openIntent coin output q minimum bps expiry nonce) out) :
    ∃ o, EscrowTerms.offer v id = some o ∧ 0 < o.amount ∧
      Paid c a.ticket s v actor id o x.inv.ops (.openIntent coin output q minimum bps expiry nonce) := by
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
      obtain ⟨_,diff,pos,min,lo,hi,live,nonneg,precise⟩ := guards
      let o : Offer n := ⟨actor,coin,q,expiry.toNat,.intent output minimum bps.toNat nonce.toNat⟩
      refine ⟨o,?_,pos,Option.isNone_iff_eq_none.mp fresh,rfl,diff,pos,min,lo,hi,live,
        nonneg,EscrowExecution.precision precise,?_,?_⟩
      · simp [Escrow.write,o,context]
      · simp [Escrow.write,o,context]
      · simpa [record,Escrow.write,booked,leg,Nat.ne_of_gt pos,context] using paid
    contradiction
  contradiction

private theorem cancelled (app : Applied d c s x v a r actor id .cancel out)
    (ready : Ready c s) :
    ∃ o, EscrowTerms.offer v id = some o ∧ 0 < o.amount ∧
      Paid c a.ticket s v actor id o x.inv.ops .cancel := by
  obtain ⟨⟨o,opening,prior⟩,seen,_,empty,ok⟩ :=
    EscrowExecution.selected (by trivial) app.executed
  cases empty
  have pos : 0 < o.amount := (ready.1.2 id _ seen).1
  have paid := app.payments
  rw [app.result,EscrowTerms.offer]
  rw [resolve] at ok
  split at ok
  · rename_i maker
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨o,?_,pos,opening,seen,maker.symm,?_,?_⟩
    · simp [finish,Escrow.write]
    · simp [finish,Escrow.write,context]
    · simpa [record,finish,Escrow.write,booked,leg,Nat.ne_of_gt pos] using paid
  contradiction

theorem paid {finishState : State n} (venue : c.venue = .router)
    (app : Applied d c s x v a r actor id i out) (ready : Ready c s)
    (later : History c.venue c.config v.book finishState.book) :
    ∃ o, EscrowTerms.offer finishState id = some o ∧ 0 < o.amount ∧
      Paid c a.ticket s v actor id o x.inv.ops i := by
  have one : ∃ o, EscrowTerms.offer v id = some o ∧ 0 < o.amount ∧
      Paid c a.ticket s v actor id o x.inv.ops i := by
    cases i with
    | openIntent => exact issued app
    | cancel => exact cancelled app ready
    | fill =>
      have route : r = .fill := by
        have fields := app.fields
        cases r <;> first | rfl | contradiction
      subst r
      obtain ⟨o,opening,output,minimum,bps,nonce,cost,found,terms,saved,rest⟩ := app.fill ready
      exact ⟨o,by rw [EscrowTerms.offer,saved]; rfl,(ready.1.2 id _ found).1,
        opening,output,minimum,bps,nonce,cost,found,terms,saved,rest⟩
    | _ =>
      have target := app.venue.trans venue
      have fields := app.fields
      cases r <;> contradiction
  obtain ⟨o,terms,positive,flow⟩ := one
  exact ⟨o,EscrowCash.retained (EscrowExecution.run later) terms,positive,flow⟩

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
the same signed request gives the same signed input. -/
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
    actor = who ∧ r = other ∧ i = call ∧ id = j := by
  obtain ⟨same,rest⟩ := Prod.mk.inj (Option.some.inj (one.symm.trans two))
  obtain ⟨method,args⟩ := Prod.mk.inj rest
  obtain ⟨ids,calls⟩ := Prod.mk.inj args
  exact ⟨same,method,calls,ids⟩

/-- Join two signed invocations at the retained intent. The maker determines
the minimum, deadline, fee rate and input asset. The solver fixes the
output amount, and only the maker can receive a cancellation refund. -/
theorem counterparty {maker : Fin n} {coin output q minimum : Nat} {bps expiry nonce : Int}
    {opening closed : Offer n} {fund bill : List (Ledger.Op n)}
    {u : Ticket} {first after : State n}
    (deposited : Paid c u first after maker id opening fund
      (.openIntent coin output q minimum bps expiry nonce))
    (depositTerms : EscrowTerms.offer finish id = some opening)
    (settled : Paid c t s v actor id closed bill i)
    (exitTerms : EscrowTerms.offer finish id = some closed)
    (exit : EscrowExecution.closing i) :
    fund = [⟨coin,.transfer maker c.config.custody q⟩] ∧
    match i with
    | .fill supplied =>
      let cost := Pricing.down (q * bps.toNat) 10000 (c.config.tick coin)
      minimum ≤ supplied ∧ c.now t ≤ expiry ∧ c.config.tick output ∣ supplied ∧
      q - cost + cost = q ∧
      bill = leg output actor maker (if actor = maker then 0 else supplied) ++
        leg coin c.config.custody actor (q - cost) ++ leg coin c.config.custody c.config.fees cost
    | .cancel => actor = maker ∧ bill = [⟨coin,.transfer c.config.custody maker q⟩]
    | _ => False := by
  cases Option.some.inj (exitTerms.symm.trans depositTerms)
  obtain ⟨_,rfl,_,_,_,_,_,valid,_,_,_,paid⟩ := deposited
  refine ⟨paid,?_⟩
  cases i with
  | fill supplied =>
    obtain ⟨_,_,_,_,_,cost,_,kind,_,_,price,live,tick,fee,_,total,_,_,sent,_⟩ := settled
    cases kind
    subst cost
    change c.now t ≤ expiry.toNat at live
    exact ⟨price,by omega,tick,total,sent⟩
  | cancel =>
    obtain ⟨_,_,owner,_,sent⟩ := settled
    exact ⟨owner,sent⟩
  | _ => contradiction

variable {before after : List (Row n)} {row : Row n}

theorem atRow (venue : c.venue = .router)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (EscrowPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor id i out,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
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
        Paid c a.ticket s v actor id o x.inv.ops i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,earliest,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := EscrowPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,id,input,out,_,_,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  obtain ⟨o,terms,pos,flow⟩ := paid venue app entry.2.1 later
  have parseOK := parsed venue app
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (who,route,signed id input) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  exact ⟨l,call,tail,left,right,u,w,t,_,req,pre,post,route,who,id,input,out,receipt,secure,
    ⟨j,delivery,earliest,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,entry,exit,later,payload app,read,account app,origins codec secure.clear read,
    fun h => app.no_replay h later,o,terms,pos,flow⟩

end SoraSwap.CodeIntentSigned
