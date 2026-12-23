/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReferralPosted
import SoraSwap.WriterKey

/-!
Accrual signs the paying user, member and quantity. A claim signs the
member and takes the amount from the pre-call book. The host supplies
the asset-definition lookup independently. As in ReferralPosted, the
manager, credential directory and resolutions are fixed for the scan.
-/
namespace SoraSwap.CodeReferralSigned
open ReferralPosted (Manager Route Applied Ready At)
open ReferralExecution (Registry Call History)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes)

variable {n m : Nat}

abbrev Input (m : Nat) := Fin m × Option Nat

def signed (id : Fin m) : Call m → Input m
  | .accrue q _ => (id,some q)
  | _ => (id,none)

def arguments (c : Manager n m) (args : AssetPayload.Fields) : Route → Option (Input m)
  | .accrue => do
    let id ← (args.lookup "member").bind c.identify
    let q ← (args.lookup "amount").bind AssetNumber.quantity
    return (id,some q)
  | .claim => do return (← (args.lookup "member").bind c.identify,none)

def parse (c : Manager n m) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Input m) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← ReferralPosted.route input.signature.root
  return (actor,r,← arguments c input.args r)

def decode (users : Directory) (c : Manager n m) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n m) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

variable {c : Manager n m} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Call m}
  {id : Fin m} {t : Ticket} {d : Policy n} {a : Approval n} {s v start finish : Registry n m}
  {x : MultiSigner.Call n}

def Exact (c : Manager n m) (t : Ticket)
    (id : Fin m) (r : Route) (i : Call m) :=
  ReferralPosted.Fields c t id r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor id i) :
    Exact c a.ticket id r i := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ r.signature.keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : r.signature.keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor id i) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h


/-- Recover the *parsed* quantity too. The canonical spelling recorded in
Fields alone would require an inverse theorem about the decimal printer.
Here the approved native row fixes the amount returned by the parser. -/
theorem readback (app : Applied d c s x v a r actor id i)
    (one : ReferralPosted.step d c s (PostedHistory.batch x) = some v) :
    ReferralPosted.read c a.ticket r = some (id,i) := by
  have path : ReferralPosted.route (PostedHistory.batch x).name = some r := by
    change ReferralPosted.route x.inv.entry.name = some r
    rw [app.entry,ReferralPosted.named]
  have ident : ReferralPosted.identify c a.ticket = some id := by
    rw [ReferralPosted.identify,app.fields.1,Option.bind_some,app.fields.2.1]
  simp only [ReferralPosted.step,PostedHistory.lookup_iff.mpr app.approved,path,account app,
    Option.bind_eq_bind,Option.bind_some] at one
  obtain ⟨op,line,ops⟩ := app.payment
  have kind := app.fields.2.2
  cases r <;> cases i <;> try contradiction
  · rename_i q found
    cases amt : ReferralPosted.quantity a.ticket "amount" with
    | none => simp [ReferralPosted.read,ident,amt] at one
    | some value =>
      cases line
      have same : (PostedHistory.batch x).ops =
          [⟨c.config.asset,.transfer actor c.config.treasury q⟩] := ops
      simp [ReferralPosted.read,ident,amt,ReferralPosted.transfer,same] at one
      simp [ReferralPosted.read,ident,amt,one.1.2,kind.2]
  · simp [ReferralPosted.read,ident]

theorem decodedArgs (read : ReferralPosted.read c t r = some (id,i)) :
    arguments c t.args r = some (signed id i) := by
  cases r <;>
    simp only [ReferralPosted.read,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,Prod.mk.injEq] at read
  all_goals
    repeat' first | (obtain ⟨_,h,read⟩ := read) | (obtain ⟨rfl,rfl⟩ := read)
    simp_all only [ReferralPosted.quantity,ReferralPosted.identify,arguments,Option.bind_eq_bind,
      Option.bind_some,signed]
    rfl

theorem parsed (app : Applied d c s x v a r actor id i)
    (read : ReferralPosted.read c a.ticket r = some (id,i)) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,signed id i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have address := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : ReferralPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact ReferralPosted.named r
  simp [parse,WriterBody.input,address,guard,account app,route,decodedArgs read]

theorem prepared {users : Directory} {k : Nat} {prep : BrowserSubmission.Preparation}
    {input : WriterBody.Input} (h : WriterBody.prepared users k prep = some input) :
    prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k prep = parse c ρ (users k).account input := by
  have who : prep.raw.scope.account = (users k).account := by
    by_cases bad : prep.raw.scope.account = (users k).account
    · exact bad
    simp [WriterBody.prepared,WriterBody.parse,bad] at h
  exact ⟨who,by rw [prepare,h,Option.bind_some,who]⟩

/-- The sole native transfer for each successful call. The pending
balance is derived from prior funded accruals, never a claim argument. -/
def Paid (c : Manager n m) (t : Ticket) (s v : Registry n m) (actor : Fin n) (id : Fin m)
    (ops : List (Ledger.Op n)) : Route → Call m → Prop
  | .accrue,.accrue q found =>
    (s.book id).owner.isSome ∧ actor ≠ c.config.treasury ∧ found ∧
    c.definitionFound t = true ∧ 0 < q ∧ c.config.tick ∣ q ∧
    ops = [⟨c.config.asset,.transfer actor c.config.treasury q⟩] ∧
    (match (s.book id).parent with
    | none => (v.book id).pending = (s.book id).pending + q ∧
        ∀ k, k ≠ id → v.book k = s.book k
    | some p =>
      let portion := ReferralExecution.split c.config q
      id ≠ p ∧ (v.book id).pending = (s.book id).pending + portion ∧
      (v.book p).pending = (s.book p).pending + (q - portion) ∧
      portion * 10000 ≤ q * c.config.direct ∧ q * c.config.direct < (portion + c.config.tick) * 10000 ∧
      ∀ k, k ≠ id → k ≠ p → v.book k = s.book k)
  | .claim,.claim =>
    c.config.treasury ≠ actor ∧
    (s.book id).owner = some actor ∧ 0 < (s.book id).pending ∧ c.config.threshold ≤ (s.book id).pending ∧
    ops = [⟨c.config.asset,.transfer c.config.treasury actor (s.book id).pending⟩] ∧
    (v.book id).pending = 0 ∧ (v.book id).paid = (s.book id).paid + (s.book id).pending ∧
    (v.book id).count = (s.book id).count + 1 ∧
    ∀ who grant, ReferralExecution.execute c.config grant v id who .claim = none
  | _,_ => False

theorem paid (app : Applied d c s x v a r actor id i)
    (ready : Ready c s) : Paid c a.ticket s v actor id x.inv.ops r i := by
  have kind := app.fields.2.2
  cases r <;> cases i <;> try contradiction
  · obtain ⟨registered,_,found,_,away,_⟩ := ReferralExecution.accrued app.executed
    exact ⟨registered,away,found,app.funding ready⟩
  · exact ⟨(ReferralExecution.claimed app.executed).2.2.2.1,app.payout⟩

variable {p : Population} {xs : List (Step p n)} {k : Nat} {req : CanonicalRequest.Accepted}

def Origins (users : Directory) (c : Manager n m) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : CanonicalRequest.Accepted)
    (actor : Fin n) (r : Route) (input : Input m) :=
  ∀ j (e : BrowserSubmission.Event (p.context j)),
    SignerTimeline.Event.send j e ∈ events xs → p.verification j = p.verification k →
    CanonicalRequest.signed (p.sha j) e.project.req = CanonicalRequest.signed (p.sha k) req.val →
    ∃ delivery, e = .browser delivery ∧ req.val = delivery.sent.req ∧
      prepare users c ρ k delivery.prep = some (actor,r,input)

/-- Across all browser profiles sharing a verification key, release of
the same signed request gives the same signed input. -/
theorem origins {users : Directory} {input : Input m} (codec : ∀ j, p.fields j = BodyCodec.decode)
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

/-- The signed bytes uniquely determine all inputs of a successful call.
Accrual success forces its host availability check to be true. -/
theorem unique {users : Directory} {who : Fin n} {j : Fin m} {other : Route}
    {body : Bytes} {call : Call m} {s' v' : Registry n m} {u : Ticket} {ops ops' : List (Ledger.Op n)}
    (one : decode users c ρ k body = some (actor,r,signed id i))
    (two : decode users c ρ k body = some (who,other,signed j call))
    (first : Paid c t s v actor id ops r i)
    (second : Paid c u s' v' who j ops' other call) :
    actor = who ∧ r = other ∧ i = call ∧ id = j := by
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Option.some.inj (one.symm.trans two))
  obtain ⟨rfl,args⟩ := Prod.mk.inj rest
  cases r <;> cases i <;> cases call <;> try contradiction
  · simp only [signed,Prod.mk.injEq,Option.some.injEq] at args
    simp [args.1,args.2,first.2.2.1,second.2.2.1]
  · simp [signed] at args
    simp [args]

variable {before after : List (Row n)} {row : Row n}

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (ReferralPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor id i,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      History c.config v finish ∧
      Exact c a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      ReferralPosted.read c a.ticket r = some (id,i) ∧
      Paid c a.ticket s v actor id [row.op] r i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,earliest,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := ReferralPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,id,input,_,step,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  obtain ⟨op,_,ops⟩ := app.payment
  have len := congrArg List.length (ops.symm.trans receipt.inside)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have sides : left = [] ∧ right = [] := by
    constructor <;> apply List.length_eq_zero_iff.mp <;> omega
  obtain ⟨rfl,rfl⟩ := sides
  have flow := paid app entry.2.1
  rw [receipt.inside,List.nil_append] at flow
  have back := readback app step
  have parseOK := parsed app back
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (who,route,signed id input) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  exact ⟨l,call,tail,u,w,t,_,req,pre,post,route,who,id,input,receipt,secure,
    ⟨j,delivery,earliest,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,entry,exit,later,payload app,read,account app,origins codec secure.clear read,back,flow⟩

end SoraSwap.CodeReferralSigned
