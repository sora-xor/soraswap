/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OperatorPosted
import SoraSwap.WriterKey

/-!
The approved request binds a service and one of the four payment
routes. Only the two incoming calls take a signed amount. Withdrawals
and claims use the pending balance of the previously registered service.
Height, ledger admission and role grants are independent host inputs.
-/
namespace SoraSwap.CodeOperatorSigned
open OperatorPosted (Manager Route Applied Ready At State Segment)
open OperatorExecution (Task Result available owed)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes)

variable {n m : Nat}

abbrev Input (m : Nat) := Fin m × Task

def signed (id : Fin m) (i : Task) : Input m := (id,i)

def arguments (c : Manager n m) (args : AssetPayload.Fields) (r : Route) :
    Option (Input m) := do
  let name ← args.lookup "service"
  let id ← (List.finRange m).find? fun j => decide (c.name j = name)
  let amount := (args.lookup "amount").bind AssetNumber.quantity
  match r with
  | .accrue => return (id,.accrue (← amount))
  | .bond => return (id,.bond (← amount))
  | .claim => return (id,.claim)
  | .withdraw => return (id,.withdraw)

def parse (c : Manager n m) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Input m) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← OperatorPosted.route input.signature.root
  return (actor,r,← arguments c input.args r)

def decode (users : Directory) (c : Manager n m) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n m) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

variable {c : Manager n m} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Task}
  {id : Fin m} {t : Ticket} {d : Policy n} {a : Approval n} {s v start finish : State n m}
  {x : MultiSigner.Call n} {out : Result n m}

def Exact (c : Manager n m) (t : Ticket)
    (id : Fin m) (r : Route) (i : Task) :=
  t.args.lookup "service" = some (c.name id) ∧ OperatorPosted.Fields t r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor id i out) :
    Exact c a.ticket id r i := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ r.signature.keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : r.signature.keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨app.service,app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor id i out) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

/-- Incoming calls can recover the quantity from their unique payment.
Claims and withdrawals sign only the service. -/
def quantity : List (Ledger.Op n) → Option Nat
  | [⟨_,.transfer _ _ q⟩] => some q
  | _ => none

def amount (i : Task) (ops : List (Ledger.Op n)) :=
  match i with
  | .accrue q | .bond q => quantity ops = some q
  | _ => True

private theorem incoming {ctx : OperatorExecution.Context n}
    (ok : OperatorExecution.Projection.execute c.tick ctx s.book (.act id i) = some out) :
    amount i (OperatorPosted.payments out.receipt.flow) := by
  obtain ⟨_,_,_,_,plan,_,rfl⟩ := OperatorExecution.acted ok
  cases i <;> first | trivial | skip
  all_goals
    simp only [OperatorExecution.Projection.prepare] at plan
    split at plan <;> cases plan
    rfl

theorem readback (app : Applied d c s x v a r actor id i out)
    (one : OperatorPosted.step d c s (PostedHistory.batch x) = some v) :
    OperatorPosted.read c a.ticket r = some (id,i) := by
  have path : OperatorPosted.route (PostedHistory.batch x).name = some r := by
    change OperatorPosted.route x.inv.entry.name = some r
    rw [app.entry,OperatorPosted.named]
  simp only [OperatorPosted.step,PostedHistory.lookup_iff.mpr app.approved,path,account app,
    Option.bind_eq_bind,Option.bind_some] at one
  obtain ⟨⟨j,task⟩,read,rest⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨service,other⟩ := OperatorPosted.fields read
  have same := c.unique _ _ (Option.some.inj (app.service.symm.trans service))
  dsimp only at rest
  split at rest <;> try contradiction
  obtain ⟨u,ran,final⟩ := Option.bind_eq_some_iff.mp rest
  split at final <;> try contradiction
  rename_i exactOps
  have eq : OperatorPosted.payments out.receipt.flow = OperatorPosted.payments u.receipt.flow :=
    app.payments.symm.trans exactOps.1
  have paid := incoming (c := c) (s := s) app.executed
  have parsed := incoming (c := c) (s := s) ran
  rw [eq] at paid
  have kind := app.fields
  rw [read,same]
  cases r <;> cases i <;> cases task <;> first | contradiction | rfl | skip
  all_goals
    simp only [amount] at paid parsed
    rw [Option.some.inj (paid.symm.trans parsed)]

theorem decodedArgs (read : OperatorPosted.read c t r = some (id,i)) :
    arguments c t.args r = some (signed id i) := by
  cases r <;>
    simpa only [arguments,OperatorPosted.read,OperatorPosted.identify,OperatorPosted.quantity,
      Option.bind_eq_bind,Option.bind_assoc,signed] using read

theorem parsed (app : Applied d c s x v a r actor id i out)
    (read : OperatorPosted.read c a.ticket r = some (id,i)) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,signed id i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have address := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : OperatorPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact OperatorPosted.named r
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

def Paid (c : Manager n m) (t : Ticket) (s v : State n m) (actor : Fin n) (id : Fin m)
    (ops : List (Ledger.Op n)) : Route → Task → Prop
  | .accrue,.accrue q =>
    ∃ y, s.book.book id = some y ∧ 0 < q ∧ actor ≠ y.terms.feeVault ∧
      available .fees v.book id = y.funds.fees + q ∧
      ops = [⟨y.terms.fee,.transfer actor y.terms.feeVault q⟩] ∧
      owed s.book y.terms.fee actor + q ≤ s.ledger.balance y.terms.fee actor
  | .bond,.bond q =>
    ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧ 0 < q ∧ actor ≠ y.terms.bondVault ∧
      (v.book.book id).map (fun z => z.funds.bonded) = some (y.funds.bonded + q) ∧
      ops = [⟨y.terms.bond,.transfer actor y.terms.bondVault q⟩] ∧
      owed s.book y.terms.bond actor + q ≤ s.ledger.balance y.terms.bond actor
  | .claim,.claim =>
    ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧ y.funds.jailed = false ∧
      y.terms.minimum ≤ y.funds.bonded ∧ y.funds.healthy ∧ 0 < y.funds.fees ∧
      available .fees v.book id = 0 ∧ y.terms.feeVault ≠ actor ∧
      ops = [⟨y.terms.fee,.transfer y.terms.feeVault actor y.funds.fees⟩]
  | .withdraw,.withdraw =>
    ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧ y.funds.due ≤ c.now t ∧
      0 < y.funds.pending ∧ c.tick y.terms.bond ∣ y.funds.pending ∧
      available .pending v.book id = 0 ∧ y.terms.bondVault ≠ actor ∧
      ops = [⟨y.terms.bond,.transfer y.terms.bondVault actor y.funds.pending⟩]
  | _,_ => False

theorem paid (app : Applied d c s x v a r actor id i out)
    (ready : Ready c s) : Paid c a.ticket s v actor id x.inv.ops r i := by
  have kind := app.fields
  cases r <;> cases i <;> try contradiction
  · exact app.accrue
  · exact app.bond
  · exact app.claim ready
  · exact app.withdraw ready

theorem granted (app : Applied d c s x v a r actor id i out) :
    c.assetOps a.ticket = true ∧ s.slot ≤ c.now a.ticket ∧ v.slot = c.now a.ticket := by
  have allow := (OperatorExecution.authorized app.executed).1
  have kind := app.fields
  refine ⟨?_,app.monotone,by rw [app.result]⟩
  cases i with
  | heartbeat => cases r <;> contradiction
  | _ => exact allow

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

theorem unique {users : Directory} {who : Fin n} {j : Fin m} {other : Route}
    {body : Bytes} {call : Task}
    (one : decode users c ρ k body = some (actor,r,signed id i))
    (two : decode users c ρ k body = some (who,other,signed j call)) :
    actor = who ∧ r = other ∧ id = j ∧ i = call := by
  simpa only [signed,Prod.mk.injEq] using Option.some.inj (one.symm.trans two)

variable {before after : List (Row n)} {row : Row n}

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (OperatorPosted.step d c) start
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
      (∃ rs, Segment c v finish rs) ∧
      Exact c a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      OperatorPosted.read c a.ticket r = some (id,i) ∧
      Paid c a.ticket s v actor id [row.op] r i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,earliest,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := OperatorPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,id,input,result,_,step,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  have len := congrArg List.length (app.payments.symm.trans receipt.inside)
  simp only [List.length_append,List.length_cons] at len
  have sides : left = [] ∧ right = [] := by
    cases h : result.receipt.flow <;> simp [h,OperatorPosted.payments] at len
    all_goals constructor <;> apply List.length_eq_zero_iff.mp <;> omega
  obtain ⟨rfl,rfl⟩ := sides
  have flow := paid app entry.ready
  rw [receipt.inside,List.nil_append] at flow
  have back := readback app step
  have parseOK := parsed app back
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (who,route,signed id input) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  exact ⟨l,call,tail,u,w,t,_,req,pre,post,route,who,id,input,result,receipt,secure,
    ⟨j,delivery,earliest,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,entry,exit,later,payload app,read,account app,origins codec secure.clear read,back,flow⟩

end SoraSwap.CodeOperatorSigned
