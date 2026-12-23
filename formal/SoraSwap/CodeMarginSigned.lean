/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MarginPosted
import SoraSwap.WriterKey

/-!
The browser signs the account key on all three routes and the quantity
on deposits and withdrawals. Only deposits supply an explicit market.
For liquidation, the recorded collateral determines the payment to
the market controller. Posted segments exclude zero seizures.
-/
namespace SoraSwap.CodeMarginSigned
open MarginPosted (Manager Route Applied Ready At State Segment)
open MarginExecution (Call Update)
open MarginExecution.Projection (empty refresh)
open Markets.Margin (S health seize)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes)

variable {n m : Nat}

abbrev Input (m : Nat) := Fin m × Call

def signed (id : Fin m) (i : Call) : Input m := (id,i)

def arguments (c : Manager n m) (args : AssetPayload.Fields) (r : Route) :
    Option (Input m) := do
  let key : Option (Fin m) := do
    let name ← args.lookup "account_key"
    if c.other name then none else (List.finRange m).find? fun j => decide (c.name j = name)
  let amount := (args.lookup "amount").bind AssetNumber.quantity
  match r with
  | .deposit =>
    if args.lookup "market_id" = some c.market then return (← key,.deposit (← amount))
    else none
  | .withdraw => return (← key,.withdraw (← amount))
  | .liquidate => return (← key,.liquidate)

def parse (c : Manager n m) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Input m) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← MarginPosted.route input.signature.root
  return (actor,r,← arguments c input.args r)

def decode (users : Directory) (c : Manager n m) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n m) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

variable {c : Manager n m} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Call}
  {id : Fin m} {t : Ticket} {d : Policy n} {a : Approval n} {s v start finish : State n m}
  {x : MultiSigner.Call n} {out : Update n}

def Exact (c : Manager n m) (t : Ticket)
    (id : Fin m) (r : Route) (i : Call) :=
  MarginPosted.Local c t id ∧ MarginPosted.Fields c t r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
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
  exact ⟨app.key,app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor id i out) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

def amount (i : Call) (u : Update n) :=
  match i with
  | .deposit q | .withdraw q => u.amount = q
  | _ => True

private theorem fromInput
    (plan : MarginExecution.Projection.prepare c.config s.penalty actor (s.account id) i = some out) :
    amount i out := by
  cases i <;> first | trivial | skip
  · simp only [MarginExecution.Projection.prepare] at plan
    split at plan <;> cases plan
    rfl
  · rw [MarginExecution.Projection.prepare] at plan
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp plan
    dsimp only at rest
    split at rest <;> cases rest
    rfl

theorem readback (app : Applied d c s x v a r actor id i out)
    (one : MarginPosted.step d c s (PostedHistory.batch x) = some v) :
    MarginPosted.read c a.ticket r = some (id,i) := by
  have path : MarginPosted.route (PostedHistory.batch x).name = some r := by
    change MarginPosted.route x.inv.entry.name = some r
    rw [app.entry,MarginPosted.named]
  simp only [MarginPosted.step,PostedHistory.lookup_iff.mpr app.approved,path,account app,
    Option.bind_eq_bind,Option.bind_some] at one
  obtain ⟨⟨j,task⟩,read,rest⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨localKey,other⟩ := MarginPosted.fields read
  have same := MarginPosted.unambiguous app.key localKey rfl
  obtain ⟨v,plan,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i valid
  have eq : [MarginPosted.payment c.config out] = [MarginPosted.payment c.config v] :=
    app.payments.symm.trans valid.2.2.2.2
  have amountEq : out.amount = v.amount := by
    simp only [MarginPosted.payment,List.cons.injEq,Ledger.Op.mk.injEq,
      Ledger.Action.transfer.injEq] at eq
    exact eq.1.2.2.2
  have paid := fromInput (c := c) (s := s) app.prepared
  have parsed := fromInput (c := c) (s := s) plan
  have kind := app.fields
  rw [read,same]
  cases r <;> cases i <;> cases task <;> first | contradiction | rfl | skip
  all_goals
    simp only [amount] at paid parsed
    rw [paid.symm.trans (amountEq.trans parsed)]

theorem decodedArgs (read : MarginPosted.read c t r = some (id,i)) :
    arguments c t.args r = some (signed id i) := by
  cases r <;>
    simpa only [arguments,MarginPosted.read,MarginPosted.identify,MarginPosted.quantity,
      Option.bind_eq_bind,Option.bind_assoc,signed] using read

theorem parsed (app : Applied d c s x v a r actor id i out)
    (read : MarginPosted.read c a.ticket r = some (id,i)) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,signed id i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have address := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : MarginPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact MarginPosted.named r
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

def Paid (c : Manager n m) (s v : State n m) (actor : Fin n) (id : Fin m)
    (ops : List (Ledger.Op n)) : Route → Call → Prop
  | .deposit,.deposit q =>
    let p := (s.account id).getD (empty actor)
    0 < q ∧ c.config.tick ∣ q ∧ p.owner = actor ∧ actor ≠ c.config.vault ∧
      v.account id = some (refresh c.config {p with collateral := p.collateral + q}) ∧
      ops = [⟨c.config.asset,.transfer actor c.config.vault q⟩]
  | .withdraw,.withdraw q =>
    ∃ p, s.account id = some p ∧ p.owner = actor ∧ 0 < q ∧ c.config.tick ∣ q ∧ q ≤ p.collateral ∧
      v.account id = some (refresh c.config {p with collateral := p.collateral - q}) ∧
      c.config.threshold ≤ health (p.collateral - q) p.exposure c.config.weight ∧
      ops = [⟨c.config.asset,.transfer c.config.vault actor q⟩]
  | .liquidate,.liquidate =>
    ∃ p, s.account id = some p ∧ p.healthBps < c.config.threshold ∧
      0 < p.collateral ∧ p.collateral < p.exposure ∧
      seize p.collateral p.exposure s.penalty c.config.tick = p.collateral ∧
      v.account id = some { p with
        collateral := 0, exposure := 0, healthBps := 10000 * S, liquidations := p.liquidations + 1 } ∧
      ops = [⟨c.config.asset,.transfer c.config.vault c.config.controller p.collateral⟩] ∧
      (c.config.vault = c.config.controller →
        v.ledger.balance c.config.asset = s.ledger.balance c.config.asset)
  | _,_ => False

theorem paid (app : Applied d c s x v a r actor id i out)
    (ready : Ready c s) : Paid c s v actor id x.inv.ops r i := by
  have kind := app.fields
  cases r <;> cases i <;> try contradiction
  · exact app.deposit
  · exact app.liquidate ready
  · exact app.withdraw ready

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
    {body : Bytes} {call : Call}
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
    (scanned : PostedHistory.scan (MarginPosted.step d c) start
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
      Segment v finish ∧
      Exact c a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      MarginPosted.read c a.ticket r = some (id,i) ∧
      Paid c s v actor id [row.op] r i := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,earliest,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := MarginPosted.verified initial scanned
  obtain ⟨pre,post,other,route,who,id,input,result,_,step,_,entry,exit,app,later⟩ :=
    audit.each l call tail t receipt.history receipt.completed (by simp [receipt.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj same
  have len := congrArg List.length (app.payments.symm.trans receipt.inside)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have sides : left = [] ∧ right = [] := by
    constructor <;> apply List.length_eq_zero_iff.mp <;> omega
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

end SoraSwap.CodeMarginSigned
