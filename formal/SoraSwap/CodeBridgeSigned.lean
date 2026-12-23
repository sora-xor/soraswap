/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeApproval

/-!
Recover the typed actor and all bridge arguments from the request body
and the signing preparation. Decoding uses the fixed credential directory,
ABI, name mapping and account/asset resolution, without the approval book,
journal or ledger. The row theorem is for successful nonempty journal
entries. It uses the local registry and proof authority assumptions.
-/
namespace SoraSwap.CodeBridgeSigned
open BridgePosted (Manager Action State Route Fields Applied Ready History)
open AssetInstruction (Resolution)
open MultiSigner (Directory Step Row journal events)
open PostedHistory (Policy batch)
open SignerTimeline (Population)
open CanonicalRequest (Bytes)
open AssetPermit (Approval)
open CodePolicy (Loaded)

variable {n : Nat}

def arguments (c : Manager n) (ρ : Resolution n) (args : AssetPayload.Fields) (actor : Fin n) :
    Route → Option (Action n)
  | .register => do
    let key ← (args.lookup "asset_key").bind c.identify
    let coin ← (args.lookup "asset").bind ρ.asset
    let home ← (args.lookup "home_domain").bind AssetNumber.integer
    let dec ← (args.lookup "decimals").bind AssetNumber.integer
    return .register key coin home dec
  | .lock => do
    let path ← (args.lookup "route").bind c.identify
    let id ← (args.lookup "transfer").bind c.identify
    let recipient ← (args.lookup "recipient").bind c.identify
    let amount ← (args.lookup "amount").bind AssetNumber.quantity
    return .relay ⟨path,id,amount,.send actor recipient⟩
  | .finalize => do
    let path ← (args.lookup "route").bind c.identify
    let id ← (args.lookup "message_id").bind c.identify
    let recipient ← (args.lookup "recipient").bind ρ.account
    let amount ← (args.lookup "amount").bind AssetNumber.quantity
    return .relay ⟨path,id,amount,.receive actor recipient⟩

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Action n) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← BridgePosted.route input.signature.root
  return (actor,r,← arguments c ρ input.args actor r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

def units (c : Manager n) : Action n → Nat
  | .register .. => c.fee
  | .relay e => e.amount

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {op : Action n}
  {t : AssetIntent.Ticket} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n}

theorem quantity {bill : Ledger.Op n}
    (paid : BridgePosted.payment c s actor op = some bill) :
    LedgerScale.amount bill.action = units c op := by
  cases op with
  | register =>
    simp only [BridgePosted.payment] at paid
    split at paid <;> cases paid
    rfl
  | relay e =>
    obtain ⟨route,id,q,dir⟩ := e
    cases dir <;> simp only [BridgePosted.payment,Settlement.operation] at paid
    all_goals repeat' first | split at paid | cases paid | rfl

private theorem int_eq {i j : Int} (same : some i.repr = some j.repr) : i = j := by
  have h := congrArg (fun s : String => AssetNumber.signed s.toList) (Option.some.inj same)
  simpa only [AssetNumber.signed_repr,Option.some.injEq] using h

/-- A second interpretation of these fields charging the same quantity
must agree on all terms, including the direction-specific identity. -/
theorem fixed {other : Action n} (one : Fields c ρ t actor r op)
    (two : Fields c ρ t actor r other) (same : units c op = units c other) : op = other := by
  cases op with
  | register key coin home dec =>
    cases r <;> try contradiction
    obtain ⟨x,y,h,z⟩ := one
    cases other with
    | register =>
      obtain ⟨x',y',h',z'⟩ := two
      rw [BridgePosted.unambiguous x x' rfl,Option.some.inj (y.symm.trans y'),
        int_eq (h.symm.trans h'),int_eq (z.symm.trans z')]
    | relay => contradiction
  | relay e =>
    obtain ⟨route,id,q,dir⟩ := e
    cases other with
    | register => cases r <;> cases dir <;> contradiction
    | relay f =>
      obtain ⟨path,other,m,direction⟩ := f
      change q = m at same
      subst m
      cases r <;> cases dir <;> cases direction <;> try contradiction
      · obtain ⟨x,y,z,_,h⟩ := one
        obtain ⟨x',y',z',_,h'⟩ := two
        rw [BridgePosted.unambiguous x x' rfl,BridgePosted.unambiguous y y' rfl,
          Option.some.inj (z.symm.trans z'),h,h']
      · obtain ⟨x,y,z,_,h⟩ := one
        obtain ⟨x',y',z',_,h'⟩ := two
        rw [BridgePosted.unambiguous x x' rfl,BridgePosted.unambiguous y y' rfl,
          BridgePosted.unambiguous z z' rfl,h,h']

def Exact (c : Manager n) (ρ : Resolution n) (t : AssetIntent.Ticket)
    (actor : Fin n) (r : Route) (op : Action n) :=
  Fields c ρ t actor r op ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor op) :
    Exact c d.resolve a.ticket actor r op := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ r.signature.keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : r.signature.keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨app.fields,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor op) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

private theorem selected {u w : State n} (app : Applied d c s x v a r actor op)
    (checked : BridgePosted.step d c u (batch x) = some w) :
    BridgePosted.read c d.resolve a.ticket actor r = some op := by
  obtain ⟨b,chosen,rest⟩ := Option.bind_eq_some_iff.mp checked
  have same : b = a := Option.some.inj (chosen.symm.trans (PostedHistory.lookup_iff.mpr app.approved))
  subst b
  obtain ⟨route,entry,rest⟩ := Option.bind_eq_some_iff.mp rest
  have method : BridgePosted.route (batch x).name = some r := by
    change BridgePosted.route x.inv.entry.name = some r
    rw [app.entry]
    cases r <;> rfl
  cases Option.some.inj (entry.symm.trans method)
  obtain ⟨src,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj (who.symm.trans (account app))
  obtain ⟨other,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨bill,charge,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨paid,proposal,ops,_⟩ := app.posted
    have equal : [bill] = [paid] := guards.2.2.symm.trans ops
    cases (List.cons.inj equal).1
    rw [← fixed (BridgePosted.fields read) app.fields ((quantity charge).symm.trans (quantity proposal))]
    exact read
  contradiction

theorem parsed {u w : State n} (app : Applied d c s x v a r actor op)
    (checked : BridgePosted.step d c u (batch x) = some w) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,op) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have address := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : BridgePosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    cases r <;> rfl
  have exactArgs : arguments c d.resolve a.ticket.args actor r = some op := by
    have h := selected app checked
    cases r <;> exact h
  simp [parse,WriterBody.input,address,guard,account app,route,exactArgs]

theorem prepared {users : Directory} {k : Nat} {prep : BrowserSubmission.Preparation}
    {i : WriterBody.Input} (h : WriterBody.prepared users k prep = some i) :
    prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k prep = parse c ρ (users k).account i := by
  have who : prep.raw.scope.account = (users k).account := by
    by_cases bad : prep.raw.scope.account = (users k).account
    · exact bad
    simp [WriterBody.prepared,WriterBody.parse,bad] at h
  exact ⟨who,by rw [prepare,h,Option.bind_some,who]⟩

theorem unique {users : Directory} {k : Nat} {body : Bytes} {who : Fin n}
    {method : Route} {other : Action n}
    (read : decode users c ρ k body = some (actor,r,op))
    (also : decode users c ρ k body = some (who,method,other)) :
    actor = who ∧ r = method ∧ op = other := by
  cases Option.some.inj (read.symm.trans also)
  exact ⟨rfl,rfl,rfl⟩

/-- Without a checked trace, equality of signed bytes alone allows
a body hash collision. No hash injectivity is assumed. -/
theorem sameMessage {users : Directory} {k : Nat} {first second : CanonicalRequest.Accepted}
    {sha : Bytes → Bytes}
    (read : decode users c ρ k first.val.body = some (actor,r,op))
    (same : CanonicalRequest.signed sha first.val = CanonicalRequest.signed sha second.val) :
    decode users c ρ k second.val.body = some (actor,r,op) ∨
      first.val.body ≠ second.val.body ∧ sha first.val.body = sha second.val.body := by
  by_cases body : first.val.body = second.val.body
  · exact .inl (body ▸ read)
  exact .inr ⟨body,((CanonicalRequest.signed_iff first.property second.property sha).mp same).2.2.2.2.1⟩

variable {p : Population} {xs : List (Step p n)} {k : Nat} {req : CanonicalRequest.Accepted}

def Origins (users : Directory) (c : Manager n) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : CanonicalRequest.Accepted)
    (actor : Fin n) (r : Route) (op : Action n) :=
  ∀ j (e : BrowserSubmission.Event (p.context j)),
    SignerTimeline.Event.send j e ∈ events xs → p.verification j = p.verification k →
    CanonicalRequest.signed (p.sha j) e.project.req = CanonicalRequest.signed (p.sha k) req.val →
    ∃ delivery, e = .browser delivery ∧ req.val = delivery.sent.req ∧
      prepare users c ρ k delivery.prep = some (actor,r,op)

/-- The accepted shared audit compares actual requests for every observed
release with this public key and message, including other profiles. -/
theorem origins {users : Directory} (codec : ∀ j, p.fields j = BodyCodec.decode)
    (clear : SharedCheck.Clear xs k req)
    (read : decode users c ρ k req.val.body = some (actor,r,op)) :
    Origins users c ρ xs k req actor r op := by
  intro j e hit key same
  obtain ⟨delivery,rfl,eq⟩ := clear.browser j e hit key same
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  obtain ⟨input,body,parsed⟩ := Option.bind_eq_some_iff.mp read
  have fields : BodyCodec.decode req.val.body = (p.context j).fields delivery.sent.req.body := by
    rw [eq,← codec]; rfl
  simp only [WriterBody.decode,fields,bound.authority,bound.address,bound.entry,bound.payload] at body
  have valid : WriterBody.prepared users k delivery.prep = some input := body
  exact ⟨delivery,rfl,eq,(prepared valid).2.trans parsed⟩

def Retained (c : Manager n) (s finish : State n) (actor : Fin n) : Action n → Prop
  | .register id coin home dec => finish.entries id = some ⟨coin,actor,home,dec,c.fee⟩
  | .relay ⟨path,id,q,.send src target⟩ =>
    src = actor ∧ s.cash.outbound id = none ∧
      finish.cash.outbound id = some ⟨path,actor,target,q,s.cash.nextNonce path⟩ ∧
      s.cash.nextNonce path < finish.cash.nextNonce path
  | .relay ⟨_,id,_,.receive who _⟩ =>
    who = actor ∧ actor = c.controls.proofAuthority ∧
      s.cash.consumed id = false ∧ finish.cash.consumed id = true

theorem retained (app : Applied d c s x v a r actor op) (later : History c v finish) :
    Retained c s finish actor op := by
  cases op with
  | register id coin home dec => exact later.entries id _ app.listed.2.2.2.2.2.1
  | relay e =>
    obtain ⟨_,flow⟩ := later.flow app.routed.1
    obtain ⟨path,id,q,dir⟩ := e
    have keep := Settlement.monotone flow id path
    have fields := app.fields
    cases dir with
    | send src dst =>
      have same : src = actor := by cases r <;> first | contradiction | exact fields.2.2.2.2
      subst src
      obtain ⟨fresh,saved,next,_⟩ := app.locked
      have bound := keep.2.2
      rw [next] at bound
      exact ⟨rfl,fresh,keep.2.1 _ saved,bound⟩
    | receive who dst =>
      have same : who = actor := by cases r <;> first | contradiction | exact fields.2.2.2.2
      subst who
      obtain ⟨proof,fresh,spent,_⟩ := app.finalized
      exact ⟨rfl,proof,fresh,keep.1 spent⟩

variable {g : Loaded} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeBridgeImage.Checked g)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (BridgePosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor op,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,op)) ∧
      Applied d c s x v a r actor op ∧
      Exact c d.resolve a.ticket actor r op ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,op) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r op ∧
      BridgePosted.payment c s actor op = some row.op ∧
      LedgerScale.amount row.op.action = units c op ∧
      Retained c s finish actor op ∧
      ∀ z, CodeBridgeApproval.Reproduced g z c x.inv.auth s v actor [row.op] op := by
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,op,receipt,secure,
    ⟨j,delivery,earliest,signed⟩,app,_,_,later,_,image⟩ :=
    CodeBridgeApproval.atRow ok directory accepted codec initial scanned split
  obtain ⟨u',w',_,checked,_⟩ := PostedHistory.atCall scanned receipt.history receipt.completed
    (by simp [receipt.inside])
  have parseOK := parsed app checked
  have read : decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,op) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  obtain ⟨bill,payment,only,_⟩ := app.posted
  have singleton := only.symm.trans receipt.inside
  have sizes := congrArg List.length singleton
  simp only [List.length_append,List.length_cons,List.length_nil] at sizes
  have noLeft : left = [] := List.length_eq_zero_iff.mp (by omega)
  have noRight : right = [] := List.length_eq_zero_iff.mp (by omega)
  subst left right
  have posted : BridgePosted.payment c s actor op = some row.op := by
    rw [← (List.cons.inj singleton).1]
    exact payment
  exact ⟨l,x,tail,u,w,t,a,req,s,v,r,actor,op,receipt,secure,
    ⟨j,delivery,earliest,signed,(prepared signed.preparation).2.trans parseOK⟩,app,payload app,read,account app,
    origins codec secure.clear read,posted,quantity posted,retained app later,image⟩

end SoraSwap.CodeBridgeSigned
