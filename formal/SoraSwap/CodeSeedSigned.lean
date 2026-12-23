/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedPosted
import SoraSwap.WriterKey

/-!
A direct executor request fixes both sides. A factory request fixes
the sale and any inventory top-up. Its planned pair is independent
configuration. Retain the index of each transfer inside the batch.
-/
namespace SoraSwap.CodeSeedSigned
open SeedPosted (Manager Applied Route At State Ready History Action Mint)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes Accepted signed)
open Ledger (Op)

variable {n : Nat}

def arguments (c : Manager n) (args : AssetPayload.Fields) (r : Route) : Option Action := do
  let quantity := fun field => (args.lookup field).bind AssetNumber.quantity
  let id := (args.lookup "sale").bind c.identify
  match r with
  | .executor => return .direct (← quantity "amount_in") (← quantity "min_out")
  | .finalize => return .sale (← id) (some (← quantity "claim_inventory_amount"))
  | .seed => return .sale (← id) none

theorem arguments_eq (c : Manager n) (t : Ticket) (r : Route) :
    arguments c t.args r = SeedPosted.read c t r := by cases r <;> rfl

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Action) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← SeedPosted.route input.signature.root
  guard (r.mode = c.mode)
  return (actor,r,← arguments c input.args r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

def restore (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (req : CanonicalRequest.Request) : Option (Nat × Fin n × Route × Action) := do
  let ticket ← WriterBody.restore users k req
  return (c.now ticket,← parse c ρ (users k).account (WriterBody.input ticket))

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {i : Action}
  {k : Nat} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n} {req : Accepted} {users : Directory}

def Exact (c : Manager n) (t : Ticket) (r : Route) (i : Action) :=
  SeedPosted.Fields c t r i ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor i) : Exact c a.ticket r i := by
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

theorem parsed (app : Applied d c s x v a r actor i)
    (read : SeedPosted.read c a.ticket r = some i) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have addr := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : SeedPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact SeedPosted.named r
  have args := (arguments_eq c a.ticket r).trans read
  simp [parse,WriterBody.input,addr,guard,account app,route,app.mode,args]

theorem prepared {prep : BrowserSubmission.Preparation} {input : WriterBody.Input}
    (h : WriterBody.prepared users k prep = some input) :
    prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k prep = parse c ρ (users k).account input := by
  have who : prep.raw.scope.account = (users k).account := by
    by_cases bad : prep.raw.scope.account = (users k).account
    · exact bad
    simp [WriterBody.prepared,WriterBody.parse,bad] at h
  exact ⟨who,by rw [prepare,h,Option.bind_some,who]⟩

theorem unique {who : Fin n} {method : Route} {body : Bytes} {call : Action}
    (one : decode users c ρ k body = some (actor,r,i))
    (two : decode users c ρ k body = some (who,method,call)) :
    actor = who ∧ r = method ∧ i = call := by
  simpa only [Prod.mk.injEq] using Option.some.inj (one.symm.trans two)

/-- Equal signing messages agree on the HTTP timestamp and nonce. A
different accepted body with the same message requires a hash collision. -/
theorem message {other : Accepted} {who : Fin n} {method : Route} {call : Action}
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

variable {p : Population} {xs : List (Step p n)}

def Origins (users : Directory) (c : Manager n) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : Accepted) (actor : Fin n) (r : Route) (i : Action) :=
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

/-- The host checks the actual permission. For a checked entry that
can transfer, the only admissible role is AssetOps. -/
theorem role {entries : List AssetAccess.Entry} (app : Applied d c s x v a r actor i)
    (approved : AssetAccess.approved entries = true) (entry : x.inv.entry ∈ entries)
    (transfer : AssetAccess.Reach x.inv.entry.plan .transfer) :
    c.assetOps a.ticket = true ∧ x.inv.entry.mutable = true ∧ x.inv.entry.role = .assetOps := by
  refine ⟨app.granted,AssetAccess.mutating approved entry transfer,?_⟩
  apply Classical.byContradiction
  intro other
  have invalid := (AssetAccess.exception approved entry transfer other).2
  rw [app.entry] at invalid
  have names : r.name ≠ AssetAccess.stale ∧ r.name ≠ AssetAccess.sync := by cases r <;> decide
  exact invalid.elim (fun h => names.1 h.2) (fun h => names.2 h.2)

private theorem sameSale {j h : Nat} {q q' : Option Nat}
    (one : Applied d c s x v a r actor (.sale j q))
    (two : Applied d c s x v a r actor (.sale h q')) (ready : Ready c s) :
    Action.sale j q = .sale h q' := by
  have first := one.fields
  have second := two.fields
  have same : j = h := by
    have oneKey : SeedPosted.identify c a.ticket = some j := by
      cases r <;> cases q <;> try contradiction
      · rw [SeedPosted.identify,first.1,Option.bind_some,first.2.1]
      · rw [SeedPosted.identify,first.1,Option.bind_some,first.2]
    have twoKey : SeedPosted.identify c a.ticket = some h := by
      cases r <;> cases q' <;> try contradiction
      · rw [SeedPosted.identify,second.1,Option.bind_some,second.2.1]
      · rw [SeedPosted.identify,second.1,Option.bind_some,second.2]
    exact Option.some.inj (oneKey.symm.trans twoKey)
  subst h
  obtain ⟨_,_,_,_,_,_,before,_⟩ := one.sale ready
  obtain ⟨_,_,_,_,_,_,after,_⟩ := two.sale ready
  have sameQty := Nat.add_left_cancel (before.symm.trans after)
  cases r <;> cases q <;> cases q' <;> first | contradiction | rfl | exact congrArg _ (congrArg some sameQty)

theorem determined {j : Action} (one : Applied d c s x v a r actor i)
    (two : Applied d c s x v a r actor j) (ready : Ready c s) : i = j := by
  cases i <;> cases j
  · obtain ⟨_,_,_,_,_,_,_,_,_,m⟩ := one.direct
    obtain ⟨_,_,_,_,_,_,_,_,_,m'⟩ := two.direct
    have totals := m.counters.symm.trans m'.counters
    have base := Nat.add_left_cancel (congrArg SeedPosted.Counters.base totals)
    have quote := Nat.add_left_cancel (congrArg SeedPosted.Counters.quote totals)
    exact congr (congrArg Action.direct base) quote
  · have fields := one.fields
    have other := two.fields
    cases r <;> contradiction
  · have fields := one.fields
    have other := two.fields
    cases r <;> contradiction
  · exact sameSale one two ready

theorem readback (app : Applied d c s x v a r actor i) (ready : Ready c s)
    (one : SeedPosted.step d c s (PostedHistory.batch x) = some v) :
    SeedPosted.read c a.ticket r = some i := by
  have path : SeedPosted.route (PostedHistory.batch x).name = some r := by
    change SeedPosted.route x.inv.entry.name = some r
    rw [app.entry,SeedPosted.named]
  simp only [SeedPosted.step,PostedHistory.lookup_iff.mpr app.approved,path,account app,
    Option.bind_eq_bind,Option.bind_some] at one
  obtain ⟨task,read,rest⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨choice,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i guard
  obtain ⟨_,_,_,_,_,ops,_⟩ := guard
  obtain ⟨out,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  have same : v = choice.val.1 out := (Option.some.inj eq).symm
  have record : (choice.val.1 out).ledger = out := by
    obtain ⟨⟨next,lines⟩,good⟩ := choice
    cases good <;> rfl
  have parsed : Applied d c s x v a r actor task := by
    refine ⟨app.approved,app.entry,app.signature,app.address,app.authority,app.granted,
      app.mode,app.binding,SeedPosted.fields read,app.clock,⟨choice.val.1,?_,?_⟩,app.nonempty,app.actual⟩
    · change SeedPosted.Transition c s actor _ task (choice.val.1,(PostedHistory.batch x).ops)
      rw [ops,app.clock.2]
      exact choice.property
    · rw [same,record]
  rw [determined app parsed ready,read]

inductive Purpose where
  | inventory | stageBase | stageQuote | depositBase | depositQuote | treasury
  deriving DecidableEq, Repr

structure Line (n : Nat) where
  purpose : Purpose
  src : Fin n
  dst : Fin n
  coin : Ledger.Asset
  amount : Nat
  deriving DecidableEq, Repr

def Line.op (line : Line n) : Op n :=
  ⟨line.coin,.transfer line.src line.dst line.amount⟩

def pair (c : Manager n) (base quote : Nat) : List (Line n) :=
  [⟨.stageBase,c.factory.account,c.executor,c.base,base⟩,
   ⟨.stageQuote,c.factory.account,c.executor,c.quote,quote⟩,
   ⟨.depositBase,c.executor,c.vault,c.base,base⟩,
   ⟨.depositQuote,c.executor,c.vault,c.quote,quote⟩]

def sale (c : Manager n) (id : Nat) (actor : Fin n) (q base quote released : Nat) : List (Line n) :=
  (if q > 0 then [⟨.inventory,actor,c.factory.account,(c.factory.terms id).token,q⟩] else []) ++
    pair c base quote ++
    (if released > 0 then [⟨.treasury,c.factory.account,(c.factory.terms id).treasury,c.base,released⟩]
      else [])

structure Located (lines : List (Line n)) (left : List (Op n)) (op : Op n)
    (right : List (Op n)) : Prop where
  batch : lines.map Line.op = left ++ op :: right
  unique : (lines.map Line.purpose).Nodup
  size : 4 ≤ lines.length ∧ lines.length ≤ 6
  line : ∃ item, lines[left.length]? = some item ∧ item.op = op ∧ 0 < item.amount

variable {left right : List (Op n)} {op : Op n}

/-- Index by the actual prefix length. The other transfers need not
have amounts distinct from the one at this row. -/
theorem locate {lines : List (Line n)}
    (batch : lines.map Line.op = left ++ op :: right)
    (unique : (lines.map Line.purpose).Nodup)
    (size : 4 ≤ lines.length ∧ lines.length ≤ 6)
    (positive : ∀ item ∈ lines, 0 < item.amount) : Located lines left op right := by
  have hit : (lines.map Line.op)[left.length]? = some op := by
    rw [batch,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [List.getElem?_map] at hit
  obtain ⟨item,found,same⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨batch,unique,size,item,found,same,positive item (List.mem_of_getElem? found)⟩

theorem pairAt {base quote : Nat} (bp : 0 < base) (qp : 0 < quote)
    (ops : SeedPosted.stagePair c base quote ++ SeedPosted.depositPair c base quote =
      left ++ op :: right) : Located (pair c base quote) left op right := by
  apply locate
  · simpa [SeedPosted.stagePair,SeedPosted.depositPair,Liquidity.Projection.pair,
      AuctionSettlement.Projection.leg,bp,qp,pair,Line.op] using ops
  · simp [pair]
  · simp [pair]
  · simp [pair,bp,qp]

theorem saleAt {base quote id q released : Nat} (bp : 0 < base) (qp : 0 < quote)
    (ops : SeedPosted.refill c id actor q ++ (SeedPosted.stagePair c base quote ++
      (SeedPosted.depositPair c base quote ++
        AuctionSettlement.Projection.leg c.factory.account (c.factory.terms id).treasury c.base released)) =
      left ++ op :: right) : Located (sale c id actor q base quote released) left op right := by
  apply locate
  · by_cases top : 0 < q <;> by_cases paid : 0 < released <;>
      simpa [SeedPosted.refill,SeedPosted.stagePair,SeedPosted.depositPair,Liquidity.Projection.pair,
        AuctionSettlement.Projection.leg,bp,qp,top,paid,sale,pair,Line.op] using ops
  · by_cases top : 0 < q <;> by_cases paid : 0 < released <;> simp [sale,pair,top,paid]
  · by_cases top : 0 < q <;> by_cases paid : 0 < released <;> simp [sale,pair,top,paid]
  · by_cases top : 0 < q <;> by_cases paid : 0 < released <;> simp [sale,pair,top,paid,bp,qp]

def Paid (c : Manager n) (s v finish : State n) (actor : Fin n) (left : List (Op n))
    (op : Op n) (right : List (Op n)) (r : Route) : Action → Prop
  | .direct u w =>
    r = .executor ∧ actor = c.factory.account ∧ u ≤ s.free c.base ∧ w ≤ s.free c.quote ∧
    v.free c.base + u = s.free c.base ∧ v.free c.quote + w = s.free c.quote ∧
    v.sales = s.sales ∧ v.receipts = s.receipts ∧
    Located (pair c u w) left op right ∧ ∃ m, Mint c s v u w m
  | .sale id claim =>
    r = (if claim.isSome then .finalize else .seed) ∧
    id ∈ c.names ∧ actor = (c.factory.terms id).owner ∧
    (s.sales.sale id).phase ≠ .seeded ∧ (v.sales.sale id).phase = .seeded ∧
    v.sales.table.index id = 0 ∧ v.free = s.free ∧
    (v.sales.sale id).inventory = (s.sales.sale id).inventory + claim.getD 0 ∧
    finish.sales.sale id = v.sales.sale id ∧ finish.receipts id = v.receipts id ∧
    ∃ u w m released, c.plans id = some (u,w) ∧ Mint c s v u w m ∧
      v.receipts id = some ⟨u,w,m.minted,released⟩ ∧
      (v.sales.sale id).seed + w = (s.sales.sale id).seed ∧ released + u = (s.sales.sale id).raised ∧
      Located (sale c id actor (claim.getD 0) u w released) left op right

theorem paid (app : Applied d c s x v a r actor i) (initial : Ready c s) (later : History c v finish)
    (ops : x.inv.ops = left ++ op :: right) : Paid c s v finish actor left op right r i := by
  have fields := app.fields
  cases i with
  | direct u w =>
    have method : r = .executor := by cases r <;> first | rfl | contradiction
    obtain ⟨who,base,quote,all,sales,receipts,budget,free,m,mint⟩ := app.direct
    exact ⟨method,who,base,quote,budget,free,sales,receipts,
      pairAt mint.base mint.quote (all.symm.trans ops),m,mint⟩
  | sale id claim =>
    have method : r = (if claim.isSome then .finalize else .seed) := by
      cases r <;> cases claim <;> first | rfl | contradiction
    obtain ⟨known,who,first,done,cleared,free,inventory,u,w,m,released,plans,mint,receipt,
      balance,treasury,all,_⟩ := app.sale initial
    obtain ⟨kept,stable⟩ := later.retained id done
    exact ⟨method,known,who,first,done,cleared,free,inventory,kept,stable,u,w,m,released,plans,mint,
      receipt,balance,treasury,saleAt mint.base mint.quote (all.symm.trans ops)⟩

variable {before after : List (Row n)} {row : Row n}

/-- Surrounding batches and the exact split of this batch use two
different levels of state. The intermediate ledger states belong only
to this particular transfer. -/
structure Position (d : Policy n) (c : Manager n) (start s v finish : State n)
    (l : List (Step p n)) (x : MultiSigner.Call n) (tail : List (Step p n))
    (left : List (Op n)) (op : Op n) (right : List (Op n)) (u w : Ledger.State n) : Prop where
  prior : PostedHistory.scan (SeedPosted.step d c) start (PostedHistory.posted start.ledger l) = some s
  here : SeedPosted.step d c s (PostedHistory.batch x) = some v
  later : PostedHistory.scan (SeedPosted.step d c) v (PostedHistory.posted v.ledger tail) = some finish
  first : Ledger.run x.inv.auth s.ledger left = some u
  step : Ledger.step x.inv.auth u op = some w
  last : Ledger.run x.inv.auth w right = some v.ledger

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (SeedPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor i,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,i)) ∧
      Applied d c s x v a r actor i ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧ History c v finish ∧
      Exact c a.ticket r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r i ∧
      SeedPosted.read c a.ticket r = some i ∧
      restore d.users c d.resolve a.ticket.key req.val = some (c.now a.ticket,actor,r,i) ∧
      Paid c s v finish actor left row.op right r i ∧
      Position d c start s v finish l x tail left row.op right u w := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,early,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  obtain ⟨s,v,a,r,actor,i,first,one,last,prior,post,app,later⟩ :=
    (SeedPosted.verified initial scanned).each l call tail t receipt.history receipt.completed
      (by simp [receipt.inside])
  have eq := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj eq
  have back := readback app prior.ready one
  have parseOK := parsed app back
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (actor,r,i) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  refine ⟨l,call,tail,left,right,u,w,t,approval,req,s,v,r,actor,i,receipt,secure,
    ⟨j,delivery,early,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,prior,post,later,payload app,read,account app,origins codec secure.clear read,back,?_,
    paid app prior.ready later receipt.inside,first,one,?_,?_,receipt.step,?_⟩
  · simp only [restore,WriterBody.restored app.approved receipt.tag,Option.bind_eq_bind,
      Option.bind_some,parseOK]
    rfl
  · rw [post.ledger]; exact last
  · rw [prior.ledger]; exact receipt.first
  · rw [post.ledger]; exact receipt.last

end SoraSwap.CodeSeedSigned
