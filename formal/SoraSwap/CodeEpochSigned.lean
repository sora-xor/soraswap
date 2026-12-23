/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionPosted
import SoraSwap.WriterKey

/-!
Signed requests for the epoch auction. A submission fixes the side,
ledger quantity and limit. Cancellation and settlement sign only the
global order name. The checked book or archive supplies the recipient
and amounts. A payout and a refund may have equal magnitudes, so retain
the index of the selected ledger operation inside the signed batch.
-/
namespace SoraSwap.CodeEpochSigned
open AuctionPosted (Manager Applied Route At State Ready Retained Action)
open AuctionSettlement (Slot Epoch Receipt)
open AuctionSettlement.Projection (unit transfers leg)
open AuctionEpoch (current)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open MultiSigner (Directory Step Row ledger journal events)
open PostedHistory (Policy)
open SignerTimeline (Population)
open CanonicalRequest (Bytes Accepted signed)
open Ledger (Op)

variable {n : Nat}

def arguments (c : Manager n) (args : AssetPayload.Fields) (r : Route) :
    Option (Nat × Action) := do
  let number := fun field => (args.lookup field).bind CoverPosted.natural
  let id ← (args.lookup "order_id").bind c.identify
  match r with
  | .submit => return (id,.submit (← number "side")
      (← (args.lookup "amount").bind AssetNumber.quantity) (← number "limit_tick"))
  | .cancel => return (id,.cancel)
  | .settle => return (id,.settle)

theorem arguments_eq (c : Manager n) (t : Ticket) (r : Route) :
    arguments c t.args r = AuctionPosted.read c t r := by cases r <;> rfl

def parse (c : Manager n) (ρ : Resolution n) (caller : String) (input : WriterBody.Input) :
    Option (Fin n × Route × Nat × Action) := do
  guard (input.address = c.address)
  let actor ← ρ.account caller
  let r ← AuctionPosted.route input.signature.root
  guard (AuctionPosted.allowed c input.signature.root)
  return (actor,r,← arguments c input.args r)

def decode (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat) (body : Bytes) :=
  (WriterBody.decode users k body).bind (parse c ρ (users k).account)

def prepare (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (prep : BrowserSubmission.Preparation) :=
  (WriterBody.prepared users k prep).bind (parse c ρ prep.raw.scope.account)

def restore (users : Directory) (c : Manager n) (ρ : Resolution n) (k : Nat)
    (req : CanonicalRequest.Request) : Option (Nat × Fin n × Route × Nat × Action) := do
  let ticket ← WriterBody.restore users k req
  return (c.now ticket,← parse c ρ (users k).account (WriterBody.input ticket))

variable {c : Manager n} {ρ : Resolution n} {actor : Fin n} {r : Route} {id : Nat} {i : Action}
  {k : Nat} {d : Policy n} {a : Approval n} {s v start finish : State n}
  {x : MultiSigner.Call n} {req : Accepted} {users : Directory}

def Exact (c : Manager n) (t : Ticket) (r : Route) (id : Nat) (i : Action) :=
  (AuctionPosted.Local c t id ∧ AuctionPosted.Fields t r i) ∧ AssetPayload.encode t.args = t.fields "payload" ∧
    (t.args.map Prod.fst).Perm r.signature.keys ∧ (t.args.map Prod.fst).Nodup

theorem payload (app : Applied d c s x v a r actor id i) : Exact c a.ticket r id i := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have valid := issued.valid.read
  rw [app.signature] at valid
  have safe : ∀ key ∈ r.signature.keys, ':' ∉ BodyCodec.quote key := by
    cases r <;> decide +kernel
  have unique : r.signature.keys.Nodup := by cases r <;> decide +kernel
  obtain ⟨shape,text⟩ := (AssetPayload.read_iff safe).mp valid
  exact ⟨⟨app.key,app.fields⟩,text,shape,shape.nodup_iff.mpr unique⟩

theorem account (app : Applied d c s x v a r actor id i) :
    d.resolve.account (d.users a.ticket.key).account = some actor := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have h := app.authority
  rwa [issued.valid.authority,Option.bind_some] at h

theorem allowed (app : Applied d c s x v a r actor id i) :
    AuctionPosted.allowed c a.ticket.signature.root = true := by
  have fields := app.fields
  rw [app.signature,AuctionPosted.allowed]
  change (AuctionPosted.route r.name).any _ = true
  rw [AuctionPosted.named]
  cases i with
  | submit =>
    obtain ⟨_,_,_,phase,_⟩ := app.submitted
    rw [phase]
    cases r <;> first | rfl | contradiction
  | cancel =>
    obtain ⟨_,_,_,_,phase,_⟩ := app.cancelled
    rw [phase]
    cases r <;> first | rfl | contradiction
  | settle =>
    obtain ⟨_,_,_,_,phase,_⟩ := app.settled
    rw [phase]
    cases r <;> first | rfl | contradiction

theorem parsed (app : Applied d c s x v a r actor id i)
    (read : AuctionPosted.read c a.ticket r = some (id,i)) :
    parse c d.resolve (d.users a.ticket.key).account (WriterBody.input a.ticket) =
      some (actor,r,id,i) := by
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  have addr := Option.some.inj (issued.valid.address.symm.trans app.address)
  have route : AuctionPosted.route a.ticket.signature.root = some r := by
    rw [app.signature]
    exact AuctionPosted.named r
  have args := (arguments_eq c a.ticket r).trans read
  simp [parse,WriterBody.input,addr,guard,account app,route,allowed app,args]

theorem prepared {prep : BrowserSubmission.Preparation} {input : WriterBody.Input}
    (h : WriterBody.prepared users k prep = some input) :
    prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k prep = parse c ρ (users k).account input := by
  have who : prep.raw.scope.account = (users k).account := by
    by_cases bad : prep.raw.scope.account = (users k).account
    · exact bad
    simp [WriterBody.prepared,WriterBody.parse,bad] at h
  exact ⟨who,by rw [prepare,h,Option.bind_some,who]⟩

theorem unique {who : Fin n} {method : Route} {body : Bytes} {otherId : Nat} {call : Action}
    (one : decode users c ρ k body = some (actor,r,id,i))
    (two : decode users c ρ k body = some (who,method,otherId,call)) :
    actor = who ∧ r = method ∧ id = otherId ∧ i = call := by
  simpa only [Prod.mk.injEq] using Option.some.inj (one.symm.trans two)

/-- Equal signing messages agree on the HTTP timestamp and nonce. A
different accepted body with the same message requires a hash collision. -/
theorem message {other : Accepted} {who : Fin n} {method : Route} {otherId : Nat} {call : Action}
    (one : decode users c ρ k req.val.body = some (actor,r,id,i))
    (two : decode users c ρ k other.val.body = some (who,method,otherId,call))
    (sha : Bytes → Bytes) (same : signed sha req.val = signed sha other.val) :
    req.val.timestamp = other.val.timestamp ∧ req.val.nonce = other.val.nonce ∧
      ((req.val.body = other.val.body ∧ actor = who ∧ r = method ∧ id = otherId ∧ i = call) ∨
       (req.val.body ≠ other.val.body ∧ sha req.val.body = sha other.val.body)) := by
  obtain ⟨_,_,_,_,digest,time,nonce⟩ := (CanonicalRequest.signed_iff req.property other.property sha).mp same
  refine ⟨time,nonce,?_⟩
  by_cases eq : req.val.body = other.val.body
  · rw [eq] at one
    exact .inl ⟨eq,unique one two⟩
  · exact .inr ⟨eq,digest⟩

variable {p : Population} {xs : List (Step p n)}

def Origins (users : Directory) (c : Manager n) (ρ : Resolution n)
    (xs : List (Step p n)) (k : Nat) (req : Accepted) (actor : Fin n) (r : Route) (id : Nat) (i : Action) :=
  ∀ j (e : BrowserSubmission.Event (p.context j)),
    SignerTimeline.Event.send j e ∈ events xs → p.verification j = p.verification k →
    signed (p.sha j) e.project.req = signed (p.sha k) req.val →
    ∃ delivery, e = .browser delivery ∧ req.val = delivery.sent.req ∧
      delivery.prep.raw.scope.account = (users k).account ∧
      prepare users c ρ k delivery.prep = some (actor,r,id,i)

theorem origins (codec : ∀ j, p.fields j = BodyCodec.decode)
    (clear : SharedCheck.Clear xs k req)
    (read : decode users c ρ k req.val.body = some (actor,r,id,i)) :
    Origins users c ρ xs k req actor r id i := by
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
theorem role {entries : List AssetAccess.Entry} (app : Applied d c s x v a r actor id i)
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

private theorem sameInt {u v : Nat} {text : Option String}
    (one : text = some (u : Int).repr) (two : text = some (v : Int).repr) : u = v := by
  have h := AssetNumber.signed_repr (u : Int)
  rw [Option.some.inj (one.symm.trans two),AssetNumber.signed_repr] at h
  exact Int.ofNat_inj.mp (Option.some.inj h).symm

/-- The parsed integer fields agree by their canonical text. The submitted
ledger amount is also fixed independently by the transfer. -/
theorem determined {id' : Nat} {j : Action} (one : Applied d c s x v a r actor id i)
    (two : Applied d c s x v a r actor id' j) : (id,i) = (id',j) := by
  have key := AuctionPosted.unambiguous one.key two.key rfl
  subst id'
  have first := one.fields
  have second := two.fields
  cases r <;> cases i <;> cases j <;> first | rfl | contradiction | skip
  rename_i side q limit side' q' limit'
  have sides := sameInt (u := side) (v := side') first.1 second.1
  have limits := sameInt (u := limit) (v := limit') first.2.2 second.2.2
  obtain ⟨_,_,_,_,_,_,_,_,before,_⟩ := one.submitted
  obtain ⟨_,_,_,_,_,_,_,_,after,_⟩ := two.submitted
  have action := congrArg Ledger.Op.action (List.cons.inj (before.symm.trans after)).1
  have amount : q = q' := (Ledger.Action.transfer.inj action).2.2
  rw [sides,limits,amount]

theorem readback (app : Applied d c s x v a r actor id i)
    (one : AuctionPosted.step d c s (PostedHistory.batch x) = some v) :
    AuctionPosted.read c a.ticket r = some (id,i) := by
  have path : AuctionPosted.route (PostedHistory.batch x).name = some r := by
    change AuctionPosted.route x.inv.entry.name = some r
    rw [app.entry,AuctionPosted.named]
  simp only [AuctionPosted.step,PostedHistory.lookup_iff.mpr app.approved,path,account app,
    Option.bind_eq_bind,Option.bind_some] at one
  obtain ⟨⟨order,task⟩,read,rest⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨plan,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i guard
  obtain ⟨_,_,_,ops⟩ := guard
  obtain ⟨out,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  have parsed : Applied d c s x v a r actor order task := by
    refine ⟨app.approved,app.entry,app.signature,app.address,app.authority,app.granted,
      (AuctionPosted.fields read).1,(AuctionPosted.fields read).2,app.time,app.monotone,
      ⟨plan,?_,ops,?_,?_⟩,app.actual⟩
    · rw [app.time]; exact prep
    · rw [← Option.some.inj eq]
    · rw [← Option.some.inj eq]
  rw [determined app parsed,read]

theorem orderOnly (app : Applied d c s x v a r actor id i) (exit : i = .cancel ∨ i = .settle) :
    a.ticket.args = [("order_id",c.name id)] := by
  obtain ⟨⟨key,fields⟩,_,shape,_⟩ := payload app
  have keys : r.signature.keys = ["order_id"] := by
    rcases exit with rfl | rfl <;> cases r <;> first | rfl | contradiction
  rw [keys] at shape
  have len : a.ticket.args.length = 1 :=
    (List.length_map (f := Prod.fst) (as := a.ticket.args)).symm.trans shape.length_eq
  obtain ⟨⟨field,value⟩,args⟩ := List.length_eq_one_iff.mp len
  have raw := key.1
  rw [args] at raw shape ⊢
  have fieldName : field = "order_id" := (List.cons.inj (List.perm_singleton.mp shape)).1
  simp [fieldName] at raw
  rw [fieldName,raw]

inductive Purpose where
  | proceeds | refund
  deriving DecidableEq, Repr

structure Line where
  purpose : Purpose
  coin : Ledger.Asset
  amount : Nat
  deriving DecidableEq, Repr

def Line.op (vault actor : Fin n) (line : Line) : Op n :=
  ⟨line.coin,.transfer vault actor line.amount⟩

variable {left right : List (Op n)} {op : Op n}

/-- An active book call consists of exactly one transfer. -/
structure Single (s v : State n) (src dst : Fin n) (coin : Ledger.Asset) (q : Nat)
    (left : List (Op n)) (op : Op n) (right : List (Op n)) : Prop where
  alone : left = [] ∧ right = []
  transfer : op = ⟨coin,.transfer src dst q⟩
  positive : 0 < q
  distinct : src ≠ dst
  debit : v.ledger.balance coin src + q = s.ledger.balance coin src
  credit : v.ledger.balance coin dst = s.ledger.balance coin dst + q
  other : ∀ a, a ≠ coin → v.ledger.balance a = s.ledger.balance a

theorem single {src dst : Fin n} {coin q : Nat}
    (batch : x.inv.ops = [⟨coin,.transfer src dst q⟩])
    (ops : x.inv.ops = left ++ op :: right) (positive : 0 < q) (distinct : src ≠ dst)
    (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger) :
    Single s v src dst coin q left op right := by
  have eq := ops.symm.trans batch
  cases left with
  | cons h t => simp at eq
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at eq
    rw [batch] at ran
    obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj done
    have balance := (Ledger.exact_step ok).2.1
    refine ⟨⟨rfl,eq.2⟩,eq.1,positive,distinct,?_,?_,fun _ diff => (Ledger.frame ok _ diff).2.2⟩
    · simpa [Ledger.debit,Ledger.credit,distinct] using (balance src).2
    · simpa [Ledger.debit,Ledger.credit,Ne.symm distinct] using (balance dst).2

def legs (received returned : Ledger.Asset) (out change : Nat) : List Line :=
  (if 0 < out then [⟨.proceeds,received,out⟩] else []) ++
    (if 0 < change then [⟨.refund,returned,change⟩] else [])

/-- An ask sells base, so its proceeds are quote even though the receipt
also records the base sold. Either side can have only a refund. -/
def lines (c : Manager n) (e : Epoch) (o : Slot) (y : Receipt) : List Line :=
  if o.bid then legs c.pool.base c.pool.quote
    (y.baseOut * unit e.baseScale) (y.quoteRefund * unit e.quoteScale)
  else legs c.pool.quote c.pool.base
    (y.quoteOut * unit e.quoteScale) (y.baseRefund * unit e.baseScale)

structure Located (c : Manager n) (actor : Fin n) (ls : List Line) (left : List (Op n))
    (op : Op n) (right : List (Op n)) : Prop where
  batch : ls.map (Line.op c.pool.vault actor) = left ++ op :: right
  unique : (ls.map Line.purpose).Nodup ∧ (ls.map Line.coin).Nodup
  size : ls.length ∈ [1,2]
  line : ∃ item, ls[left.length]? = some item ∧ item.op c.pool.vault actor = op ∧ 0 < item.amount

theorem locate {a b out change : Nat} (distinct : a ≠ b)
    (ops : leg c.pool.vault actor a out ++ leg c.pool.vault actor b change =
      left ++ op :: right) :
    Located c actor (legs a b out change) left op right := by
  have batch : (legs a b out change).map (Line.op c.pool.vault actor) = left ++ op :: right := by
    by_cases first : 0 < out <;> by_cases second : 0 < change <;>
      (rw [← ops]; simp [legs,leg,first,second,Line.op])
  have hit : ((legs a b out change).map (Line.op c.pool.vault actor))[left.length]? = some op := by
    rw [batch,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [List.getElem?_map] at hit
  obtain ⟨item,found,same⟩ := Option.map_eq_some_iff.mp hit
  have inside := List.mem_of_getElem? found
  refine ⟨batch,?_,?_,item,found,same,?_⟩
  all_goals
    by_cases first : 0 < out <;> by_cases second : 0 < change <;>
      simp [legs,first,second,distinct] at inside ⊢
  all_goals grind

theorem settleAt {e : Epoch} {o : Slot} {y : Receipt}
    (ops : transfers e o y c.pool.vault actor c.pool.base c.pool.quote = left ++ op :: right) :
    Located c actor (lines c e o y) left op right := by
  cases bid : o.bid <;> simp only [transfers,lines,bid,Bool.false_eq_true,ite_false,ite_true] at ops ⊢
  · exact locate c.pool.distinct.symm ops
  · exact locate c.pool.distinct ops

/-- Exiting an order precludes another admitted operation on the same
ID throughout any continuation preserving cancellations and paid IDs. -/
def Retired (c : Manager n) (finish : State n) (id : Nat) : Prop :=
  ∀ (z : State n), Retained finish z → ∀ other call next approval path who action,
    ¬ Applied other c z call next approval path who id action

theorem separate (app : Applied d c s x v a r actor id .settle) :
    c.pool.vault ≠ actor := by
  obtain ⟨_,prep,_⟩ := app.prepared
  cases phase : c.phase with
  | active => simp [AuctionPosted.prepare,phase] at prep
  | closed =>
    simp only [AuctionPosted.prepare,phase] at prep
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp prep
    obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest <;> try contradiction
    split at rest <;> first | assumption | contradiction

theorem retired (app : Applied d c s x v a r actor id i) (initial : Ready c s)
    (exit : i = .cancel ∨ i = .settle) (later : Retained v finish) :
    Retired c finish id :=
  fun _ beyond _ _ _ _ _ _ _ => app.no_repeat initial exit (later.trans beyond)

def Paid (c : Manager n) (s v finish : State n) (t : Ticket) (actor : Fin n)
    (left : List (Op n)) (op : Op n) (right : List (Op n)) (r : Route) (id : Nat) : Action → Prop
  | .submit side q limit =>
    r = .submit ∧ (side = 1 ∨ side = 2) ∧
    Single s v actor c.pool.vault (if side == 1 then c.pool.quote else c.pool.base) q left op right ∧
    ∃ cfg amount, c.phase = .active cfg false ∧ cfg.start ≤ v.slot ∧ v.slot < cfg.deadline ∧
      cfg.reserved id = false ∧ s.book.lookup id = none ∧ v.paid = s.paid ∧
      0 < limit ∧ cfg.grid.lower ≤ limit ∧ limit ≤ cfg.grid.upper ∧
      (limit - cfg.grid.lower) % cfg.grid.spacing = 0 ∧
      0 < amount ∧ q = amount * AuctionPosted.scale cfg (side == 1) ∧
      v.book.lookup id = some (⟨id,actor,⟨side == 1,amount,limit,1⟩⟩,
        s.book.free.headD s.book.rows.length)
  | .cancel =>
    r = .cancel ∧ t.args = [("order_id",c.name id)] ∧ Retired c finish id ∧
    ∃ cfg paused o j, c.phase = .active cfg paused ∧ v.slot < cfg.deadline ∧
      s.book.lookup id = some (o,j) ∧ o.id = id ∧ j < 64 ∧ o.owner = actor ∧
      o.slot.status = 1 ∧ v.paid = s.paid ∧
      v.book.lookup id = some (AuctionBook.Projection.cancelled o,j) ∧
      finish.book.lookup id = some (AuctionBook.Projection.cancelled o,j) ∧
      Single s v c.pool.vault actor (if o.slot.bid then c.pool.quote else c.pool.base)
        (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) left op right
  | .settle =>
    r = .settle ∧ t.args = [("order_id",c.name id)] ∧ Retired c finish id ∧
    c.pool.vault ≠ actor ∧ ∃ archives b o j, c.phase = .closed archives ∧ AuctionArchives.route id archives = some b ∧
      b ∈ archives ∧ AuctionArchives.Closed c.pool b ∧
      (∀ stored, AuctionArchives.Keys archives stored → stored id = some b.config.epoch) ∧
      b.book.lookup id = some (o,j) ∧ o.id = id ∧ j < 64 ∧ o.owner = actor ∧
      b.epoch.status = 2 ∧ o.slot.status = 1 ∧ id ∉ s.paid ∧ id ∈ finish.paid ∧
      (current v.paid o).status = 3 ∧ (AuctionPosted.payout b s.paid o j).status = 3 ∧
      AuctionSettlement.Effects s.ledger v.ledger c.pool.vault actor c.pool.base c.pool.quote
        b.epoch o.slot ((b.book.rows.take j).map (current s.paid)) (AuctionPosted.payout b s.paid o j) ∧
      Located c actor (lines c b.epoch o.slot (AuctionPosted.payout b s.paid o j)) left op right

theorem paid (app : Applied d c s x v a r actor id i) (initial : Ready c s) (later : Retained v finish)
    (ops : x.inv.ops = left ++ op :: right) :
    Paid c s v finish a.ticket actor left op right r id i := by
  have fields := app.fields
  have trace := initial.2
  cases i with
  | submit side q limit =>
    have method : r = .submit := by cases r <;> first | rfl | contradiction
    obtain ⟨cfg,paused,amount,phase,pos,aligned,fresh,kept,batch,ok⟩ := app.submitted
    rw [phase] at trace
    have placed := (AuctionBook.submitted (AuctionBook.safe trace) ok).2
    unfold AuctionBook.Projection.submit at ok
    split at ok <;> try contradiction
    rename_i guards
    obtain ⟨rfl,sideOK,_,lt,lo,hi,grid,free,_,_,startTime,endTime⟩ := guards
    obtain ⟨_,moved,_⟩ := Option.map_eq_some_iff.mp ok
    have diff := (AuctionBook.moved (a := ⟨side == 1,amount,limit,1⟩) pos rfl moved).1
    have positive : 0 < q := aligned.symm ▸ Nat.mul_pos pos (Nat.pow_pos (by decide))
    exact ⟨method,sideOK,single batch ops positive diff app.actual,cfg,amount,phase,startTime,endTime,
      free,fresh,kept,lt,lo,hi,grid,pos,aligned,placed⟩
  | cancel =>
    have method : r = .cancel := by cases r <;> first | rfl | contradiction
    obtain ⟨cfg,paused,o,j,phase,seen,own,live,pos,kept,batch,ok⟩ := app.cancelled
    rw [phase] at trace
    obtain ⟨bound,key,_⟩ := AuctionBook.locate trace seen live
    obtain ⟨_,_,_,found,_,_,stored⟩ := AuctionBook.refunded (AuctionBook.safe trace) ok
    rw [seen] at found
    cases found
    simp only [AuctionBook.Projection.cancel,seen,Option.bind_eq_bind,Option.bind_some] at ok
    split at ok <;> try contradiction
    rename_i guards
    obtain ⟨_,moved,_⟩ := Option.map_eq_some_iff.mp ok
    have diff := (AuctionBook.moved pos live moved).1
    have positive : 0 < o.slot.amount * AuctionPosted.scale cfg o.slot.bid :=
      Nat.mul_pos pos (Nat.pow_pos (by decide))
    exact ⟨method,orderOnly app (.inl rfl),retired app initial (.inl rfl) later,cfg,paused,o,j,phase,
      guards.2.2,seen,key,bound,own,live,kept,stored,later.dead id _ j stored rfl,
      single batch ops positive diff app.actual⟩
  | settle =>
    have method : r = .settle := by cases r <;> first | rfl | contradiction
    obtain ⟨archives,b,o,j,phase,mem,closed,index,seen,key,bound,own,status,live,fresh,
      done,terminal,effects,batch,_⟩ := app.settlement initial
    rw [phase] at trace
    change AuctionArchives.Safe c.pool c.origin archives s.ledger s.paid at trace
    have routed := (AuctionArchives.routed (id := id) trace.family).mpr
      ⟨mem,by rw [seen]; simp⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,list,_⟩ := app.settled
    exact ⟨method,orderOnly app (.inr rfl),retired app initial (.inr rfl) later,
      separate app,archives,b,o,j,
      phase,routed,mem,closed,index,seen,key,bound,own,status,live,fresh,
      later.paid id (by rw [list]; exact List.mem_cons_self),done,terminal,effects,
      settleAt (batch.symm.trans ops)⟩

variable {before after : List (Row n)} {row : Row n}

/-- Surrounding batches and the exact split of this batch use two
different levels of state. The intermediate ledger states belong only
to this particular transfer. -/
structure Position (d : Policy n) (c : Manager n) (start s v finish : State n)
    (l : List (Step p n)) (x : MultiSigner.Call n) (tail : List (Step p n))
    (left : List (Op n)) (op : Op n) (right : List (Op n)) (u w : Ledger.State n) : Prop where
  prior : PostedHistory.scan (AuctionPosted.step d c) start (PostedHistory.posted start.ledger l) = some s
  here : AuctionPosted.step d c s (PostedHistory.batch x) = some v
  later : PostedHistory.scan (AuctionPosted.step d c) v (PostedHistory.posted v.ledger tail) = some finish
  first : Ledger.run x.inv.auth s.ledger left = some u
  step : Ledger.step x.inv.auth u op = some w
  last : Ledger.run x.inv.auth w right = some v.ledger

theorem atRow
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail left right u w t a req s v r actor id i,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail left right u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,id,i)) ∧
      Applied d c s x v a r actor id i ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧ Retained v finish ∧
      Exact c a.ticket r id i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,id,i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r id i ∧
      AuctionPosted.read c a.ticket r = some (id,i) ∧
      restore d.users c d.resolve a.ticket.key req.val = some (c.now a.ticket,actor,r,id,i) ∧
      Paid c s v finish a.ticket actor left row.op right r id i ∧
      Position d c start s v finish l x tail left row.op right u w := by
  obtain ⟨l,call,tail,left,right,u,w,t,approval,req,receipt,secure,j,delivery,early,issued⟩ :=
    WriterKey.atRow directory accepted codec split
  obtain ⟨s,v,a,r,actor,id,i,first,one,last,prior,post,app,later⟩ :=
    (AuctionPosted.verified initial scanned).each l call tail t receipt.history receipt.completed
      (by simp [receipt.inside])
  have eq := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr receipt.approved)
  cases Option.some.inj eq
  have back := readback app one
  have parseOK := parsed app back
  have read : decode d.users c d.resolve approval.ticket.key req.val.body = some (actor,r,id,i) := by
    rw [decode,receipt.decoded,Option.bind_some]
    exact parseOK
  refine ⟨l,call,tail,left,right,u,w,t,approval,req,s,v,r,actor,id,i,receipt,secure,
    ⟨j,delivery,early,issued,(prepared issued.preparation).2.trans parseOK⟩,
    app,prior,post,later,payload app,read,account app,origins codec secure.clear read,back,?_,
    paid app prior.ready later receipt.inside,first,one,?_,?_,receipt.step,?_⟩
  · simp only [restore,WriterBody.restored app.approved receipt.tag,Option.bind_eq_bind,
      Option.bind_some,parseOK]
    rfl
  · rw [post.ledger]; exact last
  · rw [prior.ledger]; exact receipt.first
  · rw [post.ledger]; exact receipt.last

end SoraSwap.CodeEpochSigned
