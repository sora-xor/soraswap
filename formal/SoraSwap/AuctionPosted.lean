/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.AuctionArchives

/-!
A signed interval is either an active book or a family of closed epochs
sharing one vault. An epoch change or pause action ends the interval.
The host supplies fixed global names, roles, heights and opening state.
Submission quantities use ledger units and must convert to whole asset
ticks exactly. Settlement selects the archive and offset from the order ID.
-/
namespace SoraSwap.AuctionPosted
open AuctionBook.Projection (Config Book Row submit cancel insert cancelled release)
open AuctionClose (Pool)
open AuctionSettlement (Slot Receipt)
open AuctionSettlement.Projection (unit fill receipt transfers affordableCheck settle)
open AuctionArchives (Archive priced)
open AuctionEpoch (current target)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

inductive Phase (n : Nat) where
  | active (config : Config) (paused : Bool)
  | closed (archives : List (Archive n))

structure Manager (n : Nat) where
  address : String
  pool : Pool n
  origin : Ledger.State n
  phase : Phase n
  identify : String → Option Nat
  name : Nat → String
  inverse : ∀ raw id, identify raw = some id → name id = raw
  now : Ticket → Nat
  assetOps : Ticket → Bool

structure State (n : Nat) where
  ledger : Ledger.State n
  slot : Nat
  book : Book n
  paid : List Nat

inductive Route
  | cancel | settle | submit
  deriving DecidableEq

def Route.name : Route → String
  | .cancel => "batch_amm.epoch_auction.cancel_order"
  | .settle => "batch_amm.epoch_auction.settle_order"
  | .submit => "batch_amm.epoch_auction.submit_order"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .cancel | .settle => [⟨"order_id",.name⟩]
    | .submit => [⟨"order_id",.name⟩,⟨"side",.integer⟩,⟨"amount",.quantity⟩,⟨"limit_tick",.integer⟩]⟩

def routes : List Route := [.cancel,.settle,.submit]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

variable {n : Nat}

def allowed (c : Manager n) (name : String) : Bool :=
  (route name).any fun r => match c.phase with
    | .active .. => r != .settle
    | .closed .. => r == .settle

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "batch_amm.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

inductive Action where
  | submit (side amount limit : Nat)
  | cancel
  | settle

def identify (c : Manager n) (t : Ticket) := (t.args.lookup "order_id").bind c.identify
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def number (t : Ticket) (field : String) := (t.args.lookup field).bind CoverPosted.natural

def read (c : Manager n) (t : Ticket) : Route → Option (Nat × Action)
  | .cancel => do return (← identify c t,.cancel)
  | .settle => do return (← identify c t,.settle)
  | .submit => do
    let id ← identify c t
    let side ← number t "side"
    let q ← quantity t "amount"
    let limit ← number t "limit_tick"
    return (id,.submit side q limit)

def Local (c : Manager n) (t : Ticket) (id : Nat) : Prop :=
  t.args.lookup "order_id" = some (c.name id) ∧ c.identify (c.name id) = some id

variable {d : Policy n} {c : Manager n} {s v start z : State n}
  {x : MultiSigner.Call n} {a : Approval n} {actor : Fin n} {i : Action} {r : Route}
  {id q slot limit side : Nat} {t : Ticket} {out : Ledger.State n}

theorem local_id (ok : identify c t = some id) : Local c t id := by
  obtain ⟨raw,h,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨by rwa [c.inverse raw id seen],by rwa [c.inverse raw id seen]⟩

theorem unambiguous {j : Nat} {u : Ticket} (one : Local c t id) (two : Local c u j)
    (same : t.args.lookup "order_id" = u.args.lookup "order_id") : id = j := by
  have eq := Option.some.inj (one.1.symm.trans (same.trans two.1))
  exact Option.some.inj (one.2.symm.trans (eq.symm ▸ two.2))

def Fields (t : Ticket) : Route → Action → Prop
  | .submit,.submit side amount limit =>
    t.args.lookup "side" = some (side : Int).repr ∧
    t.args.lookup "amount" = some (AssetNumber.magnitude amount) ∧
    t.args.lookup "limit_tick" = some (limit : Int).repr
  | .cancel,.cancel | .settle,.settle => True
  | _,_ => False

private theorem num {field : String} (ok : number t field = some q) :
    t.args.lookup field = some (q : Int).repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp (CoverPosted.natural_exact.mp parse)).2]

theorem fields (ok : read c t r = some (id,i)) : Local c t id ∧ Fields t r i := by
  cases r with
  | cancel | settle =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨local_id h,trivial⟩
  | submit =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,which,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,amt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,price,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,found,parse⟩ := Option.bind_eq_some_iff.mp amt
    obtain ⟨_,_,_,_,_,_,raw⟩ := AssetNumber.quantity_exact parse
    exact ⟨local_id h,num which,by rwa [raw],num price⟩

def scale (cfg : Config) (bid : Bool) :=
  unit (if bid then cfg.grid.quoteScale else cfg.grid.baseScale)

def transfer (p : Pool n) (cfg : Config) (src dst : Fin n) (o : Slot) : Ledger.Op n :=
  ⟨if o.bid then p.quote else p.base,.transfer src dst (o.amount * scale cfg o.bid)⟩

structure Plan (n : Nat) where
  book : Book n
  paid : List Nat
  ops : List (Ledger.Op n)

def payout (b : Archive n) (paid : List Nat) (o : Row n) (j : Nat) : Receipt :=
  receipt o.slot (fill b.epoch o.slot ((b.book.rows.take j).map (current paid)))

def prepare (c : Manager n) (s : State n) (actor : Fin n) (slot id : Nat) : Action → Option (Plan n)
  | .submit side q limit => do
    let .active cfg paused := c.phase | none
    let amount := q / scale cfg (side == 1)
    if paused = false ∧ (side = 1 ∨ side = 2) ∧ 0 < amount ∧ 0 < limit ∧
        cfg.grid.lower ≤ limit ∧ limit ≤ cfg.grid.upper ∧
        (limit - cfg.grid.lower) % cfg.grid.spacing = 0 ∧
        cfg.reserved id = false ∧ (s.book.lookup id).isNone ∧ s.book.active < cfg.cap ∧
        cfg.start ≤ slot ∧ slot < cfg.deadline then
      if q = amount * scale cfg (side == 1) ∧ actor ≠ c.pool.vault then
        let o : Row n := ⟨id,actor,⟨side == 1,amount,limit,1⟩⟩
        return ⟨insert s.book o,s.paid,[transfer c.pool cfg actor c.pool.vault o.slot]⟩
      else none
    else none
  | .cancel => do
    let .active cfg _ := c.phase | none
    let (o,j) ← s.book.lookup id
    if o.owner = actor ∧ o.slot.status = 1 ∧ slot < cfg.deadline then
      if 0 < o.slot.amount ∧ c.pool.vault ≠ actor then
        return ⟨release s.book j o,s.paid,[transfer c.pool cfg c.pool.vault actor o.slot]⟩
      else none
    else none
  | .settle => do
    let .closed xs := c.phase | none
    let b ← AuctionArchives.route id xs
    let (o,j) ← target b.book s.paid id
    let pre := (b.book.rows.take j).map (current s.paid)
    if b.epoch.status = 2 ∧ o.owner = actor ∧ o.slot.status = 1 ∧
        affordableCheck b.epoch o.slot pre = true then
      if c.pool.vault ≠ actor then
        let y := payout b s.paid o j
        return ⟨s.book,id :: s.paid,transfers b.epoch o.slot y c.pool.vault actor c.pool.base c.pool.quote⟩
      else none
    else none

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let (id,i) ← read c a.ticket r
  let slot := c.now a.ticket
  let plan ← prepare c s actor slot id i
  if a.ticket.address = c.address ∧ c.assetOps a.ticket = true ∧ s.slot ≤ slot ∧ b.ops = plan.ops then
    return ⟨← Ledger.run (fun _ _ => true) s.ledger plan.ops,slot,plan.book,plan.paid⟩
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

structure Applied (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n)
    (v : State n) (a : Approval n) (r : Route) (actor : Fin n) (id : Nat) (i : Action) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : c.assetOps a.ticket = true
  key : Local c a.ticket id
  fields : Fields a.ticket r i
  time : v.slot = c.now a.ticket
  monotone : s.slot ≤ v.slot
  prepared : ∃ y, prepare c s actor v.slot id i = some y ∧ x.inv.ops = y.ops ∧
    v.book = y.book ∧ v.paid = y.paid
  actual : Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor id i, Applied d c s x v a r actor id i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨id,i⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨plan,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,now,ops⟩ := guards
    obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    change x.inv.ops = plan.ops at ops
    rw [← ops] at paid
    have same := SwapPosted.same_run paid ran
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨same,a,r,actor,id,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      (fields input).1,(fields input).2,rfl,now,⟨plan,prep,ops,rfl,rfl⟩,same.symm ▸ ran⟩
  · contradiction

private theorem move {cfg : Config} {src dst : Fin n} {o : Slot}
    (positive : 0 < o.amount) (diff : src ≠ dst)
    (ops : x.inv.ops = [transfer c.pool cfg src dst o])
    (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger) :
    AuctionBook.Projection.move c.pool cfg.grid x.inv.auth s.ledger src dst o = some v.ledger := by
  rw [ops] at ran
  obtain ⟨_,paid,done⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj done
  simp only [AuctionBook.Projection.move,ite_eq_left positive,ite_eq_left diff]
  exact paid

theorem Applied.submitted (app : Applied d c s x v a r actor id (.submit side q limit)) :
    ∃ cfg paused amount, c.phase = .active cfg paused ∧
      0 < amount ∧ q = amount * scale cfg (side == 1) ∧
      s.book.lookup id = none ∧ v.paid = s.paid ∧
      x.inv.ops = [⟨if side == 1 then c.pool.quote else c.pool.base,.transfer actor c.pool.vault q⟩] ∧
      submit c.pool cfg x.inv.auth s.ledger s.book actor paused v.slot id side amount limit =
        some (v.book,v.ledger) := by
  obtain ⟨_,prep,ops,book,paid⟩ := app.prepared
  cases mode : c.phase with
  | closed => simp [prepare,mode] at prep
  | active cfg paused =>
    simp only [prepare,mode] at prep
    split at prep
    · rename_i guard
      split at prep
      · rename_i exactAmount
        cases prep
        let amount := q / scale cfg (side == 1)
        let o : Slot := ⟨side == 1,amount,limit,1⟩
        have positive : 0 < o.amount := guard.2.2.1
        have payment := move (c := c) (cfg := cfg) (s := s) (v := v) positive exactAmount.2 ops app.actual
        refine ⟨cfg,paused,amount,rfl,positive,exactAmount.1,?_,paid,?_,?_⟩
        · exact Option.isNone_iff_eq_none.mp guard.2.2.2.2.2.2.2.2.1
        · rw [ops]
          exact congrArg (fun value => [Ledger.Op.mk (if side == 1 then c.pool.quote else c.pool.base)
            (.transfer actor c.pool.vault value)]) exactAmount.1.symm
        · dsimp only [o] at payment
          rw [submit,ite_eq_left guard]
          simp only [payment,book]
          rfl
      · contradiction
    · contradiction

theorem Applied.cancelled (app : Applied d c s x v a r actor id .cancel) :
    ∃ cfg paused o j, c.phase = .active cfg paused ∧
      s.book.lookup id = some (o,j) ∧ o.owner = actor ∧ o.slot.status = 1 ∧ 0 < o.slot.amount ∧
      v.paid = s.paid ∧ x.inv.ops = [transfer c.pool cfg c.pool.vault actor o.slot] ∧
      cancel c.pool cfg x.inv.auth s.ledger s.book actor v.slot id = some (v.book,v.ledger) := by
  obtain ⟨_,prep,ops,book,paid⟩ := app.prepared
  cases mode : c.phase with
  | closed => simp [prepare,mode] at prep
  | active cfg paused =>
    simp only [prepare,mode] at prep
    obtain ⟨⟨o,j⟩,lookup,rest⟩ := Option.bind_eq_some_iff.mp prep
    split at rest
    · rename_i guard
      split at rest
      · rename_i diff
        cases rest
        have payment := move (c := c) (cfg := cfg) (s := s) (v := v) (o := o.slot)
          diff.1 diff.2 ops app.actual
        refine ⟨cfg,paused,o,j,rfl,lookup,guard.1,guard.2.1,diff.1,paid,ops,?_⟩
        simp only [cancel,lookup,Option.bind_eq_bind,Option.bind_some,ite_eq_left guard,payment,book]
        rfl
      · contradiction
    · contradiction

theorem Applied.settled (app : Applied d c s x v a r actor id .settle) :
    ∃ xs b o j, c.phase = .closed xs ∧ AuctionArchives.route id xs = some b ∧
      target b.book s.paid id = some (o,j) ∧ o.owner = actor ∧
      v.book = s.book ∧ v.paid = id :: s.paid ∧
      x.inv.ops = transfers b.epoch o.slot (payout b s.paid o j) c.pool.vault actor c.pool.base c.pool.quote ∧
      settle x.inv.auth s.ledger b.epoch o.slot ((b.book.rows.take j).map (current s.paid))
        actor o.owner c.pool.vault c.pool.base c.pool.quote = some (payout b s.paid o j,v.ledger) := by
  obtain ⟨_,prep,ops,book,paid⟩ := app.prepared
  cases mode : c.phase with
  | active => simp [prepare,mode] at prep
  | closed xs =>
    simp only [prepare,mode] at prep
    obtain ⟨b,selected,rest⟩ := Option.bind_eq_some_iff.mp prep
    obtain ⟨⟨o,j⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i guard
      split at rest
      · rename_i diff
        cases rest
        refine ⟨xs,b,o,j,rfl,selected,hit,guard.2.1,book,paid,ops,?_⟩
        have ran := app.actual
        rw [ops] at ran
        dsimp only [payout] at ran
        simp only [settle,ite_eq_left guard,ran]
        split
        · rfl
        · rename_i no
          exact False.elim (no (.inl diff))
      · contradiction
    · contradiction

def Ready (c : Manager n) (s : State n) : Prop :=
  Ledger.Backed s.ledger ∧
  match c.phase with
  | .active cfg _ => AuctionBook.Reachable c.pool cfg c.origin s.book s.ledger
  | .closed xs => AuctionArchives.Safe c.pool c.origin xs s.ledger s.paid

/-- Cancellation frees an offset but preserves the old order's name.
    Settling an archived order retires its ID across the whole family. -/
structure Retained (s z : State n) : Prop where
  paid : ∀ id ∈ s.paid, id ∈ z.paid
  dead : ∀ id o j, s.book.lookup id = some (o,j) → o.slot.status = 2 →
    z.book.lookup id = some (o,j)

theorem Retained.refl (s : State n) : Retained s s :=
  ⟨fun _ h => h,fun _ _ _ h _ => h⟩

theorem Retained.trans (first : Retained start s) (last : Retained s z) : Retained start z :=
  ⟨fun k h => last.paid k (first.paid k h),
   fun k o j h dead => last.dead k o j (first.dead k o j h dead) dead⟩

private theorem supply {coin amount : Nat} {src dst : Fin n}
    (ops : x.inv.ops = [⟨coin,.transfer src dst amount⟩])
    (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger) :
    v.ledger.supply = s.ledger.supply := by
  rw [ops] at ran
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj done
  funext a
  by_cases eq : a = coin
  · simpa [eq,Ledger.issued,Ledger.destroyed] using (Ledger.exact_step ok).2.2
  · exact (Ledger.frame ok a eq).2.1

theorem Applied.preserved (app : Applied d c s x v a r actor id i) (initial : Ready c s) :
    Ready c v ∧ Retained s v ∧ v.ledger.supply = s.ledger.supply := by
  obtain ⟨backed,safe⟩ := initial
  have after := Ledger.batch_preserves x.inv.auth x.inv.ops backed
  simp only [Ledger.commit,app.actual,Option.getD_some] at after
  refine ⟨⟨after,?_⟩,?_⟩
  · cases i with
    | submit side q limit =>
      obtain ⟨cfg,paused,amount,mode,_,_,_,_,_,ok⟩ := app.submitted
      rw [mode] at safe ⊢
      exact AuctionBook.Reachable.place safe ok
    | cancel =>
      obtain ⟨cfg,paused,o,j,mode,_,_,_,_,_,_,ok⟩ := app.cancelled
      rw [mode] at safe ⊢
      exact AuctionBook.Reachable.revoke safe ok
    | settle =>
      obtain ⟨xs,b,o,j,mode,whereIs,hit,_,_,paid,_,ok⟩ := app.settled
      rw [mode] at safe ⊢
      change AuctionArchives.Safe c.pool c.origin xs s.ledger s.paid at safe
      have mem := ((AuctionArchives.routed safe.family).mp whereIs).1
      let request : AuctionEpoch.Request n := ⟨id,actor,x.inv.auth,none⟩
      have indexed := AuctionArchives.indexed safe.family
      have result := AuctionArchives.selected (entry := x.inv.entry) (q := request) (s := s.ledger)
        safe.family indexed mem hit
      have recorded : AuctionJournal.settleAt (priced c.pool b s.paid o j)
          s.ledger o.slot request.attempt = some (payout b s.paid o j,v.ledger) := ok
      dsimp only at result
      rw [recorded] at result
      rw [paid]
      exact (AuctionArchives.advance safe indexed result).1
  · cases i with
    | submit side q limit =>
      obtain ⟨cfg,paused,amount,_,_,_,fresh,paid,ops,ok⟩ := app.submitted
      refine ⟨⟨by rw [paid]; exact fun _ h => h,?_⟩,supply (s := s) (v := v) ops app.actual⟩
      intro k o j found _
      have diff : k ≠ id := by rintro rfl; rw [fresh] at found; contradiction
      unfold submit at ok
      split at ok
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
        rw [← (Prod.mk.inj eq).1]
        unfold AuctionBook.Projection.insert
        split <;> simp [AuctionBook.Projection.write,diff,found]
      · contradiction
    | cancel =>
      obtain ⟨cfg,paused,o,j,mode,seen,_,live,_,paid,ops,ok⟩ := app.cancelled
      rw [mode] at safe
      have key := ((AuctionBook.safe safe).layout.reverse _ _ _ seen).1
      unfold transfer at ops
      refine ⟨⟨by rw [paid]; exact fun _ h => h,?_⟩,supply (s := s) (v := v) ops app.actual⟩
      intro k y h found dead
      have diff : k ≠ o.id := by
        intro eq
        rw [eq,key,seen] at found
        cases found
        omega
      simp only [cancel,seen,Option.bind_eq_bind,Option.bind_some] at ok
      split at ok
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
        rw [← (Prod.mk.inj eq).1]
        simp [release,AuctionBook.Projection.cancelled,AuctionBook.Projection.write,diff,found]
      · contradiction
    | settle =>
      obtain ⟨xs,b,o,j,mode,whereIs,hit,_,book,paid,_,ok⟩ := app.settled
      rw [mode] at safe
      change AuctionArchives.Safe c.pool c.origin xs s.ledger s.paid at safe
      have mem := ((AuctionArchives.routed safe.family).mp whereIs).1
      obtain ⟨_,_,_,_,_,_,trace,_⟩ := safe.family.closed mem
      have pos := (AuctionEpoch.position trace hit).2.2.1
      obtain ⟨_,_,_,_,_,effects,_⟩ := AuctionSettlement.settlement pos c.pool.distinct ok
      refine ⟨⟨?_,?_⟩,funext effects.1.1⟩
      · rw [paid]; exact fun _ h => List.mem_cons_of_mem _ h
      · rw [book]; exact fun _ _ _ h _ => h

theorem Applied.order (app : Applied d c s x v a r actor id (.submit side q limit))
    (initial : Ready c s) :
    ∃ cfg paused amount, c.phase = .active cfg paused ∧
      cfg.start ≤ v.slot ∧ v.slot < cfg.deadline ∧ cfg.reserved id = false ∧
      q = amount * scale cfg (side == 1) ∧
      v.book.lookup id = some (⟨id,actor,⟨side == 1,amount,limit,1⟩⟩,s.book.free.headD s.book.rows.length) := by
  obtain ⟨cfg,paused,amount,mode,_,aligned,_,_,_,ok⟩ := app.submitted
  have trace := initial.2
  rw [mode] at trace
  have placed := (AuctionBook.submitted (AuctionBook.safe trace) ok).2
  unfold submit at ok
  split at ok
  · rename_i guards
    obtain ⟨_,_,_,_,_,_,_,free,_,_,time⟩ := guards
    exact ⟨cfg,paused,amount,mode,time.1,time.2,free,aligned,placed⟩
  · contradiction

/-- The request has no epoch parameter. Any faithful global order index
    must select the same closed epoch and the same physical row. -/
theorem Applied.settlement (app : Applied d c s x v a r actor id .settle)
    (initial : Ready c s) :
    ∃ xs b o j, c.phase = .closed xs ∧ b ∈ xs ∧ AuctionArchives.Closed c.pool b ∧
      (∀ stored, AuctionArchives.Keys xs stored → stored id = some b.config.epoch) ∧
      b.book.lookup id = some (o,j) ∧ o.id = id ∧ j < 64 ∧ o.owner = actor ∧
      b.epoch.status = 2 ∧ o.slot.status = 1 ∧ id ∉ s.paid ∧
      (current v.paid o).status = 3 ∧ (payout b s.paid o j).status = 3 ∧
      AuctionSettlement.Effects s.ledger v.ledger c.pool.vault actor c.pool.base c.pool.quote
        b.epoch o.slot ((b.book.rows.take j).map (current s.paid)) (payout b s.paid o j) ∧
      x.inv.ops = transfers b.epoch o.slot (payout b s.paid o j) c.pool.vault actor c.pool.base c.pool.quote ∧
      x.inv.ops.length ∈ [1,2] := by
  obtain ⟨xs,b,o,j,mode,whereIs,hit,owner,_,paid,ops,ok⟩ := app.settled
  have safe := initial.2
  rw [mode] at safe
  change AuctionArchives.Safe c.pool c.origin xs s.ledger s.paid at safe
  obtain ⟨mem,used⟩ := (AuctionArchives.routed safe.family).mp whereIs
  have closed := safe.family.closed mem
  obtain ⟨_,_,_,_,_,_,trace,_⟩ := closed
  obtain ⟨key,bound,pos,_⟩ := AuctionEpoch.position trace hit
  obtain ⟨found,live,fresh⟩ := AuctionEpoch.selected hit
  obtain ⟨status,_,_,_,terminal,effects,_⟩ := AuctionSettlement.settlement pos c.pool.distinct ok
  rw [owner] at effects
  refine ⟨xs,b,o,j,mode,mem,safe.family.closed mem,fun _ keys => keys.1 b mem id used,
    found,key,bound,owner,status,live,fresh,?_,terminal,effects,ops,?_⟩
  · simp [current,key,paid]
  · rw [ops]
    have size := AuctionJournal.count x.inv.entry (priced c.pool b s.paid o j)
      ⟨actor,x.inv.auth,none⟩ pos
    rw [AuctionJournal.rows,List.length_map] at size
    exact size

theorem Applied.no_repeat {w : State n} {y : MultiSigner.Call n} {other : Policy n}
    {b : Approval n} {path : Route} {who : Fin n} {next : Action}
    (app : Applied d c s x v a r actor id i) (initial : Ready c s)
    (exit : i = .cancel ∨ i = .settle) (later : Retained v z) :
    ¬ Applied other c z y w b path who id next := by
  intro attempt
  rcases exit with rfl | rfl
  · obtain ⟨cfg,paused,_,_,mode,_,_,_,_,_,_,ok⟩ := app.cancelled
    have trace := initial.2
    rw [mode] at trace
    obtain ⟨_,o,j,_,_,_,stored⟩ := AuctionBook.refunded (AuctionBook.safe trace) ok
    have dead := later.dead id _ j stored rfl
    cases next with
    | submit =>
      obtain ⟨_,_,_,_,_,_,absent,_⟩ := attempt.submitted
      rw [absent] at dead
      contradiction
    | cancel =>
      obtain ⟨_,_,_,_,_,found,_,live,_⟩ := attempt.cancelled
      rw [dead] at found
      cases found
      simp [AuctionBook.Projection.cancelled] at live
    | settle =>
      obtain ⟨_,_,_,_,eq,_⟩ := attempt.settled
      rw [mode] at eq
      contradiction
  · obtain ⟨_,_,_,_,mode,_,_,_,_,paid,_⟩ := app.settled
    cases next with
    | submit =>
      obtain ⟨_,_,_,eq,_⟩ := attempt.submitted
      rw [mode] at eq
      contradiction
    | cancel =>
      obtain ⟨_,_,_,_,eq,_⟩ := attempt.cancelled
      rw [mode] at eq
      contradiction
    | settle =>
      obtain ⟨_,_,_,_,_,_,hit,_⟩ := attempt.settled
      exact (AuctionEpoch.selected hit).2.2 (later.paid id (by rw [paid]; exact List.mem_cons_self))

structure At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop where
  ready : Ready c s
  retained : Retained start s
  height : start.slot ≤ s.slot
  supply : s.ledger.supply = start.ledger.supply
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start : State n)
    (s v : State n) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨same,_,_,_,_,_,app⟩ := applied ran ok
  obtain ⟨ready,kept,supply⟩ := app.preserved prior.ready
  exact ⟨ready,prior.retained.trans kept,Nat.le_trans prior.height app.monotone,supply.trans prior.supply,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n) (start : State n)
    (xs : List (Step pop n)) (z : State n) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor id i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor id i ∧ Retained v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨initial,.refl _,Nat.le_refl _,rfl,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨after.ready,.refl _,Nat.le_refl _,rfl,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,id,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,id,i,first,one,last,before,after,app,later.retained⟩

end SoraSwap.AuctionPosted
