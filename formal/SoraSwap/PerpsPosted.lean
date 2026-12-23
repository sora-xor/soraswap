/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PerpsBook

/-!
Sequence the checked market transitions under signed, individually
approved batches. Only the successful nonempty invocations are passed
to this scan. Close, modification, manual scanning and native ticks
can change the book without a transfer, so require an explicit boundary
whenever one of their notices is empty. An untagged trigger payment
cannot be used as an authenticated input.
-/
namespace SoraSwap.PerpsPosted
open AssetIntent (Ticket)
open AssetPermit (Approval)
open AssetInstruction (Resolution)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)
open PerpsFunding (send)
open PerpsFunding.Projection (pending pnl)
open PositionMargin.Projection (payments)
open LiquidationPass.Projection (journal selected action)

variable {n : Nat}

inductive Route
  | add | claim | close | fund | modify | tick | enter | remove | liquidate | surplus
  deriving DecidableEq

def Route.name : Route → String
  | .add => "perps.perps_engine.add_margin"
  | .claim => "perps.perps_engine.claim_funding_owed"
  | .close => "perps.perps_engine.close_position"
  | .fund => "perps.perps_engine.fund_collateral_pool"
  | .modify => "perps.perps_engine.modify_position"
  | .tick => "perps.perps_engine.native_lifecycle_tick"
  | .enter => "perps.perps_engine.open_position"
  | .remove => "perps.perps_engine.remove_margin"
  | .liquidate => "perps.perps_engine.run_liquidation_pass"
  | .surplus => "perps.perps_engine.withdraw_collateral_surplus"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name,match r with
    | .add | .remove => [⟨"position_id",.integer⟩,⟨"amount",.integer⟩]
    | .claim | .close => [⟨"position_id",.integer⟩]
    | .fund => [⟨"amount",.integer⟩]
    | .modify => [⟨"position_id",.integer⟩,⟨"size_delta",.integer⟩,
        ⟨"margin_delta",.integer⟩,⟨"requested_leverage_bps",.integer⟩]
    | .tick => []
    | .enter => [⟨"market_id",.integer⟩,⟨"size",.integer⟩,⟨"margin",.integer⟩,
        ⟨"requested_leverage_bps",.integer⟩]
    | .liquidate => [⟨"market_id",.integer⟩,⟨"max_positions",.integer⟩]
    | .surplus => [⟨"recipient",.account⟩,⟨"amount",.integer⟩]⟩

def routes : List Route := [.add,.claim,.close,.fund,.modify,.tick,.enter,.remove,.liquidate,.surplus]

def route (name : String) := routes.find? fun r => decide (r.name = name)

def boundary (name : String) : Bool :=
  [Route.close,.modify,.tick,.liquidate].any fun r => r.name == name

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage : (AssetSignatures.all.filter fun s => s.root.startsWith "perps.") =
    routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

def number (t : Ticket) (field : String) := (t.args.lookup field).bind CoverPosted.natural
def integer (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.integer
def account (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.account

def read (ρ : Resolution n) (t : Ticket) : Route → Option (Action n)
  | .add => do return .add (← number t "position_id") (← number t "amount")
  | .claim => do return .claim (← number t "position_id")
  | .close => do return .close (← number t "position_id")
  | .fund => do return .fund (← number t "amount")
  | .modify => do
    return .modify (← number t "position_id") (← integer t "size_delta") (← integer t "margin_delta")
      (← number t "requested_leverage_bps")
  | .tick => some .tick
  | .enter => do
    return .enter (← number t "market_id") (← integer t "size") (← number t "margin")
      (← number t "requested_leverage_bps")
  | .remove => do return .remove (← number t "position_id") (← number t "amount")
  | .liquidate => do return .liquidate (← number t "market_id") (← number t "max_positions")
  | .surplus => do return .surplus (← account ρ t "recipient") (← number t "amount")

def Fields (ρ : Resolution n) (t : Ticket) : Route → Action n → Prop
  | .add,.add id q | .remove,.remove id q => t.args.lookup "position_id" = some (id : Int).repr ∧
      t.args.lookup "amount" = some (q : Int).repr
  | .claim,.claim id | .close,.close id => t.args.lookup "position_id" = some (id : Int).repr
  | .fund,.fund q => t.args.lookup "amount" = some (q : Int).repr
  | .modify,.modify id ds dm lev => t.args.lookup "position_id" = some (id : Int).repr ∧
      t.args.lookup "size_delta" = some ds.repr ∧ t.args.lookup "margin_delta" = some dm.repr ∧
      t.args.lookup "requested_leverage_bps" = some (lev : Int).repr
  | .tick,.tick => True
  | .enter,.enter market size margin lev => t.args.lookup "market_id" = some (market : Int).repr ∧
      t.args.lookup "size" = some size.repr ∧ t.args.lookup "margin" = some (margin : Int).repr ∧
      t.args.lookup "requested_leverage_bps" = some (lev : Int).repr
  | .liquidate,.liquidate market limit => t.args.lookup "market_id" = some (market : Int).repr ∧
      t.args.lookup "max_positions" = some (limit : Int).repr
  | .surplus,.surplus dst q => (t.args.lookup "recipient").bind ρ.account = some dst ∧
      t.args.lookup "amount" = some (q : Int).repr
  | _,_ => False

variable {d : Policy n} {c : Manager n} {s v start z : State n} {x : MultiSigner.Call n}
  {t : Ticket} {r : Route} {i : Action n} {ρ : Resolution n} {field : String}
  {actor dst : Fin n} {a : Approval n} {id q market limit requested : Nat} {size delta : Int}

private theorem nat (ok : number t field = some q) : t.args.lookup field = some (q : Int).repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp (CoverPosted.natural_exact.mp parse)).2]

private theorem signed (ok : integer t field = some size) : t.args.lookup field = some size.repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp parse).2]

theorem fields (ok : read ρ t r = some i) : Fields ρ t r i := by
  cases r
  case tick => cases ok; trivial
  all_goals obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
  case claim => cases rest; exact nat one
  case close => cases rest; exact nat one
  case fund => cases rest; exact nat one
  all_goals obtain ⟨_,two,rest⟩ := Option.bind_eq_some_iff.mp rest
  case surplus => cases rest; exact ⟨one,nat two⟩
  case add => cases rest; exact ⟨nat one,nat two⟩
  case remove => cases rest; exact ⟨nat one,nat two⟩
  case liquidate => cases rest; exact ⟨nat one,nat two⟩
  all_goals
    obtain ⟨_,three,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,four,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
  · exact ⟨nat one,signed two,signed three,nat four⟩
  · exact ⟨nat one,signed two,nat three,nat four⟩

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read d.resolve a.ticket r
  let choice ← plan c s.book actor (c.now a.ticket) i
  if a.ticket.address = c.address ∧ c.assetOps a.ticket = true ∧ s.slot ≤ c.now a.ticket ∧
      b.ops = choice.val.2 ∧ b.ops ≠ [] ∧ Exact c choice.val.1 then
    return ⟨← Ledger.run (fun _ _ => true) s.ledger b.ops,c.now a.ticket,choice.val.1⟩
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
    (v : State n) (a : Approval n) (r : Route) (actor : Fin n) (i : Action n) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : c.assetOps a.ticket = true
  fields : Fields d.resolve a.ticket r i
  clock : s.slot ≤ v.slot ∧ v.slot = c.now a.ticket
  transition : Transition c s.book actor v.slot i (v.book,x.inv.ops)
  exact : Exact c v.book
  nonempty : x.inv.ops ≠ []
  actual : Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger

theorem applied {out : Ledger.State n} (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨choice,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guard
    obtain ⟨addr,role,clock,ops,active,exact⟩ := guard
    obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have same : l = out := SwapPosted.same_run paid ran
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    refine ⟨same,a,r,actor,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      fields input,⟨clock,rfl⟩,?_,exact,active,by rw [← same] at ran; exact ran⟩
    change (batch x).ops = _ at ops
    change Transition c s.book actor (c.now a.ticket) i (choice.val.1,(batch x).ops)
    rw [ops]
    exact choice.property
  · contradiction

theorem Applied.preserved (app : Applied d c s x v a r actor i) (initial : Ready c s) :
    Ready c v ∧ v.ledger.supply = s.ledger.supply ∧ Retained c s.book v.book := by
  obtain ⟨backed,dense,valid,cash⟩ := initial
  obtain ⟨_,balance,supply⟩ := app.transition.reconcile valid cash app.actual
  have after := Ledger.batch_preserves x.inv.auth x.inv.ops backed
  rw [Ledger.commit,app.actual,Option.getD_some] at after
  exact ⟨⟨after,app.transition.dense valid dense,app.exact,balance⟩,
    supply,app.transition.retained valid dense⟩

structure History (c : Manager n) (start z : State n) : Prop where
  supply : z.ledger.supply = start.ledger.supply
  clock : start.slot ≤ z.slot
  retained : Retained c start.book z.book

theorem History.refl (c : Manager n) (s : State n) : History c s s :=
  ⟨rfl,Nat.le_refl _,.refl _ _⟩

theorem History.extend (old : History c start s) (app : Applied d c s x v a r actor i)
    (initial : Ready c s) : History c start v := by
  obtain ⟨_,supply,kept⟩ := app.preserved initial
  exact ⟨supply.trans old.supply,Nat.le_trans old.clock app.clock.1,old.retained.trans kept⟩

structure At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop where
  ready : Ready c s
  history : History c start s
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start : State n)
    (s v : State n) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨same,_,_,_,_,app⟩ := applied ran ok
  exact ⟨(app.preserved prior.ready).1,prior.history.extend app prior.ready,same⟩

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
    ∃ u v a route actor i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor i ∧ History c v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start) ⟨initial,.refl _ _,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨after.ready,.refl _ _,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.history⟩
theorem Applied.claimed (app : Applied d c s x v a r actor (.claim id)) (safe : Ready c s) :
    let row := s.book.rows id
    let pool := s.book.funds.pool
    id ∈ c.keys ∧ row.terminal ∧
    ∃ exit, PerpsFunding.Projection.claim pool row.position.owed = some exit ∧
      0 < exit.paid ∧ exit.paid = min row.position.owed (pool.selected + Reserves.surplus pool) ∧
      exit.paid + (v.book.rows id).position.owed = row.position.owed ∧
      x.inv.ops = send c.asset c.vault row.owner exit.paid ∧
      v.ledger.balance c.asset row.owner = s.ledger.balance c.asset row.owner + exit.paid * 10^28 := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.claim (n := n) id = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case claim key terminal apart ok =>
    obtain ⟨next,ops⟩ := Prod.mk.inj h
    obtain ⟨positive,amount,total,_⟩ := PerpsFunding.claim_exact safe.2.2.1.2.2.2.2.2.1 ok
    have ran := app.actual
    rw [ops] at ran
    exact ⟨key,terminal,_,ok,positive,amount,by simpa [next,received,Book.put] using total,
      ops,(PerpsFunding.payment apart ran).2.1⟩

theorem Applied.exhausted {other : Policy n} {y : MultiSigner.Call n} {after : State n}
    {approval : Approval n} {route : Route} {who : Fin n}
    (app : Applied d c s x v a r actor (.claim id)) (safe : Ready c s)
    (consumed : (v.book.rows id).position.owed = 0)
    (later : History c v z) (ready : Ready c z) :
    ¬ Applied other c z y after approval route who (.claim id) := by
  intro again
  obtain ⟨key,terminal,_⟩ := app.claimed safe
  have status := (app.preserved safe).2.2 id key terminal
  have done : (v.book.rows id).terminal := by unfold Row.terminal; rw [status.1]; exact terminal
  have bound := (later.retained id key done).2.2
  obtain ⟨_,_,_,_,positive,_,paid,_⟩ := again.claimed ready
  omega

theorem Applied.closed (app : Applied d c s x v a r actor (.close id)) (safe : Ready c s) :
    let p := (s.book.rows id).position
    let target := ((p.margin : Int) + pnl p c.mark + pending p s.book.index).toNat
    let exit := closeQuote s.book p c.mark
    id ∈ c.keys ∧ (s.book.rows id).owner = actor ∧ eligible c s.book v.slot id ∧
      (v.book.rows id).status = 2 ∧ (v.book.rows id).owner = actor ∧
      (v.book.rows id).position.owed = exit.owed ∧
      exit.paid + exit.owed ≤ target ∧ 0 < exit.paid ∧
      x.inv.ops = send c.asset c.vault actor exit.paid ∧
      v.ledger.balance c.asset actor = s.ledger.balance c.asset actor + exit.paid * 10^28 := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.close (n := n) id = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case close allowed active live =>
    obtain ⟨next,ops⟩ := Prod.mk.inj h
    obtain ⟨key,owner,apart,_,locked⟩ := allowed
    have ran := app.actual
    rw [ops] at ran
    have bound := (PerpsFunding.owner_close safe.2.2.1.2.2.2.2.2.1 locked c.mark s.book.index).2.2.1
    refine ⟨key,owner,active,?_,?_,?_,bound,?_,ops,(PerpsFunding.payment (Ne.symm apart) ran).2.1⟩
    · simp [next,finished,retirement,Book.put]
    · simpa [next,finished,retirement,Book.put] using owner
    · simp [next,finished,retirement,Book.put]
    · apply Decidable.byContradiction
      intro no
      exact app.nonempty (ops.trans (by simp [send,no]))

theorem Applied.no_close {other : Policy n} {y : MultiSigner.Call n} {after : State n}
    {approval : Approval n} {route : Route} {who : Fin n}
    (app : Applied d c s x v a r actor (.close id)) (safe : Ready c s)
    (later : History c v z) (ready : Ready c z) :
    ¬ Applied other c z y after approval route who (.close id) := by
  intro again
  obtain ⟨key,_,_,closed,_⟩ := app.closed safe
  have status := (later.retained id key (.inl closed)).1
  obtain ⟨_,_,allowed,_⟩ := again.closed ready
  unfold eligible at allowed
  simp [status,closed] at allowed

theorem Applied.opened (app : Applied d c s x v a r actor (.enter market size q requested))
    (safe : Ready c s) :
    let row := v.book.rows s.book.next
    market = c.market ∧ risk c ∧ fresh c v.slot ∧
      accepts c s.book (s.book.funds.interest + size.natAbs) ∧
      requested ≤ (rates c v.slot).leverage ∧ (s.book.rows s.book.next).status = 0 ∧
      v.book.next = s.book.next + 1 ∧ row.owner = actor ∧ row.status = 1 ∧
      row.position.margin = q ∧
      PositionMargin.Projection.initial size c.mark (leverage c v.slot requested) ≤ q ∧
      pending row.position s.book.index = 0 ∧ pnl row.position c.mark = 0 ∧
      v.book.funds.pool.reserved = s.book.funds.pool.reserved + q ∧
      x.inv.ops = send c.asset actor c.vault q := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.enter (n := n) market size q requested = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case enter _ admit oracle _ unused _ _ projected cap opened =>
    obtain ⟨next,ops⟩ := Prod.mk.inj h
    obtain ⟨_,_,reserve,_,margin,required,zero,gain⟩ := PositionMargin.opening safe.2.2.1.2.2.2.2.2.1 opened
    rw [margin] at required
    simp only [next,introduced,Book.put,ite_true]
    exact ⟨trivial,admit,oracle,projected,cap,unused,trivial,trivial,trivial,margin,required,zero,gain,reserve,ops⟩

theorem Applied.modified (app : Applied d c s x v a r actor (.modify id size delta requested))
    (safe : Ready c s) :
    let p := (s.book.rows id).position
    let change := PositionMargin.Projection.realized p (p.size + size) c.mark
    let accrual := PerpsFunding.Projection.settle s.book.funds.pool p.margin (pending p s.book.index)
    ∃ adjustment, trading c s.book actor v.slot id ∧ (s.book.rows id).status = 1 ∧
      requested ≤ (rates c v.slot).leverage ∧ extension c s.book p size delta ∧
      PositionMargin.Projection.modify s.book.funds.pool p s.book.index c.mark
        (leverage c v.slot requested) (rates c v.slot).maintenance size delta = some adjustment ∧
      PositionMargin.Effects accrual change delta adjustment ∧
      p.size * (p.size + size) > 0 ∧
      (v.book.rows id).position.margin = adjustment.margin ∧
      x.inv.ops = payments c.asset c.vault actor adjustment ∧
      v.ledger.balance c.asset actor + adjustment.deposit * 10^28 =
        s.ledger.balance c.asset actor + (adjustment.profit + adjustment.withdrawal) * 10^28 := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.modify (n := n) id size delta requested = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case modify allowed status extended bound modified =>
    obtain ⟨next,ops⟩ := Prod.mk.inj h
    obtain ⟨sign,_,effects,cash,_⟩ :=
      PositionMargin.modified safe.2.2.1.2.2.2.2.2.1 allowed.2.2.2.2 modified
    have ran := app.actual
    rw [ops] at ran
    exact ⟨_,allowed,status,bound,extended,modified,effects,sign,by simp [next,adjusted,Book.put],ops,
      (PositionMargin.reconcile (Ne.symm allowed.2.2.1) safe.2.2.2 cash ran).2.1⟩

theorem Applied.scanned (app : Applied d c s x v a r actor i) (safe : Ready c s)
    (path : i = .tick ∨ ∃ market cap, i = .liquidate market cap) :
    ∃ limit native, i = scanAction c limit native ∧ authorized c s.book actor v.slot limit native ∧
      let m := terms c s.book actor v.slot native
      let out := selected m s.book.table limit s.book.funds
      let closed := out.rows.map LiquidationPass.Receipt.id
      scanCheck m s.book limit ∧
      v.book = (PerpsPosted.scanned c s.book actor v.slot limit native).1 ∧
      x.inv.ops = journal m out.rows ∧
      LiquidationPass.Accounted m s.book.funds out ∧ closed.Nodup ∧
      v.book.table.count + closed.length = s.book.table.count ∧
      (∀ id, ActivePositions.Live v.book.table id ↔
        ActivePositions.Live s.book.table id ∧ id ∉ closed) ∧
      x.inv.ops.length ≤ (if native then 4 else 8) ∧
      (∀ dst, dst ≠ c.vault → v.ledger.balance c.asset dst =
        s.ledger.balance c.asset dst + (out.rows.map (LiquidationPass.credit m dst)).sum) ∧
      ∀ a, a ≠ c.asset → v.ledger.balance a = s.ledger.balance a := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  cases tr <;> try simp at path
  case liquidate allowed check =>
    obtain ⟨next,ops⟩ := Prod.mk.inj h
    have ran := app.actual
    rw [ops] at ran
    obtain ⟨accounted,_,unique,count,live,bound,paid,frame⟩ :=
      scan_result safe.2.2.1 safe.2.1 allowed check safe.2.2.2 ran
    exact ⟨_,_,rfl,allowed,check,next,ops,accounted,unique,by rw [next]; exact count,
      by rw [next]; exact live,by rw [ops]; exact bound,paid,frame⟩

theorem Applied.funded (app : Applied d c s x v a r actor (.fund q)) (safe : Ready c s) :
    0 < q ∧ v.book.funds.pool.cash = s.book.funds.pool.cash + q ∧
      Reserves.surplus v.book.funds.pool = Reserves.surplus s.book.funds.pool + q ∧
      x.inv.ops = send c.asset actor c.vault q ∧
      v.ledger.balance c.asset actor + q * 10^28 = s.ledger.balance c.asset actor := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.fund (n := n) q = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case fund apart positive =>
    obtain ⟨next,ops⟩ := Prod.mk.inj h
    have ran := app.actual
    rw [ops] at ran
    exact ⟨positive,by rw [next]; rfl,by rw [next]; exact
      (PositionMargin.funded safe.2.2.1.2.2.2.2.2.1 q).2.1,ops,(PerpsFunding.payment apart ran).1⟩

theorem Applied.surplus (app : Applied d c s x v a r actor (.surplus dst q)) (safe : Ready c s) :
    actor = c.owner ∧ c.withdrawalOnly = true ∧ 0 < q ∧
    x.inv.ops = send c.asset c.vault dst q ∧
    v.ledger.balance c.asset dst = s.ledger.balance c.asset dst + q * 10^28 ∧
    (s.book.funds.pool.reserved + s.book.funds.pool.earmarked + s.book.funds.totalOwed) * 10^28 ≤
      v.ledger.balance c.asset c.vault := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.surplus dst q = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case surplus owner only apart ok =>
    obtain ⟨_,ops⟩ := Prod.mk.inj h
    have ran := app.actual
    rw [ops] at ran
    have backed := safe.2.2.1.2.2.2.2.2.1
    obtain ⟨_,paid,remains,_⟩ := PositionMargin.withdrawn backed _ _ ok apart safe.2.2.2 ran
    exact ⟨owner,only,(PositionMargin.owner_limit backed ok).1,ops,paid,remains⟩

theorem Applied.added (app : Applied d c s x v a r actor (.add id q)) (safe : Ready c s) :
    let p := (s.book.rows id).position
    let next := (v.book.rows id).position
    (s.book.rows id).owner = actor ∧ (s.book.rows id).manageable ∧ 0 < q ∧
      x.inv.ops = send c.asset actor c.vault q ∧ v.book.index = s.book.index ∧
      (next.margin : Int) + pending next v.book.index =
        (p.margin : Int) + q + pending p s.book.index ∧
      v.book.funds.pool.reserved - next.margin = s.book.funds.pool.reserved - p.margin := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.add (n := n) id q = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case add _ _ owner active locked positive =>
    obtain ⟨after,ops⟩ := Prod.mk.inj h
    obtain ⟨_,_,_,other,_,same⟩ :=
      PositionMargin.topped safe.2.2.1.2.2.2.2.2.1 locked s.book.index q
    refine ⟨owner,active,positive,ops,by rw [after]; rfl,?_⟩
    rw [after]
    let p := (s.book.rows id).position
    by_cases debt : (p.margin : Int) + q + pending p s.book.index < 0
    · have kept : PositionMargin.Projection.topUp s.book.funds.pool p s.book.index q =
          ⟨PositionMargin.Projection.lock s.book.funds.pool q,p.margin + q,
            pending p s.book.index⟩ := by
        simp [PositionMargin.Projection.topUp,PerpsFunding.Projection.settle,debt]
      dsimp only [p] at debt kept
      simp only [raised,Book.put,debt,ite_true,kept,revised]
      simp [pending,PositionMargin.Projection.lock]
      omega
    · have nonnegative : 0 ≤
          (PositionMargin.Projection.topUp s.book.funds.pool p s.book.index q).pending := by
        apply Int.le_of_not_gt
        intro neg
        have locked' := Nat.add_le_add_right locked q
        have safe' := (PositionMargin.funded safe.2.2.1.2.2.2.2.2.1 q).2.2.1
        have low := (PerpsFunding.settle_exact safe' locked' (pending p s.book.index)).2.2.2.2.2.2.2 neg
        apply debt
        simpa using low.2
      dsimp only [p] at debt nonnegative
      simp only [raised,Book.put,debt,ite_false,ite_true,revised]
      refine ⟨?_,other⟩
      rw [← same]
      simp [pending,PerpsFunding.Projection.gain,Int.toNat_of_nonneg nonnegative]

theorem Applied.removed (app : Applied d c s x v a r actor (.remove id q)) (safe : Ready c s) :
    let p := (s.book.rows id).position
    let accrued := PerpsFunding.Projection.settle s.book.funds.pool p.margin (pending p s.book.index)
    trading c s.book actor v.slot id ∧ risk c ∧ (s.book.rows id).status = 1 ∧
    0 < q ∧ (v.book.rows id).position.margin + q = accrued.margin ∧
    (v.book.rows id).position.margin ≥
      PositionMargin.Projection.initial p.size c.mark (rates c v.slot).leverage ∧
    x.inv.ops = send c.asset c.vault actor q ∧
    v.ledger.balance c.asset actor = s.ledger.balance c.asset actor + q * 10^28 := by
  have tr := app.transition
  generalize h : (v.book,x.inv.ops) = out at tr
  generalize eq : Action.remove (n := n) id q = i at tr
  cases tr <;> try cases eq
  case liquidate => unfold scanAction at eq; split at eq <;> contradiction
  case remove admit allowed status reduced =>
    obtain ⟨after,ops⟩ := Prod.mk.inj h
    obtain ⟨positive,_,profit,deposit,withdrawal,_,margin,_,floor,_⟩ :=
      PositionMargin.removed safe.2.2.1.2.2.2.2.2.1 allowed.2.2.2.2 reduced
    have one : x.inv.ops = send c.asset c.vault actor q := by
      rw [ops,payments,profit,deposit,withdrawal]
      simp [send]
    have ran := app.actual
    rw [one] at ran
    refine ⟨allowed,admit,status,positive,?_,?_,one,(PerpsFunding.payment (Ne.symm allowed.2.2.1) ran).2.1⟩
    · simpa [after,adjusted,Book.put] using margin
    · simpa [after,adjusted,Book.put] using floor

end SoraSwap.PerpsPosted
