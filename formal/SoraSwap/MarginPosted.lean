/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.MarginExecution
import SoraSwap.MarginRecipient

/-!
Posted collateral payments for a single registered market. The manager
and opening account book, including the names occupied by other markets,
are authenticated externally. A zero seizure clears exposure without a
transfer. The native interval must therefore end on a liquidation with
no posted operations, as well as on control changes.
-/
namespace SoraSwap.MarginPosted
open MarginExecution (Config Account Update Call Aligned Sound History applyCall)
open AssetInstruction (Resolution)
open MarginExecution.Projection (prepare put execute valid refresh empty)
open Markets.Margin (S health seize)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

abbrev State := MarginExecution.State

structure Manager (n m : Nat) where
  address : String
  market : String
  config : Config n
  name : Fin m → String
  unique : ∀ i j, name i = name j → i = j
  other : String → Bool
  assetOps : Ticket → Bool

inductive Route
  | deposit | liquidate | withdraw
  deriving DecidableEq

def Route.name : Route → String
  | .deposit => "margin.portfolio_margin.deposit_collateral"
  | .liquidate => "margin.portfolio_margin.liquidate_account"
  | .withdraw => "margin.portfolio_margin.withdraw_collateral"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .deposit => [⟨"market_id",.name⟩,⟨"account_key",.name⟩,⟨"amount",.quantity⟩]
    | .liquidate => [⟨"account_key",.name⟩]
    | .withdraw => [⟨"account_key",.name⟩,⟨"amount",.quantity⟩]⟩

def routes : List Route := [.deposit,.liquidate,.withdraw]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "margin.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

variable {n m : Nat} {d : Policy n} {c : Manager n m} {s v start z : State n m}
  {x : MultiSigner.Call n} {a : Approval n} {actor : Fin n} {u : Update n} {i : Call} {r : Route}
  {id : Fin m} {q : Nat} {t : Ticket} {out : Ledger.State n}

def identify (c : Manager n m) (t : Ticket) : Option (Fin m) := do
  let raw ← t.args.lookup "account_key"
  if c.other raw then none else (List.finRange m).find? fun j => decide (c.name j = raw)

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def read (c : Manager n m) (t : Ticket) : Route → Option (Fin m × Call)
  | .deposit => do
    if t.args.lookup "market_id" = some c.market then
      return (← identify c t,.deposit (← quantity t "amount"))
    else none
  | .withdraw => do return (← identify c t,.withdraw (← quantity t "amount"))
  | .liquidate => do return (← identify c t,.liquidate)

def Local (c : Manager n m) (t : Ticket) (id : Fin m) : Prop :=
  t.args.lookup "account_key" = some (c.name id) ∧ c.other (c.name id) = false

theorem local_id (ok : identify c t = some id) : Local c t id := by
  obtain ⟨raw,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · contradiction
  · rename_i free
    have hit := List.find?_some rest
    have eq := of_decide_eq_true hit
    exact ⟨by rw [eq,h],by simpa [eq] using free⟩

theorem unambiguous {j : Fin m} {other : Ticket}
    (one : Local c t id) (two : Local c other j)
    (same : t.args.lookup "account_key" = other.args.lookup "account_key") : id = j :=
  c.unique _ _ (Option.some.inj (one.1.symm.trans (same.trans two.1)))

def Fields (c : Manager n m) (t : Ticket) : Route → Call → Prop
  | .deposit,.deposit q => t.args.lookup "market_id" = some c.market ∧
      t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .withdraw,.withdraw q => t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .liquidate,.liquidate => True
  | _,_ => False

private theorem qty (ok : quantity t "amount" = some q) :
    t.args.lookup "amount" = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

theorem fields (ok : read c t r = some (id,i)) : Local c t id ∧ Fields c t r i := by
  cases r with
  | liquidate =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨local_id h,trivial⟩
  | deposit =>
    rw [read] at ok
    split at ok
    · rename_i market
      obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,amount,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact ⟨local_id h,market,qty amount⟩
    · contradiction
  | withdraw =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,amount,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨local_id h,qty amount⟩

instance (cfg : Config n) (input : Call) : Decidable (Aligned cfg input) := by
  cases input <;> simp only [Aligned] <;> infer_instance

def payment (cfg : Config n) (y : Update n) : Ledger.Op n :=
  ⟨cfg.asset,.transfer y.src y.dst y.amount⟩

def step (d : Policy n) (c : Manager n m) (s : State n m) (b : Batch n) : Option (State n m) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let (id,i) ← read c a.ticket r
  let u ← prepare c.config s.penalty actor (s.account id) i
  if a.ticket.address = c.address ∧ c.assetOps a.ticket ∧ Aligned c.config i ∧
      0 < u.amount ∧ b.ops = [payment c.config u] then
    let l ← Ledger.step (fun _ _ => true) s.ledger (payment c.config u)
    return {s with ledger := l, account := put s id u.next}
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n m) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

theorem reauthorize {auth : Ledger.Admit n} {l : Ledger.State n}
    (plan : prepare c.config s.penalty actor (s.account id) i = some u)
    (pos : 0 < u.amount)
    (paid : Ledger.step (fun _ _ => true) s.ledger (payment c.config u) = some l)
    (ran : Ledger.run auth s.ledger [payment c.config u] = some out) :
    l = out ∧ execute c.config auth s id actor i =
      some {s with ledger := l, account := put s id u.next} := by
  obtain ⟨w,move,done⟩ := Option.bind_eq_some_iff.mp ran
  have actual := move
  have grant := (Ledger.exact_step move).1
  unfold Ledger.step at move
  rw [grant] at move
  cases Option.some.inj (paid.symm.trans move)
  refine ⟨Option.some.inj done,?_⟩
  simp only [execute,plan,Option.bind_some,MarginExecution.Projection.move,ite_eq_left pos]
  rw [show Ledger.step auth s.ledger ⟨c.config.asset,.transfer u.src u.dst u.amount⟩ = some l from actual]
  rfl

structure Applied (d : Policy n) (c : Manager n m) (s : State n m) (x : MultiSigner.Call n)
    (v : State n m) (a : Approval n) (r : Route) (actor : Fin n)
    (id : Fin m) (i : Call) (u : Update n) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : c.assetOps a.ticket = true
  key : Local c a.ticket id
  fields : Fields c a.ticket r i
  aligned : Aligned c.config i
  prepared : prepare c.config s.penalty actor (s.account id) i = some u
  positive : 0 < u.amount
  payments : x.inv.ops = [payment c.config u]
  executed : execute c.config x.inv.auth s id actor i = some v

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor id i u, Applied d c s x v a r actor id i u := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨id,i⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,aligned,pos,ops⟩ := guards
    obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    change x.inv.ops = [payment c.config u] at ops
    rw [ops] at ran
    obtain ⟨same,exec⟩ := reauthorize (c := c) prep pos paid ran
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨same,a,r,actor,id,i,u,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      (fields input).1,(fields input).2,aligned,prep,pos,ops,exec⟩
  · contradiction

def Clean (c : Manager n m) (s : State n m) : Prop :=
  ∀ j, c.other (c.name j) = true → s.account j = none

def Ready (c : Manager n m) (s : State n m) : Prop :=
  valid c.config ∧ Sound c.config s ∧ Clean c s

theorem Applied.deposit (app : Applied d c s x v a r actor id (.deposit q) u) :
    let p := (s.account id).getD (empty actor)
    0 < q ∧ c.config.tick ∣ q ∧ p.owner = actor ∧ actor ≠ c.config.vault ∧
    v.account id = some (refresh c.config {p with collateral := p.collateral + q}) ∧
    x.inv.ops = [⟨c.config.asset,.transfer actor c.config.vault q⟩] := by
  obtain ⟨pos,owner,diff,update,_⟩ := MarginExecution.deposit app.executed
  have plan := app.prepared
  simp only [prepare] at plan
  split at plan
  · cases plan; exact ⟨pos,app.aligned,owner,diff,update,app.payments⟩
  · contradiction

theorem Applied.withdraw (app : Applied d c s x v a r actor id (.withdraw q) u)
    (initial : Ready c s) :
    ∃ p, s.account id = some p ∧ p.owner = actor ∧ 0 < q ∧ c.config.tick ∣ q ∧ q ≤ p.collateral ∧
      v.account id = some (refresh c.config {p with collateral := p.collateral - q}) ∧
      c.config.threshold ≤ health (p.collateral - q) p.exposure c.config.weight ∧
      x.inv.ops = [⟨c.config.asset,.transfer c.config.vault actor q⟩] := by
  obtain ⟨p,found,owner,pos,limit,update,_,_⟩ := MarginExecution.withdrawn initial.1 app.executed
  have plan := app.prepared
  simp only [prepare,found,Option.bind_some] at plan
  split at plan
  · rename_i guard
    cases plan
    refine ⟨p,found,owner,pos,app.aligned,limit,update,?_,app.payments⟩
    simpa [refresh,MarginExecution.recalc_exact] using guard.2.2.2
  · contradiction

/-- Anyone with the grant may trigger a liquidation. The controller
    receives the collateral, even when the caller is a different account. -/
theorem Applied.liquidate (app : Applied d c s x v a r actor id .liquidate u)
    (initial : Ready c s) :
    ∃ p, s.account id = some p ∧ p.healthBps < c.config.threshold ∧
      0 < p.collateral ∧ p.collateral < p.exposure ∧
      seize p.collateral p.exposure s.penalty c.config.tick = p.collateral ∧
      v.account id = some { p with
        collateral := 0, exposure := 0, healthBps := 10000 * S, liquidations := p.liquidations + 1 } ∧
      x.inv.ops = [⟨c.config.asset,.transfer c.config.vault c.config.controller p.collateral⟩] ∧
      (c.config.vault = c.config.controller →
        v.ledger.balance c.config.asset = s.ledger.balance c.config.asset) := by
  obtain ⟨p,found,bad,debt,full,update,_⟩ := MarginExecution.liquidated initial.1 initial.2.1 app.executed
  have plan := app.prepared
  simp only [prepare,found,Option.bind_some,full] at plan
  split at plan
  · cases plan
    exact ⟨p,found,bad,app.positive,debt,full,update,app.payments,
      fun same => MarginExecution.vault_is_controller initial.1 initial.2.1 same app.executed⟩
  · contradiction

/-- With no intervening exposure edits, an existing position can be
    liquidated at most once. A later collateral deposit cannot revive it. -/
def Progress (p y : Account n) : Prop :=
  y.owner = p.owner ∧ y.approval = p.approval ∧
    ((y.exposure = p.exposure ∧ y.liquidations = p.liquidations) ∨
     (0 < p.exposure ∧ y.exposure = 0 ∧ y.liquidations = p.liquidations + 1))

def Segment (s z : State n m) : Prop :=
  ∀ j p, s.account j = some p → ∃ y, z.account j = some y ∧ Progress p y

theorem Segment.refl (s : State n m) : Segment s s := by
  intro j p seen
  exact ⟨p,seen,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

theorem Segment.trans (first : Segment start s) (last : Segment s z) : Segment start z := by
  intro j p seen
  obtain ⟨y,hit,owner,approval,old⟩ := first j p seen
  obtain ⟨w,final,next,limit,new⟩ := last j y hit
  exact ⟨w,final,next.trans owner,limit.trans approval,by omega⟩

theorem Applied.segment (app : Applied d c s x v a r actor id i u)
    (initial : Ready c s) : Segment s v := by
  intro j p seen
  by_cases eq : j = id
  · subst j
    have args := app.fields
    cases i with
    | deposit amount =>
      have update := app.deposit
      rw [seen] at update
      exact ⟨_,update.2.2.2.2.1,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    | withdraw amount =>
      obtain ⟨_,found,_,_,_,_,update,_,_⟩ := app.withdraw initial
      cases Option.some.inj (seen.symm.trans found)
      exact ⟨_,update,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    | liquidate =>
      obtain ⟨_,found,_,pos,debt,_,update,_,_⟩ := app.liquidate initial
      cases Option.some.inj (seen.symm.trans found)
      exact ⟨_,update,rfl,rfl,.inr ⟨Nat.lt_trans pos debt,rfl,rfl⟩⟩
    | approve _ | lock _ | release _ => cases r <;> contradiction
  · have other := (MarginExecution.preserves initial.1 initial.2.1 app.aligned app.executed).2.2.2 j eq
    exact ⟨p,other.trans seen,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

theorem Applied.no_repeat (app : Applied d c s x v a r actor id .liquidate u)
    (initial : Ready c s) (later : Segment v z) (final : Ready c z)
    (who : Fin n) (auth : Ledger.Admit n) :
    execute c.config auth z id who .liquidate = none := by
  obtain ⟨_,_,_,_,_,_,update,_,_⟩ := app.liquidate initial
  obtain ⟨y,found,_,_,unchanged⟩ := later _ _ update
  have clear : y.exposure = 0 := unchanged.elim And.left (fun h => h.2.1)
  have healthy := (final.2.1.positions _ _ found).current
  simp [health,clear] at healthy
  simp [execute,prepare,found,healthy,Nat.not_lt_of_le initial.1.2.2.2.1]

structure At (c : Manager n m) (start s : State n m) (l : Ledger.State n) : Prop where
  history : History c.config start s
  ready : Ready c s
  segment : Segment start s
  penalty : s.penalty = start.penalty
  supply : s.ledger.supply = start.ledger.supply
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n m) (start : State n m)
    (s v : State n m) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨same,_,_,actor,id,i,_,app⟩ := applied ran ok
  have next := prior.history.next x.inv.auth id actor i (fun _ _ => app.aligned)
  simp only [applyCall,app.executed,Option.getD_some] at next
  obtain ⟨cfg,safe,clean⟩ := prior.ready
  obtain ⟨sound,supply,_,frame⟩ := MarginExecution.preserves cfg safe app.aligned app.executed
  obtain ⟨_,_,_,_,penalty⟩ := MarginExecution.unpack app.executed
  refine ⟨next,⟨cfg,sound,?_⟩,prior.segment.trans (app.segment prior.ready),
    penalty.trans prior.penalty,supply.trans prior.supply,same⟩
  intro j occupied
  have away : j ≠ id := by
    intro eq
    rw [eq,app.key.2] at occupied
    contradiction
  exact (frame j away).trans (clean j occupied)

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n m) (start : State n m)
    (xs : List (Step pop n)) (z : State n m) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor id i change, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor id i change ∧ Segment v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n m}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨.start,initial,.refl _,rfl,rfl,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨.start,after.ready,.refl _,rfl,rfl,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,id,i,out,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,id,i,out,first,one,last,before,after,app,later.segment⟩

end SoraSwap.MarginPosted
