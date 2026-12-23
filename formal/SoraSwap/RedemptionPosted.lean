/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.Redemption

/-!
Signed redemptions for one issued market between configuration changes or NAV reports.
The host supplies the opening book, existing IDs at other markets, roles and heights.
-/
namespace SoraSwap.RedemptionPosted
open Redemption (Config Action Covered Separate Run)
open Redemption.Projection (execute quote)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

structure Manager (n m : Nat) where
  address : String
  market : String
  config : Config n
  name : Fin m → String
  unique : ∀ i j, name i = name j → i = j
  other : String → Bool
  now : Ticket → Nat
  assetOps : Ticket → Bool


structure State (n m : Nat) where
  book : Redemption.State n m
  slot : Nat

inductive Route
  | cancel | request | settle
  deriving DecidableEq

def Route.name : Route → String
  | .cancel => "rwa.market.cancel_redemption"
  | .request => "rwa.market.request_redemption"
  | .settle => "rwa.market.settle_redemption"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .cancel | .settle => [⟨"redemption_id",.name⟩]
    | .request => [⟨"market_id",.name⟩,⟨"redemption_id",.name⟩,⟨"shares",.quantity⟩,
      ⟨"min_payout",.quantity⟩]⟩

def routes : List Route := [.cancel,.request,.settle]

def route (name : String) : Option Route := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "rwa.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

variable {n m : Nat}

def identify (c : Manager n m) (t : Ticket) : Option (Fin m) := do
  let raw ← t.args.lookup "redemption_id"
  if c.other raw then none else (List.finRange m).find? (fun j => decide (c.name j = raw))

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def State.ledger (s : State n m) := s.book.ledger

def read (c : Manager n m) (t : Ticket) : Route → Option (Action m)
  | .cancel => do return .cancel (← identify c t)
  | .settle => do return .settle (← identify c t)
  | .request => do
    if t.args.lookup "market_id" = some c.market then
      return .request (← identify c t) (← quantity t "shares") (← quantity t "min_payout")
    else none

variable {d : Policy n} {c : Manager n m} {s v start z : State n m} {x : MultiSigner.Call n}
  {a : Approval n} {actor : Fin n} {i : Action m} {r : Route}
  {id : Fin m} {q floor : Nat} {t : Ticket} {out : Ledger.State n}

def Local (c : Manager n m) (t : Ticket) (id : Fin m) : Prop :=
  t.args.lookup "redemption_id" = some (c.name id) ∧ c.other (c.name id) = false

theorem local_id (ok : identify c t = some id) : Local c t id := by
  obtain ⟨raw,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · contradiction
  · rename_i free
    have hit := List.find?_some rest
    have eq := of_decide_eq_true hit
    exact ⟨by rw [eq,h],by simpa [eq] using free⟩

theorem unambiguous {j : Fin m} {u : Ticket}
    (one : Local c t id) (two : Local c u j)
    (same : t.args.lookup "redemption_id" = u.args.lookup "redemption_id") : id = j :=
  c.unique _ _ (Option.some.inj (one.1.symm.trans (same.trans two.1)))

def Fields (c : Manager n m) (t : Ticket) : Route → Action m → Prop
  | .request,.request id q floor => t.args.lookup "market_id" = some c.market ∧ Local c t id ∧
      t.args.lookup "shares" = some (AssetNumber.magnitude q) ∧
      t.args.lookup "min_payout" = some (AssetNumber.magnitude floor)
  | .cancel,.cancel id | .settle,.settle id => Local c t id
  | _,_ => False

private theorem qty {field : String} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

theorem fields (ok : read c t r = some i) : Fields c t r i := by
  cases r with
  | cancel | settle =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact local_id h
  | request =>
    rw [read] at ok
    split at ok
    · rename_i name
      obtain ⟨_,key,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,least,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact ⟨name,local_id key,qty h,qty least⟩
    · contradiction

def payments (c : Config n) (s : Redemption.State n m) (actor : Fin n) : Action m → List (Ledger.Op n)
  | .request _ q _ => [⟨c.share,.transfer actor c.custody q⟩]
  | .settle j => match s.ticket j with
    | some y => [⟨c.nav,.transfer actor y.owner y.payout⟩,⟨c.share,.transfer c.custody actor y.shares⟩]
    | none => []
  | .cancel j => match s.ticket j with
    | some y => [⟨c.share,.transfer c.custody y.owner y.shares⟩]
    | none => []
  | _ => []

instance (cfg : Config n) (who : Fin n) (act : Action m) : Decidable (Separate cfg who act) := by
  cases act <;> unfold Separate <;> infer_instance

def step (d : Policy n) (c : Manager n m) (s : State n m) (b : Batch n) : Option (State n m) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read c a.ticket r
  let slot := c.now a.ticket
  if a.ticket.address = c.address ∧ c.assetOps a.ticket = true ∧ s.slot ≤ slot ∧ Separate c.config actor i ∧
      b.ops = payments c.config s.book actor i then
    return ⟨← execute c.config (fun _ _ => true) s.book actor slot i,slot⟩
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

private theorem singleton {auth : Ledger.Admit n} {l : Ledger.State n} {op : Ledger.Op n} :
    Ledger.run auth l [op] = Ledger.step auth l op := by
  cases h : Ledger.step auth l op <;> simp [Ledger.run,h]

theorem reauthorize {auth : Ledger.Admit n} {u : Redemption.State n m} {slot : Nat}
    (args : Fields c t r i)
    (exec : execute c.config (fun _ _ => true) s.book actor slot i = some u)
    (ran : Ledger.run auth s.ledger (payments c.config s.book actor i) = some out) :
    u.ledger = out ∧ execute c.config auth s.book actor slot i = some u := by
  unfold State.ledger at ran
  cases i with
  | report | window => cases r <;> contradiction
  | request j amount floor =>
    rw [execute] at exec ⊢
    split at exec
    · rename_i ok
      obtain ⟨l,paid,rfl⟩ := Option.map_eq_some_iff.mp exec
      have same := SwapPosted.same_run (ops := [⟨c.config.share,.transfer actor c.config.custody amount⟩])
        (by rw [singleton]; exact paid) ran
      subst out
      rw [payments,singleton] at ran
      exact ⟨rfl,by rw [ite_eq_left ok,ran]; rfl⟩
    · contradiction
  | settle j =>
    obtain ⟨y,found,pass⟩ := Option.bind_eq_some_iff.mp exec
    split at pass
    · rename_i ok
      obtain ⟨l,paid,rfl⟩ := Option.map_eq_some_iff.mp pass
      simp only [payments,found] at ran
      have same := SwapPosted.same_run paid ran
      subst out
      exact ⟨rfl,by simp only [execute,found,Option.bind_some,ite_eq_left ok,ran]; rfl⟩
    · contradiction
  | cancel j =>
    obtain ⟨y,found,pass⟩ := Option.bind_eq_some_iff.mp exec
    split at pass
    · rename_i ok
      obtain ⟨l,paid,rfl⟩ := Option.map_eq_some_iff.mp pass
      simp only [payments,found] at ran
      have same := SwapPosted.same_run (ops := [⟨c.config.share,.transfer c.config.custody y.owner y.shares⟩])
        (by rw [singleton]; exact paid) ran
      subst out
      rw [singleton] at ran
      exact ⟨rfl,by simp only [execute,found,Option.bind_some,ite_eq_left ok,ran]; rfl⟩
    · contradiction

structure Applied (d : Policy n) (c : Manager n m) (s : State n m) (x : MultiSigner.Call n)
    (v : State n m) (a : Approval n) (r : Route) (actor : Fin n) (i : Action m) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  fields : Fields c a.ticket r i
  role : c.assetOps a.ticket = true
  monotone : s.slot ≤ v.slot
  time : v.slot = c.now a.ticket
  separate : Separate c.config actor i
  payment : x.inv.ops = payments c.config s.book actor i
  executed : execute c.config x.inv.auth s.book actor v.slot i = some v.book

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i valid
    obtain ⟨addr,role,time,sep,matchOps⟩ := valid
    obtain ⟨u,exec,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have ops : x.inv.ops = payments c.config s.book actor i := matchOps
    rw [ops] at ran
    obtain ⟨eq,result⟩ := reauthorize (fields input) exec ran
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨eq,a,r,actor,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,
      fields input,role,time,rfl,sep,ops,result⟩
  · contradiction

private theorem unchanged {auth : Ledger.Admit n} {l : Ledger.State n}
    {coin : Nat} {src dst : Fin n} {amount : Nat}
    (ok : Ledger.step auth l ⟨coin,.transfer src dst amount⟩ = some out) :
    out.supply = l.supply ∧ out.policy = l.policy := by
  have same (a : Nat) : out.supply a = l.supply a ∧ out.policy a = l.policy a := by
    by_cases e : a = coin
    · subst a
      exact ⟨(Ledger.exact_step ok).2.2,Ledger.transfer_policy ok⟩
    · have h := Ledger.frame ok a e
      exact ⟨h.2.1,h.1⟩
  exact ⟨funext fun a => (same a).1,funext fun a => (same a).2⟩

theorem Applied.supply (app : Applied d c s x v a r actor i) :
    v.ledger.supply = s.ledger.supply ∧ v.ledger.policy = s.ledger.policy := by
  have args := app.fields
  have exec := app.executed
  cases i with
  | report | window => cases r <;> contradiction
  | request =>
    obtain ⟨_,_,_,_,_,_,_,h⟩ := Redemption.lock exec
    exact unchanged h
  | cancel =>
    obtain ⟨_,_,_,_,_,_,_,h⟩ := Redemption.cancellation exec
    exact unchanged h
  | settle =>
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := Redemption.settlement exec
    obtain ⟨_,one,two⟩ := Option.bind_eq_some_iff.mp h
    rw [singleton] at two
    exact ⟨(unchanged two).1.trans (unchanged one).1,(unchanged two).2.trans (unchanged one).2⟩

def Clean (c : Manager n m) (s : State n m) : Prop :=
  ∀ j, c.other (c.name j) = true → s.book.ticket j = none

theorem Applied.clean (app : Applied d c s x v a r actor i) (prior : Clean c s) : Clean c v := by
  intro j occupied
  have args := app.fields
  have exec := app.executed
  cases i with
  | report | window => cases r <;> contradiction
  | request k amount floor =>
    have free : c.other (c.name k) = false := by
      cases r <;> simp only [Fields] at args
      exact args.2.1.2
    have diff : j ≠ k := by intro eq; rw [eq,free] at occupied; contradiction
    rw [execute] at exec
    split at exec
    · obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp exec
      rw [← same]
      simp [Redemption.Projection.put,diff,prior j occupied]
    · contradiction
  | cancel k | settle k =>
    obtain ⟨_,found,ok⟩ := Option.bind_eq_some_iff.mp exec
    have diff : j ≠ k := by
      intro eq
      rw [← eq,prior j occupied] at found
      contradiction
    split at ok
    · obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp ok
      rw [← same]
      simp [Redemption.Projection.put,diff,prior j occupied]
    · contradiction

def Ready (c : Manager n m) (s : State n m) :=
  0 < c.config.tick ∧ Covered c.config s.book ∧ Clean c s

def History (c : Manager n m) (s z : State n m) :=
  ∃ calls, Run c.config s.book calls z.book ∧
    ∀ p ∈ calls, Separate c.config p.1 p.2

private theorem append {cfg : Config n} {u y w : Redemption.State n m}
    {calls : List (Fin n × Action m)} {auth : Ledger.Admit n} {slot : Nat}
    (prior : Run cfg u calls y) (ok : execute cfg auth y actor slot i = some w) :
    Run cfg u (calls ++ [(actor,i)]) w := by
  induction prior with
  | nil => exact .cons ok (.nil _)
  | cons head _ ih => exact .cons head (ih ok)

structure At (c : Manager n m) (start s : State n m) (l : Ledger.State n) : Prop where
  history : History c start s
  ready : Ready c s
  time : start.slot ≤ s.slot
  supply : s.ledger.supply = start.ledger.supply
  policy : s.ledger.policy = start.ledger.policy
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n m) (start : State n m)
    (s v : State n m) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨eq,_,_,_,_,app⟩ := applied ran ok
  obtain ⟨calls,hist,sep⟩ := prior.history
  refine ⟨⟨_,append hist app.executed,?_⟩,
    ⟨prior.ready.1,Redemption.preserves prior.ready.2.1 app.executed app.separate,
      app.clean prior.ready.2.2⟩,Nat.le_trans prior.time app.monotone,
    app.supply.1.trans prior.supply,app.supply.2.trans prior.policy,eq⟩
  intro p mem
  rcases List.mem_append.mp mem with old | last
  · exact sep p old
  · rw [List.mem_singleton.mp last]
    exact app.separate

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
    ∃ u v a route actor i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor i ∧ History c v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n m}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨⟨[],.nil _,by simp⟩,initial,Nat.le_refl _,rfl,rfl,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨⟨[],.nil _,by simp⟩,after.ready,Nat.le_refl _,rfl,rfl,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.history⟩


theorem Applied.request (app : Applied d c s x v a .request actor (.request id q floor)) :
    a.ticket.args.lookup "market_id" = some c.market ∧ Local c a.ticket id ∧
    a.ticket.args.lookup "shares" = some (AssetNumber.magnitude q) ∧
    a.ticket.args.lookup "min_payout" = some (AssetNumber.magnitude floor) ∧
    floor ≤ quote c.config q s.book.price ∧
    s.book.ticket id = none ∧ actor ≠ c.config.custody ∧ 0 < q ∧
    q ≤ s.book.total - s.book.reserved ∧
    x.inv.ops = [⟨c.config.share,.transfer actor c.config.custody q⟩] ∧
    v.book.reserved = s.book.reserved + q ∧
    v.book.ticket id = some ⟨actor,q,s.book.price,quote c.config q s.book.price,
      c.now a.ticket + s.book.window,1⟩ := by
  obtain ⟨_,free,pos,room,⟨_,least⟩,stored,reserved,_⟩ := Redemption.lock app.executed
  rw [app.time] at stored
  exact ⟨app.fields.1,app.fields.2.1,app.fields.2.2.1,app.fields.2.2.2,least,free,app.separate,pos,room,
    app.payment,reserved,stored⟩

theorem Applied.settlement (app : Applied d c s x v a .settle actor (.settle id)) :
    Local c a.ticket id ∧ actor = c.config.controller ∧
    ∃ y, s.book.ticket id = some y ∧ y.status = 1 ∧ c.now a.ticket ≤ y.deadline ∧
      x.inv.ops = [⟨c.config.nav,.transfer actor y.owner y.payout⟩,
        ⟨c.config.share,.transfer c.config.custody actor y.shares⟩] ∧
      v.book.total + y.shares = s.book.total ∧ v.book.reserved + y.shares = s.book.reserved ∧
      v.book.ticket id = some {y with status := 2} := by
  obtain ⟨who,y,found,live,time,stored,total,reserved,_⟩ := Redemption.settlement app.executed
  exact ⟨app.fields,who,y,found,live,app.time ▸ time,
    by simp only [app.payment,payments,found],total,reserved,stored⟩

theorem Applied.cancellation (app : Applied d c s x v a .cancel actor (.cancel id)) :
    Local c a.ticket id ∧
    ∃ y, s.book.ticket id = some y ∧ y.status = 1 ∧ y.owner = actor ∧
      x.inv.ops = [⟨c.config.share,.transfer c.config.custody y.owner y.shares⟩] ∧
      v.book.total = s.book.total ∧ v.book.reserved + y.shares = s.book.reserved ∧
      v.book.ticket id = some {y with status := 3} := by
  obtain ⟨y,found,live,who,stored,total,reserved,_⟩ := Redemption.cancellation app.executed
  exact ⟨app.fields,y,found,live,who,by simp only [app.payment,payments,found],total,reserved,stored⟩

/-- For equal signed redemption names, bridge the request to the actual
    two-leg payment, even through other redemptions or a later NAV report. -/
theorem Applied.original {l u : State n m} {b : Approval n} {y : MultiSigner.Call n}
    {d' : Policy n} {j : Fin m} {who : Fin n} (initial : Ready c s)
    (first : Applied d c s x v a .request actor (.request id q floor))
    (later : History c v l)
    (last : Applied d' c l y u b .settle who (.settle j))
    (same : a.ticket.args.lookup "redemption_id" = b.ticket.args.lookup "redemption_id") :
    let value := quote c.config q s.book.price
    j = id ∧ who = c.config.controller ∧ c.now b.ticket ≤ c.now a.ticket + s.book.window ∧
    0 < value ∧ floor ≤ value ∧ value * 10 ^ 28 ≤ q * s.book.price ∧
    q * s.book.price < (value + c.config.tick) * 10 ^ 28 ∧ c.config.tick ∣ value ∧
    y.inv.ops = [⟨c.config.nav,.transfer who actor value⟩,
      ⟨c.config.share,.transfer c.config.custody who q⟩] ∧
    Ledger.run y.inv.auth l.ledger y.inv.ops = some u.ledger := by
  have equal := unambiguous first.request.2.1 last.settlement.1 same
  subst j
  obtain ⟨_,run,_⟩ := later
  obtain ⟨controller,time,pos,least,lo,hi,tick,ran⟩ :=
    Redemption.original_payment initial.1 first.executed run last.executed
  obtain ⟨_,_,_,_,_,opened,_⟩ := Redemption.lock first.executed
  obtain ⟨_,during,_⟩ := Redemption.frozen run id _ opened
  have pay := last.payment
  rw [payments,during] at pay
  rw [last.time,first.time] at time
  exact ⟨rfl,controller,time,pos,least,lo,hi,tick,pay,by rw [pay,controller]; exact ran⟩

theorem Applied.no_repeat (app : Applied d c s x v a r actor i)
    (closed : (r = .settle ∧ i = .settle id) ∨ (r = .cancel ∧ i = .cancel id))
    (later : History c v z) (auth : Ledger.Admit n) (who : Fin n) (slot shares floor : Nat) :
    execute c.config auth z.book who slot (.request id shares floor) = none ∧
    execute c.config auth z.book who slot (.settle id) = none ∧
    execute c.config auth z.book who slot (.cancel id) = none := by
  obtain ⟨_,run,_⟩ := later
  rcases closed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,stored⟩ := app.settlement
    exact (Redemption.no_repeat stored (show (2 : Nat) ≠ 1 by decide) run).2
  · obtain ⟨_,_,_,_,_,_,_,_,stored⟩ := app.cancellation
    exact (Redemption.no_repeat stored (show (3 : Nat) ≠ 1 by decide) run).2

end SoraSwap.RedemptionPosted
