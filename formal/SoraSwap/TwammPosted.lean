/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.TwammIndexed

/-!
Signed TWAMM schedules, refunds, claims and paid ticks of one hook,
router and DLMM pool. All three share one ordered ledger. A tick without
a posted payment requires a boundary because it can still edit hook state.
-/
namespace SoraSwap.TwammPosted
open TwammIndexed (Manager State Ready Retained Due Linked refundOps claimOps prepare publish place close claim)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)

inductive Route
  | cancel | claim | tick | stale | schedule
  deriving DecidableEq

def Route.name : Route → String
  | .cancel => "dlmm_hooks.hook_manager.cancel_twamm"
  | .claim => "dlmm_hooks.hook_manager.claim_twamm"
  | .tick => "dlmm_hooks.hook_manager.native_twamm_tick"
  | .stale => "dlmm_hooks.hook_manager.remove_stale_twamm"
  | .schedule => "dlmm_hooks.hook_manager.schedule_twamm"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .cancel | .claim | .stale => [⟨"order_id",.name⟩]
    | .tick => []
    | .schedule => [⟨"order_id",.name⟩,⟨"total_in",.quantity⟩,⟨"slice_in",.quantity⟩,
        ⟨"input_is_base",.integer⟩,⟨"min_total_out",.quantity⟩,⟨"start_slot",.integer⟩,
        ⟨"interval_slots",.integer⟩]⟩

def routes : List Route := [.cancel,.claim,.tick,.stale,.schedule]
def route (name : String) := routes.find? fun r => decide (r.name = name)

variable {n : Nat}

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "dlmm_hooks.") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

inductive Action where
  | schedule (id total slice side minOut first interval : Nat)
  | close (id : Nat) (stale : Bool)
  | claim (id : Nat)
  | tick

def identify (c : Manager n) (t : Ticket) := (t.args.lookup "order_id").bind c.identify
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def number (t : Ticket) (field : String) := (t.args.lookup field).bind CoverPosted.natural

def read (c : Manager n) (t : Ticket) : Route → Option Action
  | .cancel => do return .close (← identify c t) false
  | .claim => do return .claim (← identify c t)
  | .stale => do return .close (← identify c t) true
  | .tick => some .tick
  | .schedule => do
    let id ← identify c t
    let total ← quantity t "total_in"
    let slice ← quantity t "slice_in"
    let side ← number t "input_is_base"
    let minOut ← quantity t "min_total_out"
    let first ← number t "start_slot"
    let interval ← number t "interval_slots"
    return .schedule id total slice side minOut first interval

def Local (c : Manager n) (t : Ticket) (id : Nat) : Prop :=
  t.args.lookup "order_id" = some (c.name id) ∧ c.identify (c.name id) = some id

variable {d : Policy n} {c : Manager n} {s v start z : State c}
  {x : MultiSigner.Call n} {a : Approval n} {actor : Fin n} {i : Action} {r : Route}
  {id q now : Nat} {t : Ticket} {out : Ledger.State n}

theorem local_id (ok : identify c t = some id) : Local c t id := by
  obtain ⟨raw,h,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨by rwa [c.inverse raw id seen],by rwa [c.inverse raw id seen]⟩

theorem unambiguous {j : Nat} {u : Ticket} (one : Local c t id) (two : Local c u j)
    (same : t.args.lookup "order_id" = u.args.lookup "order_id") : id = j := by
  have eq := Option.some.inj (one.1.symm.trans (same.trans two.1))
  exact Option.some.inj (one.2.symm.trans (eq.symm ▸ two.2))

def Fields (c : Manager n) (t : Ticket) : Route → Action → Prop
  | .schedule,.schedule i total slice side minOut first interval =>
    Local c t i ∧ t.args.lookup "total_in" = some (AssetNumber.magnitude total) ∧
    t.args.lookup "slice_in" = some (AssetNumber.magnitude slice) ∧
    t.args.lookup "input_is_base" = some (side : Int).repr ∧
    t.args.lookup "min_total_out" = some (AssetNumber.magnitude minOut) ∧
    t.args.lookup "start_slot" = some (first : Int).repr ∧
    t.args.lookup "interval_slots" = some (interval : Int).repr
  | .claim,.claim i | .cancel,.close i false | .stale,.close i true => Local c t i
  | .tick,.tick => True
  | _,_ => False

private theorem num {field : String} (ok : number t field = some q) :
    t.args.lookup field = some (q : Int).repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp (CoverPosted.natural_exact.mp parse)).2]

private theorem qty {field : String} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,found,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,raw⟩ := AssetNumber.quantity_exact parse
  rwa [raw]

theorem fields (ok : read c t r = some i) : Fields c t r i := by
  cases r with
  | tick => cases ok; trivial
  | cancel | claim | stale =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact local_id h
  | schedule =>
    obtain ⟨_,key,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,total,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,slice,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,side,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,minimum,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,interval,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨local_id key,qty total,qty slice,num side,qty minimum,num first,num interval⟩

def order (c : Manager n) (actor : Fin n) (total slice side minOut first interval : Nat) : Twamm.Order :=
  let base := side == 1
  ⟨actor.val,total,slice,minOut,first,interval,c.tick base,c.tick (!base),c.minimum base⟩

instance (o : Twamm.Order) (now wait count : Nat) : Decidable (Twamm.Scheduled o now wait count) :=
  decidable_of_iff (count < 64 ∧ wait ≤ 1000000 ∧
    (now ≤ o.start ∧ o.start - now ≤ wait) ∧ (0 < o.interval ∧ o.interval ≤ wait) ∧
    (0 < o.minimumSlice ∧ o.minimumSlice ≤ o.slice ∧ o.slice ≤ o.total) ∧
    (0 < o.inputTick ∧ 0 < o.outputTick) ∧ (o.inputTick ∣ o.total ∧ o.inputTick ∣ o.slice) ∧
    (o.total % o.slice = 0 ∨ o.minimumSlice ≤ o.total % o.slice))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩,fun h => ⟨h.capacity,h.wait,h.start,h.interval,
        h.sizes,h.ticks,h.aligned,h.tail⟩⟩

variable {ops : List (Ledger.Op n)}

inductive Effect (s : State c) (actor : Fin n) (now : Nat) (ops : List (Ledger.Op n)) :
    Action → State c → Prop where
  | schedule {total slice side minOut first interval id : Nat} {after : Ledger.State n}
      (ticket : TwammCustody.Ticket c.venue)
      (enabled : c.withdrawal = false)
      (fresh : s.slots.owner id = none)
      (direction : side ≤ 1)
      (owner : ticket.owner = actor)
      (spec : ticket.order = order c actor total slice side minOut first interval)
      (link : Linked c (side == 1) ticket)
      (sched : Twamm.Scheduled ticket.order now c.wait s.slots.count)
      (amount : ops = TwammCustody.fund ticket)
      (run : Ledger.run c.market.auth s.ledger ops = some after) :
      Effect s actor now ops (.schedule id total slice side minOut first interval)
        (place s id ticket (side == 1) now after)
  | close {id : Nat} {stale : Bool} {after : Ledger.State n}
      (known : id ∈ s.ids)
      (live : (s.state id).status = .live)
      (permitted : if stale then c.skips < (s.state id).skips else actor = (s.ticket id).owner)
      (amount : ops = refundOps s id)
      (run : Ledger.run c.market.auth s.ledger ops = some after) :
      Effect s actor now ops (.close id stale) (TwammIndexed.close s id stale now after)
  | claim {id : Nat} {after : Ledger.State n}
      (known : id ∈ s.ids)
      (owner : actor = (s.ticket id).owner)
      (dead : (s.state id).status ≠ .live)
      (earned : (s.state id).claimed < (s.state id).executedOut)
      (amount : ops = claimOps s id)
      (run : Ledger.run c.market.auth s.ledger ops = some after) :
      Effect s actor now ops (.claim id) (TwammIndexed.claim s id now after)
  | tick {p : TwammOnline.Plan n} {after : Ledger.State n}
      (due : Due s now)
      (prepared : prepare s now = .ready p)
      (ordered : ops = p.ops)
      (run : Ledger.run c.market.auth s.ledger ops = some after) :
      Effect s actor now ops .tick (publish s now p after)

theorem distinct (c : Manager n) (d : Bool) : c.market.asset d ≠ c.market.asset (!d) := by
  cases d
  · exact c.market.distinct.symm
  · exact c.market.distinct

def execute (s : State c) (actor : Fin n) (now : Nat) (ops : List (Ledger.Op n)) (i : Action) :
    Option {v : State c // Effect s actor now ops i v} :=
  (Ledger.run c.market.auth s.ledger ops).attach.bind fun ⟨_,run⟩ =>
  match i with
  | .schedule id total slice side minOut first interval =>
    let base := side == 1
    let o := order c actor total slice side minOut first interval
    if ok : c.withdrawal = false ∧ s.slots.owner id = none ∧ side ≤ 1 ∧
        c.venue.custody ≠ actor ∧ actor ≠ c.market.vault ∧ Twamm.Scheduled o now c.wait s.slots.count then
      let ticket : TwammCustody.Ticket c.venue :=
        ⟨actor,o,rfl,ok.2.2.2.1,c.market.asset base,c.market.asset (!base),distinct c base,
          now,c.wait,s.slots.count,ok.2.2.2.2.2⟩
      if exactOps : ops = TwammCustody.fund ticket then
        some ⟨_,.schedule ticket ok.1 ok.2.1 ok.2.2.1 rfl rfl ⟨rfl,rfl,rfl,rfl,ok.2.2.2.2.1⟩
          ok.2.2.2.2.2 exactOps run⟩
      else none
    else none
  | .close id stale =>
    if ok : id ∈ s.ids ∧ (s.state id).status = .live ∧
        (if stale then c.skips < (s.state id).skips else actor = (s.ticket id).owner) ∧
        ops = refundOps s id then
      some ⟨_,.close ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 run⟩
    else none
  | .claim id =>
    if ok : id ∈ s.ids ∧ actor = (s.ticket id).owner ∧ (s.state id).status ≠ .live ∧
        (s.state id).claimed < (s.state id).executedOut ∧ ops = claimOps s id then
      some ⟨_,.claim ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 run⟩
    else none
  | .tick =>
    match plan : prepare s now with
    | .stopped _ => none
    | .ready p =>
      if ok : Due s now ∧ ops = p.ops then some ⟨_,.tick ok.1 plan ok.2 run⟩
      else none

theorem Effect.ledger (effect : Effect s actor now ops i v) :
    Ledger.run c.market.auth s.ledger ops = some v.ledger := by
  cases effect <;> assumption

theorem Effect.advance (effect : Effect s actor now ops i v) (init : Ready c s) (time : s.slot ≤ now) :
    Ready c v ∧ Retained s v ∧ v.slot = now := by
  cases effect with
  | schedule t _ fresh _ _ _ link sched amount run =>
    rw [amount] at run
    exact ⟨TwammIndexed.place_ready init fresh sched.capacity link run now,
      TwammIndexed.place_keeps init fresh time _ _ _,rfl⟩
  | close known live permitted amount run =>
    rw [amount] at run
    exact ⟨TwammIndexed.close_ready init live known permitted run now,
      TwammIndexed.close_keeps live time _ _,rfl⟩
  | claim known _ dead earned amount run =>
    rw [amount] at run
    exact ⟨TwammIndexed.claim_ready init known dead earned run now,
      TwammIndexed.claim_keeps earned time _,rfl⟩
  | tick due prepared ordered run =>
    rw [ordered] at run
    exact ⟨TwammIndexed.publish_ready init prepared run,
      TwammIndexed.publish_keeps init prepared due time _,rfl⟩

def step (d : Policy n) (c : Manager n) (s : State c) (b : Batch n) : Option (State c) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let action ← read c a.ticket r
  let now := c.now a.ticket
  if a.ticket.address = c.address ∧ (r = .stale ∨ c.assetOps a.ticket = true) ∧ s.slot ≤ now then
    let out ← execute s actor now b.ops action
    return out.val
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

structure Applied (d : Policy n) (c : Manager n) (s : State c) (x : MultiSigner.Call n)
    (v : State c) (a : Approval n) (r : Route) (actor : Fin n) (i : Action) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : r = .stale ∨ c.assetOps a.ticket = true
  fields : Fields c a.ticket r i
  time : s.slot ≤ c.now a.ticket
  effect : Effect s actor (c.now a.ticket) x.inv.ops i v

theorem applied (ok : step d c s (batch x) = some v) :
    ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨action,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,time⟩ := guards
    obtain ⟨⟨u,move⟩,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    exact ⟨a,r,actor,action,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      fields input,time,move⟩
  · contradiction

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure At (c : Manager n) (start s : State c) (l : Ledger.State n) : Prop where
  ready : Ready c s
  retained : Retained start s
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start s z : State c)
    (x : MultiSigner.Call n) (l u : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some u)
    (ok : step d c s (batch x) = some z) : At c start z u := by
  obtain ⟨initial,kept,rfl⟩ := prior
  obtain ⟨_,_,_,_,app⟩ := applied ok
  obtain ⟨ready,keep,_⟩ := app.effect.advance initial app.time
  exact ⟨ready,kept.trans keep,SwapPosted.same_run app.effect.ledger ran⟩

structure Checked (d : Policy n) (c : Manager n) (start : State c)
    (xs : List (Step pop n)) (z : State c) : Prop where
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
      Applied d c u x v a route actor i ∧ Retained v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State c}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start)
      ⟨initial,.refl _,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨after.ready,.refl _,after.ledger⟩ last
    obtain ⟨a,route,actor,i,app⟩ := applied one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.retained⟩

theorem At.accounting {l : Ledger.State n} (atState : At c start s l) (asset : Ledger.Asset) :
    Ledger.Backed l ∧
    l.balance asset c.venue.custody = c.origin.balance asset c.venue.custody +
      TwammCustody.owed asset s.rows ∧
    l.supply asset = c.origin.supply asset ∧
    (∀ user, user ≠ c.venue.custody → user ≠ c.venue.vault →
      l.balance asset user + (s.rows.map (TwammHistory.committed asset user)).sum =
      c.origin.balance asset user + (s.rows.map (TwammHistory.collected asset user)).sum) ∧
    ∀ side, let coin := c.market.asset side
            let bins := SwapHistory.book c.market.keys s.pool.inventory side
            c.market.initial.balance coin c.market.vault * BinFees.scale + BinLedger.obligations bins ≤
              l.balance coin c.market.vault * BinFees.scale := by
  rw [← atState.ledger]
  have h := atState.ready
  obtain ⟨cash,supply⟩ := TwammCustody.custody h.custody asset
  exact ⟨h.backed,cash,supply,TwammHistory.user_balance h.custody asset,
    fun side => (SwapHistory.custody h.market .first side).2.1⟩

theorem At.order {l : Ledger.State n} (atState : At c start s l) (mem : id ∈ s.ids) :
    Twamm.Sound (s.ticket id).order (s.state id) := by
  obtain ⟨_,_,_,sched⟩ := (s.ticket id).admitted
  have row : (s.ticket id,s.state id) ∈ s.rows := List.mem_map_of_mem mem
  exact (Twamm.accounting sched (TwammCustody.order_history atState.ready.custody _ row)).1

theorem Effect.routed (tick : Effect s actor now ops .tick v) (init : Ready c s) :
    v.last = now ∧
    (∃ p, prepare s now = .ready p ∧
      p.entries = TwammReplay.calls (TwammOnline.observed c.host s.scan now p) now s.side p.prices ∧
      ops = p.entries.flatMap (TwammOnline.effects c.host) ∧
      (p.writes.map Prod.fst).Nodup ∧
      ∀ id, v.state id = (p.writes.lookup id).getD (s.state id)) ∧
    ∀ d, let coin := c.market.asset d
         let before := SwapHistory.book c.market.keys s.pool.inventory d
         let final := SwapHistory.book c.market.keys v.pool.inventory d
         BinLedger.assets final + TwammCustody.owed coin v.rows =
           BinLedger.assets before + TwammCustody.owed coin s.rows ∧
         ∀ user, user ≠ c.venue.custody → user ≠ c.venue.vault →
           v.ledger.balance coin user = s.ledger.balance coin user := by
  cases tick with
  | @tick p after due plan ordered paid =>
    rw [ordered] at paid
    refine ⟨TwammIndexed.published_last due p after,
      ⟨p,plan,(TwammOnline.generated init.snapshot plan).1,
        ordered.trans (TwammOnline.queue plan), (TwammIndexed.selected init plan).1, fun _ => rfl⟩,?_⟩
    intro d
    have snap : TwammTick.Snapshot (TwammOnline.observed c.host s.scan now p) :=
      TwammOnline.snapshot init.snapshot c.host now p.prices
    have result := TwammPool.conservation init.market c.bound snap init.custody
      (TwammIndexed.booked init plan paid) d
    exact ⟨result.1,result.2.2.2.2⟩

theorem Effect.next_tick {w : State c} {who : Fin n} {slot : Nat} {ys : List (Ledger.Op n)}
    (one : Effect s actor now ops .tick v) (init : Ready c s) (later : Retained v z)
    (two : Effect z who slot ys .tick w) : now + c.cadence ≤ slot := by
  have time := later.last
  rw [(one.routed init).1] at time
  cases two with
  | tick due _ _ _ => rw [← due.2.2]; exact Nat.add_le_add_right time _

theorem Effect.no_refund {w : State c} {who : Fin n} {slot : Nat} {ys : List (Ledger.Op n)}
    {stale again : Bool} (first : Effect s actor now ops (.close id stale) v)
    (later : Retained v z) : ¬ Effect z who slot ys (.close id again) w := by
  intro second
  cases first with
  | close known _ _ _ _ =>
    cases second with
    | close _ live _ _ _ =>
      have dead := (later.dead id known (by cases stale <;> simp [TwammIndexed.close,TwammIndexed.edit,TwammIndexed.store])).1
      cases stale <;> simp [TwammIndexed.close,TwammIndexed.edit,TwammIndexed.store,live] at dead

theorem Effect.no_claim {w : State c} {who : Fin n} {slot : Nat} {ys : List (Ledger.Op n)}
    (first : Effect s actor now ops (.claim id) v) (later : Retained v z) :
    ¬ Effect z who slot ys (.claim id) w := by
  intro second
  cases first with
  | claim known _ dead _ _ _ =>
    cases second with
    | claim _ _ _ earned _ =>
      obtain ⟨_,amount,claimed⟩ := later.dead id known (by simpa [TwammIndexed.claim,TwammIndexed.edit,TwammIndexed.store] using dead)
      simp [TwammIndexed.claim,TwammIndexed.edit,TwammIndexed.store] at amount claimed
      omega

end SoraSwap.TwammPosted
