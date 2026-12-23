/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.OptionsSettlement

/-!
One signed factory interval between changes to the oracle, lifecycle, risk
controls or other nonpayment inputs. The host supplies a faithful opening
book, series and position indices, accepted oracle histories, settlement
scale, heights and permissions. An oracle history is frozen at the start
of the interval. A new purchase cannot use an opening mark or final result.
Sync, close and all three exercises need a boundary on an empty notice.
The live-series enumeration is abstracted: a posted sync refunds an existing
live writer, so cannot consume an additional slot. Arithmetic outside the
checked shout and outperformance payout helpers has the assumptions of the product models.
-/
namespace SoraSwap.OptionsPosted
open AssetIntent (Ticket)
open AssetPermit (Approval)
open AssetInstruction (Resolution)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open OptionsCustody (Sound excess withdrawn)
open OptionsCustody.Projection (Factory Config Call Leg prepare pay execute put)
open OptionsExercise.Projection (Terms Packet Row select price)
open OptionsPurchase.Projection (Series utilisation update premium collateral)
open OptionsLifecycle (terms)
open MultiSigner (Step ledger)

variable {n m p : Nat}

deriving instance DecidableEq for OptionsExercise.Projection.Final
deriving instance DecidableEq for OptionsExercise.Projection.Data
deriving instance DecidableEq for Packet
deriving instance DecidableEq for Terms

structure Round where
  series : Series
  strike : Nat
  previous : Int
  oracleSlot : Int
  result : Option Packet

def Round.terms (u : Round) := OptionsLifecycle.terms u.series u.strike

structure Feed (n : Nat) where
  terms : Terms
  previous : Int
  atSlot : Nat
  log : OptionsExercise.Log n
  row : Row
  evidence : OptionsExercise.History terms previous atSlot log row

structure Manager (n m p : Nat) where
  address : String
  config : Config n
  scale : Fin 29
  series : Int → Option (Fin m)
  seriesId : Fin m → Int
  seriesInverse : ∀ id j, series id = some j → seriesId j = id
  position : Nat → Option (Fin p)
  positionId : Fin p → Nat
  positionInverse : ∀ id k, position id = some k → positionId k = id
  opening : Nat
  now : Ticket → Nat
  admin : Ticket → Bool
  assetOps : Ticket → Bool
  withdrawalOnly : Bool
  safeMode : Bool
  backlog : Nat
  cap : Nat
  oracle : Fin n
  stale : Nat
  feed : Fin p → Option (Feed n)

structure State (n m p : Nat) where
  cash : Factory n m p
  slot : Nat
  next : Nat
  rounds : Fin m → Round

def State.ledger (s : State n m p) := s.cash.ledger

inductive Route
  | buyOutperformance | buyShout | close | outperformance | shout | fund | expired
  | sync | withdraw | surplus
  deriving DecidableEq

def Route.name : Route → String
  | .buyOutperformance => "options.factory.buy_outperformance"
  | .buyShout => "options.factory.buy_shout"
  | .close => "options.factory.close_series"
  | .outperformance => "options.factory.exercise_outperformance_position"
  | .shout => "options.factory.exercise_shout_position"
  | .fund => "options.factory.fund_series_collateral"
  | .expired => "options.factory.settle_expired_position"
  | .sync => "options.factory.sync_series"
  | .withdraw => "options.factory.withdraw_series_collateral"
  | .surplus => "options.factory.withdraw_surplus"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name,match r with
    | .buyOutperformance | .buyShout => [⟨"series_id",.integer⟩,⟨"notional",.quantity⟩]
    | .close => [⟨"series_id",.integer⟩]
    | .outperformance | .shout | .expired => [⟨"position_id",.integer⟩]
    | .fund | .withdraw => [⟨"series_id",.integer⟩,⟨"amount",.quantity⟩]
    | .sync => [⟨"series_id",.integer⟩,⟨"option_kind",.integer⟩,⟨"max_notional",.quantity⟩,
        ⟨"premium_bps",.integer⟩,⟨"collateral_multiplier_bps",.integer⟩,⟨"expiry_slot",.integer⟩,
        ⟨"strike_bps",.integer⟩]
    | .surplus => [⟨"recipient",.account⟩,⟨"amount",.quantity⟩]⟩

def routes : List Route := [.buyOutperformance,.buyShout,.close,.outperformance,.shout,
  .fund,.expired,.sync,.withdraw,.surplus]

def route (name : String) := routes.find? fun r => decide (r.name = name)

def boundary (name : String) : Bool :=
  [Route.close,.outperformance,.shout,.expired,.sync].any fun r => r.name == name

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage : (AssetSignatures.all.filter fun s => s.root.startsWith "options.") =
    routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

structure Reset where
  kind : Nat
  maximum : Nat
  rate : Nat
  multiplier : Nat
  expiry : Nat
  strike : Nat

inductive Action (n m p : Nat) where
  | buy (series : Fin m) (kind amount : Nat)
  | exercise (key : Fin p) (path : OptionsExercise.Projection.Route)
  | fund (series : Fin m) (amount : Nat)
  | withdraw (series : Fin m) (amount : Nat)
  | surplus (recipient : Fin n) (amount : Nat)
  | close (series : Fin m)
  | sync (series : Fin m) (input : Reset)

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def number (t : Ticket) (field : String) := (t.args.lookup field).bind CoverPosted.natural
def index (c : Manager n m p) (t : Ticket) :=
  ((t.args.lookup "series_id").bind AssetNumber.integer).bind c.series
def key (c : Manager n m p) (t : Ticket) := (number t "position_id").bind c.position
def account (ρ : Resolution n) (t : Ticket) := (t.args.lookup "recipient").bind ρ.account

def read (c : Manager n m p) (ρ : Resolution n) (t : Ticket) : Route → Option (Action n m p)
  | .buyOutperformance => do return .buy (← index c t) 2 (← quantity t "notional")
  | .buyShout => do return .buy (← index c t) 1 (← quantity t "notional")
  | .close => do return .close (← index c t)
  | .outperformance => do return .exercise (← key c t) .outperformance
  | .shout => do return .exercise (← key c t) .shout
  | .fund => do return .fund (← index c t) (← quantity t "amount")
  | .expired => do return .exercise (← key c t) .expired
  | .sync => do
    let j ← index c t
    let kind ← number t "option_kind"
    let maximum ← quantity t "max_notional"
    let rate ← number t "premium_bps"
    let multiplier ← number t "collateral_multiplier_bps"
    let expiry ← number t "expiry_slot"
    let strike ← number t "strike_bps"
    return .sync j ⟨kind,maximum,rate,multiplier,expiry,strike⟩
  | .withdraw => do return .withdraw (← index c t) (← quantity t "amount")
  | .surplus => do return .surplus (← account ρ t) (← quantity t "amount")

def SeriesId (c : Manager n m p) (t : Ticket) (j : Fin m) :=
  t.args.lookup "series_id" = some (c.seriesId j).repr ∧ c.series (c.seriesId j) = some j
def PositionId (c : Manager n m p) (t : Ticket) (k : Fin p) :=
  t.args.lookup "position_id" = some (c.positionId k : Int).repr ∧
    c.position (c.positionId k) = some k

def Fields (c : Manager n m p) (ρ : Resolution n) (t : Ticket) : Route → Action n m p → Prop
  | .buyShout,.buy j 1 q | .buyOutperformance,.buy j 2 q =>
    SeriesId c t j ∧ t.args.lookup "notional" = some (AssetNumber.magnitude q)
  | .fund,.fund j q | .withdraw,.withdraw j q =>
    SeriesId c t j ∧ t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .outperformance,.exercise k .outperformance | .shout,.exercise k .shout
  | .expired,.exercise k .expired => PositionId c t k
  | .close,.close j => SeriesId c t j
  | .surplus,.surplus dst q =>
    (t.args.lookup "recipient").bind ρ.account = some dst ∧
    t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .sync,.sync j u => SeriesId c t j ∧
    t.args.lookup "option_kind" = some (u.kind : Int).repr ∧
    t.args.lookup "max_notional" = some (AssetNumber.magnitude u.maximum) ∧
    t.args.lookup "premium_bps" = some (u.rate : Int).repr ∧
    t.args.lookup "collateral_multiplier_bps" = some (u.multiplier : Int).repr ∧
    t.args.lookup "expiry_slot" = some (u.expiry : Int).repr ∧
    t.args.lookup "strike_bps" = some (u.strike : Int).repr
  | _,_ => False

variable {d : Policy n} {c : Manager n m p} {s v start z : State n m p}
  {t : Ticket} {r : Route} {i : Action n m p} {ρ : Resolution n} {field : String}
  {j : Fin m} {k : Fin p} {actor dst : Fin n} {x : MultiSigner.Call n} {a : Approval n}
  {q kind : Nat} {u : Reset} {path : OptionsExercise.Projection.Route}

private theorem qty (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,raw⟩ := AssetNumber.quantity_exact parse
  rwa [raw]

private theorem num (ok : number t field = some q) :
    t.args.lookup field = some (q : Int).repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp (CoverPosted.natural_exact.mp parse)).2]

theorem series_id (ok : index c t = some j) : SeriesId c t j := by
  obtain ⟨id,parse,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,seen,raw⟩ := Option.bind_eq_some_iff.mp parse
  unfold SeriesId
  rw [c.seriesInverse _ _ h]
  exact ⟨by rwa [(AssetNumber.integer_exact.mp raw).2],h⟩

theorem position_id (ok : key c t = some k) : PositionId c t k := by
  obtain ⟨id,parse,h⟩ := Option.bind_eq_some_iff.mp ok
  unfold PositionId
  rw [c.positionInverse _ _ h]
  exact ⟨num parse,h⟩

theorem fields (ok : read c ρ t r = some i) : Fields c ρ t r i := by
  cases r <;> obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
  case close => cases rest; exact series_id one
  case outperformance => cases rest; exact position_id one
  case shout => cases rest; exact position_id one
  case expired => cases rest; exact position_id one
  all_goals obtain ⟨_,two,rest⟩ := Option.bind_eq_some_iff.mp rest
  case surplus => cases rest; exact ⟨one,qty two⟩
  case sync =>
    obtain ⟨_,three,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,four,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,five,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,six,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,seven,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨series_id one,num two,qty three,num four,num five,num six,num seven⟩
  all_goals cases rest; exact ⟨series_id one,qty two⟩

def entry (c : Manager n m p) (s : State n m p) (t : Ticket) : OptionsPurchase.Projection.Context :=
  ⟨c.assetOps t,true,c.withdrawalOnly,c.safeMode,c.backlog,c.cap,c.now t,s.next⟩

def context (c : Manager n m p) (t : Ticket) (actor : Fin n) : OptionsExercise.Projection.Context n :=
  ⟨actor,c.oracle,false,c.assetOps t,c.now t,c.stale⟩

def grant (c : Manager n m p) (t : Ticket) : Route → Bool
  | .sync => c.admin t
  | _ => c.assetOps t

def Valid (c : Manager n m p) (w : Round) : Prop :=
  OptionsPurchase.Valid w.series ∧ w.series.tick = 10 ^ (28 - c.scale.val) ∧
    (w.series.kind = 1 ∨ w.series.kind = 2) ∧ 0 < w.series.maximum ∧ 0 < w.strike

instance (c : Manager n m p) (w : Round) : Decidable (Valid c w) := by
  unfold Valid OptionsPurchase.Valid
  infer_instance

def Enabled (c : Manager n m p) (s : State n m p) (t : Ticket) (j : Fin m) :=
  c.withdrawalOnly = false ∧ c.safeMode = false ∧ c.backlog ≤ c.cap ∧
    (s.rounds j).series.status = 1 ∧ c.now t < (s.rounds j).series.expiry

instance (c : Manager n m p) (s : State n m p) (t : Ticket) (j : Fin m) :
    Decidable (Enabled c s t j) := by unfold Enabled; infer_instance

def Sync (now : Nat) (u : Reset) :=
  (u.kind = 1 ∨ u.kind = 2) ∧ 0 < u.maximum ∧ 0 < u.rate ∧ u.rate ≤ 10000 ∧
    10000 ≤ u.multiplier ∧ now < u.expiry ∧ 0 < u.strike

instance (now : Nat) (u : Reset) : Decidable (Sync now u) := by unfold Sync; infer_instance

/-- The opening mark belongs to this ticket. Its final packet, if any,
    must agree with the one shared by every ticket of this round. -/
def Current (c : Manager n m p) (w : Round) (f : Feed n) :=
  f.atSlot ≤ c.opening ∧ f.terms = w.terms ∧ f.previous = w.previous ∧
  f.row.status = w.series.status ∧ f.row.seriesSlot = w.oracleSlot ∧ f.row.result = w.result

instance (c : Manager n m p) (w : Round) (f : Feed n) : Decidable (Current c w f) := by
  unfold Current
  infer_instance

def quoted (w : Round) (pos : OptionsCustody.Projection.Ticket n m) (f : Feed n) (msg : Packet) :=
  price w.terms pos.notional f.row.floor msg.data

/-- Match the reference price after the funded cap with the actual
    checked payout calculation for either product. An arithmetic failure rejects. -/
inductive Selected (c : Manager n m p) (s : State n m p) (t : Ticket) (actor : Fin n) :
    Action n m p → Call (n := n) m p → Prop where
  | fund {j : Fin m} {q : Nat} (ok : Enabled c s t j) : Selected c s t actor (.fund j q) (.fund j q)
  | withdraw {j : Fin m} {q : Nat} : Selected c s t actor (.withdraw j q) (.withdraw j q)
  | surplus {dst : Fin n} {q : Nat} : Selected c s t actor (.surplus dst q) (.surplus dst q)
  | close {j : Fin m} (live : (s.rounds j).series.status ≠ 0)
      (expired : (s.rounds j).series.expiry ≤ c.now t) :
      Selected c s t actor (.close j) (.refund j false)
  | sync {j : Fin m} {u : Reset} (live : (s.rounds j).series.status ≠ 0) (valid : Sync (c.now t) u) :
      Selected c s t actor (.sync j u) (.refund j true)
  | buy {j : Fin m} {k : Fin p} {kind q : Nat} (found : c.position s.next = some k) (fresh : c.feed k = none)
      (valid : Valid c (s.rounds j))
      (allowed : OptionsPurchase.Projection.allowed (entry c s t) (s.rounds j).series kind
        (s.cash.book.seats j).notional q = true) :
      Selected c s t actor (.buy j kind q) (.buy j k q (premium (s.rounds j).series q)
        (collateral (s.rounds j).series q))
  | exercise {k : Fin p} {path : OptionsExercise.Projection.Route}
      {pos : OptionsCustody.Projection.Ticket n m} {f : Feed n} {msg : Packet} {amount : Nat}
      (seen : s.cash.book.positions k = some pos) (oracle : c.feed k = some f)
      (valid : Valid c (s.rounds pos.series)) (agrees : Current c (s.rounds pos.series) f)
      (funded : pos.locked = collateral (s.rounds pos.series).series pos.notional)
      (selected : select (s.rounds pos.series).terms (context c t actor) f.row pos path = some msg)
      (checked : OptionsSettlement.Projection.desired (s.rounds pos.series).terms pos f.row.floor
        msg.data = some amount)
      (same : min amount pos.locked = min (quoted (s.rounds pos.series) pos f msg) pos.locked) :
      Selected c s t actor (.exercise k path) (.close k (quoted (s.rounds pos.series) pos f msg))

def plan (c : Manager n m p) (s : State n m p) (t : Ticket) (actor : Fin n) :
    (i : Action n m p) → Option {y : Call (n := n) m p // Selected c s t actor i y}
  | .fund j _ =>
    if ok : Enabled c s t j then some ⟨_,.fund ok⟩ else none
  | .withdraw .. => some ⟨_,.withdraw⟩
  | .surplus .. => some ⟨_,.surplus⟩
  | .close j =>
    if ok : (s.rounds j).series.status ≠ 0 ∧ (s.rounds j).series.expiry ≤ c.now t then
      some ⟨_,.close ok.1 ok.2⟩ else none
  | .sync j u =>
    if ok : (s.rounds j).series.status ≠ 0 ∧ Sync (c.now t) u then
      some ⟨_,.sync ok.1 ok.2⟩ else none
  | .buy j kind q => do
    let ⟨k,found⟩ ← (c.position s.next).attach
    if ok : (c.feed k).isNone ∧ Valid c (s.rounds j) ∧
        OptionsPurchase.Projection.allowed (entry c s t) (s.rounds j).series kind
          (s.cash.book.seats j).notional q = true then
      return ⟨_,.buy found (Option.isNone_iff_eq_none.mp ok.1) ok.2.1 ok.2.2⟩
    else none
  | .exercise k path => do
    let ⟨pos,seen⟩ ← (s.cash.book.positions k).attach
    let ⟨f,oracle⟩ ← (c.feed k).attach
    let w := s.rounds pos.series
    let ⟨msg,selected⟩ ← (select w.terms (context c t actor) f.row pos path).attach
    let ⟨amount,checked⟩ ← (OptionsSettlement.Projection.desired w.terms pos f.row.floor msg.data).attach
    if ok : Valid c w ∧ Current c w f ∧ pos.locked = collateral w.series pos.notional ∧
        min amount pos.locked = min (quoted w pos f msg) pos.locked then
      return ⟨_,.exercise seen oracle ok.1 ok.2.1 ok.2.2.1 selected checked ok.2.2.2⟩
    else none

def reset (w : Round) (u : Reset) : Round :=
  ⟨⟨u.kind,1,u.expiry,u.maximum,u.rate,u.multiplier,w.series.tick,w.series.guard,
     update w.series.guard w.series.active 0⟩,u.strike,w.oracleSlot,w.oracleSlot,none⟩

def reprice (w : Round) (total : Nat) : Round :=
  { w with series := { w.series with active := update w.series.guard w.series.active (utilisation total w.series.maximum) } }

def idle (w : Round) (slot : Nat) (seat : OptionsCustody.Projection.Seat n) : Round :=
  if seat.notional = 0 ∧ seat.free = 0 ∧ w.series.expiry ≤ slot
  then { w with series := {w.series with status := 0} } else w

def rounds (s : State n m p) (slot : Nat) (f : Factory n m p) :
    Action n m p → Fin m → Round
  | .sync j u => put s.rounds j (reset (s.rounds j) u)
  | .close j | .withdraw j _ => put s.rounds j (idle (s.rounds j) slot (f.book.seats j))
  | .buy j _ q => put s.rounds j (reprice (s.rounds j) ((s.cash.book.seats j).notional + q))
  | .exercise k _ =>
    match s.cash.book.positions k with
    | none => s.rounds
    | some pos =>
      let j := pos.series
      let seat := f.book.seats j
      put s.rounds j (idle (reprice (s.rounds j) seat.notional) slot seat)
  | _ => s.rounds

def write (s : State n m p) (slot : Nat) (f : Factory n m p) (i : Action n m p) :
    State n m p :=
  ⟨f,slot,(match i with | .buy .. => s.next + 1 | _ => s.next),rounds s slot f i⟩

def payment (cfg : Config n) (leg : Leg n m p) : Ledger.Op n :=
  ⟨cfg.asset,if leg.incoming then .transfer leg.account cfg.factory leg.amount
    else .transfer cfg.factory leg.account leg.amount⟩

def step (d : Policy n) (c : Manager n m p) (s : State n m p) (b : Batch n) :
    Option (State n m p) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read c d.resolve a.ticket r
  let choice ← plan c s a.ticket actor i
  let leg ← prepare c.config s.cash actor choice.val
  if a.ticket.address = c.address ∧ grant c a.ticket r = true ∧ s.slot ≤ c.now a.ticket ∧
      0 < leg.amount ∧ leg.account ≠ c.config.factory ∧ b.ops = [payment c.config leg] then
    let l ← Ledger.step (fun _ _ => true) s.ledger (payment c.config leg)
    return write s (c.now a.ticket) ⟨l,leg.next⟩ i
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n m p) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

structure Applied (d : Policy n) (c : Manager n m p) (s : State n m p) (x : MultiSigner.Call n)
    (v : State n m p) (a : Approval n) (r : Route) (actor : Fin n) (i : Action n m p) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : grant c a.ticket r = true
  decoded : read c d.resolve a.ticket r = some i
  fields : Fields c d.resolve a.ticket r i
  clock : s.slot ≤ c.now a.ticket
  selected : ∃ y, Selected c s a.ticket actor i y ∧
    execute c.config x.inv.auth s.cash actor y = some v.cash ∧
    ∃ leg, prepare c.config s.cash actor y = some leg ∧
      0 < leg.amount ∧ leg.account ≠ c.config.factory ∧ x.inv.ops = [payment c.config leg] ∧
      pay c.config x.inv.auth s.ledger leg = some v.ledger
  result : v = write s (c.now a.ticket) v.cash i

theorem applied {out : Ledger.State n} (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨choice,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨leg,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,clock,pos,apart,ops⟩ := guards
    obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    change x.inv.ops = [payment c.config leg] at ops
    rw [ops] at ran
    have same : l = out := SwapPosted.same_run (auth := fun _ _ => true) (by simpa [Ledger.run] using paid) ran
    have actual : Ledger.step x.inv.auth s.ledger (payment c.config leg) = some l := by
      simpa [Ledger.run,← same] using ran
    have move : pay c.config x.inv.auth s.ledger leg = some l := by
      cases h : leg.incoming <;> simpa [pay,Nat.ne_of_gt pos,apart,h,payment] using actual
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    refine ⟨same,a,r,actor,i,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      input,fields input,clock,⟨choice.val,choice.property,?_,leg,prep,pos,apart,ops,move⟩,rfl⟩
    unfold execute
    rw [prep,Option.bind_some]
    exact congrArg (Option.map fun l => (⟨l,leg.next⟩ : Factory n m p)) move
  · contradiction

def Ready (c : Manager n m p) (s : State n m p) :=
  Sound c.config s.cash ∧ c.opening ≤ s.slot

/-- A change in utilisation or writer credit does not change the terms,
    replay floor, or final result governing an existing open position. -/
def Round.agreement (w : Round) := (w.terms,w.previous,w.oracleSlot,w.result)

private theorem repriced (w : Round) (total : Nat) :
    (reprice w total).agreement = w.agreement := rfl

private theorem released (w : Round) (slot : Nat) (seat : OptionsCustody.Projection.Seat n) :
    (idle w slot seat).agreement = w.agreement := by unfold idle; split <;> rfl

theorem fixed_write {call : Call (n := n) m p} {leg : Leg n m p}
    (selected : Selected c s t actor i call) (prepared : prepare c.config s.cash actor call = some leg)
    (result : v = write s (c.now t) v.cash i)
    (active : 0 < (s.cash.book.seats j).notional) :
    (v.rounds j).agreement = (s.rounds j).agreement := by
  rw [result]
  change (rounds s (c.now t) v.cash i j).agreement = _
  cases i with
  | fund | surplus => rfl
  | buy =>
    simp only [rounds,put]
    split
    · subst j; exact repriced _ _
    · rfl
  | close | withdraw =>
    all_goals
      simp only [rounds,put]
      split
      · subst j; exact released _ _ _
      · rfl
  | exercise k =>
    simp only [rounds]
    cases s.cash.book.positions k
    · rfl
    · simp only [put]
      split
      · subst j; rw [released,repriced]
      · rfl
  | sync b u =>
    by_cases same : j = b
    · subst b
      cases selected
      simp only [prepare] at prepared
      split at prepared
      · rename_i guards
        exact False.elim (Nat.ne_of_gt active guards.2.1)
      · contradiction
    · simp [rounds,put,same]

theorem Applied.fixed (app : Applied d c s x v a r actor i)
    (active : 0 < (s.cash.book.seats j).notional) :
    (v.rounds j).agreement = (s.rounds j).agreement := by
  obtain ⟨_,selected,_,_,prepared,_⟩ := app.selected
  exact fixed_write selected prepared app.result active

structure History (c : Manager n m p) (s z : State n m p) : Prop where
  custody : ∃ swept, OptionsCustody.History c.config s.cash z.cash swept
  clock : s.slot ≤ z.slot
  next : s.next ≤ z.next
  fixed : ∀ key pos, s.cash.book.positions key = some pos → pos.closed = false →
    (z.cash.book.positions key = some pos ∧
      (z.rounds pos.series).agreement = (s.rounds pos.series).agreement ∧
      (z.cash.book.seats pos.series).writer = (s.cash.book.seats pos.series).writer) ∨
      OptionsLifecycle.Closed z.cash key

theorem History.refl (c : Manager n m p) (s : State n m p) : History c s s :=
  ⟨⟨0,.start⟩,Nat.le_refl _,Nat.le_refl _,fun _ _ h _ => .inl ⟨h,rfl,rfl⟩⟩

theorem History.record {auth : Ledger.Admit n} {call : Call (n := n) m p}
    (old : History c start s) (prior : Ready c s) (clock : s.slot ≤ c.now t)
    (sel : Selected c s t actor i call) (ok : execute c.config auth s.cash actor call = some v.cash)
    (result : v = write s (c.now t) v.cash i) : History c start v := by
  obtain ⟨q,steps⟩ := old.custody
  obtain ⟨_,prep,_⟩ := OptionsCustody.unpack ok
  obtain ⟨safe,_,terminal,_⟩ := OptionsCustody.preserves prior.1 ok
  refine ⟨⟨q + withdrawn call,.accepted steps auth actor call ok⟩,?_,?_,?_⟩
  · rw [result]
    exact Nat.le_trans old.clock clock
  · apply Nat.le_trans old.next
    rw [result]
    cases i <;> simp [write]
  · intro k pos seen live
    rcases old.fixed k pos seen live with ⟨here,terms,writer⟩ | ⟨done,found,closed⟩
    · rcases OptionsLifecycle.occupied here ok with kept | closed
      · have positive := OptionsLifecycle.open_balance prior.1.exact here live
        have active := OptionsLifecycle.open_balance safe.exact kept live
        obtain ⟨w,seat⟩ := Option.isSome_iff_exists.mp (prior.1.exact.writer pos.series (.inr positive))
        exact .inl ⟨kept,(fixed_write sel prep result positive).trans terms,
          (OptionsCustody.continuing_writer seat ok active).trans (seat.symm.trans writer)⟩
      · exact .inr closed
    · exact .inr ⟨done,terminal _ _ found closed,closed⟩

theorem History.extend (old : History c start s) (app : Applied d c s x v a r actor i)
    (prior : Ready c s) : History c start v := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  exact old.record prior app.clock selected ok app.result

theorem History.accounting (hist : History c start s) (safe : Ready c start) :
    Sound c.config s.cash ∧ s.ledger.supply = start.ledger.supply ∧
    OptionsCustody.Terminal start.cash.book s.cash.book ∧
    ∃ swept, OptionsCustody.History c.config start.cash s.cash swept ∧
      excess c.config s.cash + swept = excess c.config start.cash := by
  obtain ⟨q,steps⟩ := hist.custody
  obtain ⟨backed,supply,permanent,paid⟩ := OptionsCustody.accounting safe.1 steps
  exact ⟨backed,supply,permanent,q,steps,paid⟩

theorem Applied.preserved (app : Applied d c s x v a r actor i) (initial : Ready c s) :
    Ready c v := by
  obtain ⟨_,_,ok,_⟩ := app.selected
  exact ⟨(OptionsCustody.preserves initial.1 ok).1,by rw [app.result]; exact Nat.le_trans initial.2 app.clock⟩

theorem Applied.flow (app : Applied d c s x v a r actor i) (initial : Ready c s) :
    ∃ y leg, Selected c s a.ticket actor i y ∧ prepare c.config s.cash actor y = some leg ∧
      0 < leg.amount ∧ leg.account ≠ c.config.factory ∧ x.inv.ops = [payment c.config leg] ∧
      OptionsCustody.Flow c.config s.ledger v.ledger leg ∧
      excess c.config v.cash + withdrawn y = excess c.config s.cash := by
  obtain ⟨y,mode,ok,leg,prep,pos,apart,ops,paid⟩ := app.selected
  exact ⟨y,leg,mode,prep,pos,apart,ops,OptionsCustody.transfer initial.1.ledger paid,
    (OptionsCustody.preserves initial.1 ok).2.2.2⟩

structure At (c : Manager n m p) (start s : State n m p) (l : Ledger.State n) : Prop where
  ready : Ready c s
  history : History c start s
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n m p) (start : State n m p)
    (s v : State n m p) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨same,_,_,_,_,app⟩ := applied ran ok
  exact ⟨app.preserved prior.ready,prior.history.extend app prior.ready,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure Checked (d : Policy n) (c : Manager n m p) (start : State n m p)
    (xs : List (Step pop n)) (z : State n m p) : Prop where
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
  have keep := fun {ys : List (Step pop n)} {w : State n m p}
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

theorem Applied.funding (app : Applied d c s x v a r actor (.fund j q)) :
    Enabled c s a.ticket j ∧ (s.cash.book.seats j).writer.getD actor = actor ∧
    (v.cash.book.seats j).writer = some actor ∧
    (v.cash.book.seats j).free = (s.cash.book.seats j).free + q ∧ 0 < q ∧ actor ≠ c.config.factory ∧
    Ledger.step x.inv.auth s.ledger ⟨c.config.asset,.transfer actor c.config.factory q⟩ =
      some v.ledger := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  cases selected with
  | fund enabled => exact ⟨enabled,OptionsCustody.funded ok⟩

theorem Applied.withdrawal (app : Applied d c s x v a r actor (.withdraw j q)) :
    (s.cash.book.seats j).writer = some actor ∧ actor ≠ c.config.factory ∧
    (v.cash.book.seats j).free + q = (s.cash.book.seats j).free ∧
    v.cash.book.reserved = s.cash.book.reserved ∧
    Ledger.step x.inv.auth s.ledger ⟨c.config.asset,.transfer c.config.factory actor q⟩ =
      some v.ledger := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  cases selected
  exact OptionsCustody.withdrawal ok

theorem Applied.surplus (app : Applied d c s x v a r actor (.surplus dst q)) :
    actor = c.config.owner ∧ dst ≠ c.config.factory ∧ 0 < q ∧ q ≤ excess c.config s.cash ∧
    v.cash.book = s.cash.book ∧
    Ledger.step x.inv.auth s.ledger ⟨c.config.asset,.transfer c.config.factory dst q⟩ =
      some v.ledger := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  cases selected
  exact OptionsCustody.surplus ok

def Refunded (c : Manager n m p) (s v : State n m p) (x : MultiSigner.Call n) (j : Fin m) :=
  ∃ writer, (s.cash.book.seats j).writer = some writer ∧
    0 < (s.cash.book.seats j).free ∧ (s.cash.book.seats j).notional = 0 ∧
    (v.cash.book.seats j).writer = none ∧ (v.cash.book.seats j).free = 0 ∧
    writer ≠ c.config.factory ∧
    x.inv.ops = [⟨c.config.asset,.transfer c.config.factory writer (s.cash.book.seats j).free⟩] ∧
    Ledger.step x.inv.auth s.ledger ⟨c.config.asset,.transfer c.config.factory writer
      (s.cash.book.seats j).free⟩ = some v.ledger

private theorem refund {leg : Leg n m p} {sync : Bool}
    (ok : execute c.config x.inv.auth s.cash actor (.refund j sync) = some v.cash)
    (prep : prepare c.config s.cash actor (.refund j sync) = some leg)
    (positive : 0 < leg.amount) (ops : x.inv.ops = [payment c.config leg]) :
    Refunded c s v x j ∧ (sync → actor = c.config.owner) ∧ (v.cash.book.seats j).notional = 0 := by
  obtain ⟨_,prepared,_,book⟩ := OptionsCustody.unpack ok
  have eq := Option.some.inj (prepared.symm.trans prep)
  subst leg
  simp only [prepare] at prepared
  split at prepared
  · cases prepared
    obtain ⟨w,writer,owner,none,vacant,empty,away,paid⟩ := OptionsCustody.refund ok positive
    refine ⟨⟨w,writer,positive,none,vacant,empty,away,?_,paid⟩,owner,?_⟩
    · simpa [payment,writer] using ops
    · simp only [book,put,ite_true,none]
  · contradiction

theorem Applied.synced (app : Applied d c s x v a r actor (.sync j u)) :
    actor = c.config.owner ∧ c.admin a.ticket = true ∧ Sync (c.now a.ticket) u ∧
    Refunded c s v x j ∧ (v.rounds j) = reset (s.rounds j) u ∧
    (v.rounds j).previous = (s.rounds j).oracleSlot ∧ (v.rounds j).result = none := by
  obtain ⟨_,selected,ok,_,prepared,positive,_,ops,_⟩ := app.selected
  cases selected with
  | sync _ valid =>
    obtain ⟨paid,owner,_⟩ := refund (c := c) (s := s) (v := v) ok prepared positive ops
    have shape : r = .sync := by
      have h := app.fields
      cases r <;> first | rfl | contradiction
    have replaced : v.rounds j = reset (s.rounds j) u := by rw [app.result]; simp [write,rounds,put]
    exact ⟨owner rfl,by subst r; exact app.granted,valid,paid,replaced,
      by rw [replaced]; rfl,by rw [replaced]; rfl⟩

theorem Applied.closed (app : Applied d c s x v a r actor (.close j)) :
    (s.rounds j).series.status ≠ 0 ∧ (s.rounds j).series.expiry ≤ c.now a.ticket ∧
    Refunded c s v x j ∧ (v.rounds j).series.status = 0 := by
  obtain ⟨_,selected,ok,_,prepared,positive,_,ops,_⟩ := app.selected
  cases selected with
  | close live expired =>
    obtain ⟨paid,_,none⟩ := refund (c := c) (s := s) (v := v) ok prepared positive ops
    refine ⟨live,expired,paid,?_⟩
    obtain ⟨_,_,_,_,_,empty,_⟩ := paid
    rw [app.result]
    simp [write,rounds,put,idle,none,empty,expired]

theorem Applied.purchased (app : Applied d c s x v a r actor (.buy j kind q)) :
    let w := (s.rounds j).series
    ∃ k, c.position s.next = some k ∧ c.positionId k = s.next ∧ c.feed k = none ∧
      s.cash.book.positions k = none ∧ v.next = s.next + 1 ∧
      Valid c (s.rounds j) ∧
      OptionsPurchase.Projection.purchase c.config x.inv.auth s.cash actor j k (OptionsPosted.entry c s a.ticket)
        w kind q = some (v.cash,(v.rounds j).series.active) ∧
      0 < premium w q ∧ q ≤ collateral w q ∧
      v.cash.book.positions k = some ⟨actor,j,q,collateral w q,premium w q,0,false⟩ ∧
      (v.cash.book.seats j).free + collateral w q = (s.cash.book.seats j).free + premium w q ∧
      v.cash.book.reserved = s.cash.book.reserved + collateral w q ∧
      Ledger.step x.inv.auth s.ledger ⟨c.config.asset,.transfer actor c.config.factory (premium w q)⟩ =
        some v.ledger := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  cases selected with
  | buy found fresh valid allowed =>
    obtain ⟨empty,_,lock,paid,_,pos,free,reserve,move⟩ := OptionsCustody.purchased ok
    refine ⟨_,found,c.positionInverse _ _ found,fresh,empty,by rw [app.result]; rfl,
      valid,OptionsPurchase.purchase_iff.mpr ⟨allowed,ok,?_⟩,paid,lock,pos,free,reserve,move⟩
    rw [app.result]
    simp [write,rounds,put,reprice]

theorem Applied.settlement (app : Applied d c s x v a r actor (.exercise k path))
    (safe : Ready c s) :
    ∃ pos f msg, s.cash.book.positions k = some pos ∧ c.feed k = some f ∧
      let w := s.rounds pos.series
      let ctx := context c a.ticket actor
      let payout := min (price w.terms pos.notional (OptionsExercise.highest f.log) msg.data) pos.locked
      Valid c w ∧ Current c w f ∧ pos.locked = collateral w.series pos.notional ∧
      OptionsExercise.History w.terms w.previous ctx.now f.log f.row ∧
      OptionsExercise.Rights w.terms ctx f.row pos path msg ∧
      OptionsExercise.Published w.terms w.previous ctx.now f.log msg ∧
      OptionsSettlement.Projection.settle c.config x.inv.auth s.cash k w.terms ctx f.row path =
        some v.cash ∧
      0 < payout ∧ x.inv.ops = [⟨c.config.asset,.transfer c.config.factory pos.buyer payout⟩] ∧
      v.cash.book.positions k = some {pos with closed := true, paid := payout, locked := 0} ∧
      (v.cash.book.seats pos.series).free + payout = (s.cash.book.seats pos.series).free + pos.locked ∧
      v.cash.book.reserved + pos.locked = s.cash.book.reserved ∧
      v.cash.book.settled = s.cash.book.settled + payout ∧
      Ledger.step x.inv.auth s.ledger ⟨c.config.asset,.transfer c.config.factory pos.buyer payout⟩ =
        some v.ledger := by
  obtain ⟨_,selected,ok,leg,prep,posAmt,_,ops,paid⟩ := app.selected
  cases selected with
  | exercise seen oracle valid agrees funded quote checked same =>
    rename_i pos f msg amount
    let w := s.rounds pos.series
    let ctx := context c a.ticket actor
    have hist : OptionsExercise.History w.terms w.previous ctx.now f.log f.row := by
      rw [← agrees.2.1,← agrees.2.2.1]
      exact .later f.evidence (Nat.le_trans agrees.1 (Nat.le_trans safe.2 app.clock))
    obtain ⟨rights,published⟩ := OptionsExercise.authorized hist quote
    have exactPrice : OptionsSettlement.Projection.settle c.config x.inv.auth s.cash k w.terms
        ctx f.row path = some v.cash := by
      unfold OptionsSettlement.Projection.settle
      simp only [seen,Option.bind_some,quote,checked,ctx,w]
      rw [← OptionsSettlement.capped_close seen amount,same,OptionsSettlement.capped_close seen]
      exact ok
    obtain ⟨_,found,_,closed,free,lock,total,_⟩ := OptionsCustody.payout ok
    rw [seen] at found
    cases found
    refine ⟨pos,f,msg,seen,oracle,valid,agrees,funded,hist,rights,published,exactPrice,?_⟩
    rw [← (OptionsExercise.evidence hist).peak]
    simp only [prepare,seen,Option.bind_some] at prep
    split at prep
    · cases prep
      refine ⟨posAmt,ops,closed,free,lock,total,?_⟩
      simp only [pay, Nat.ne_of_gt posAmt,ite_false,Bool.false_eq_true] at paid
      split at paid
      · contradiction
      · exact paid
    · contradiction

theorem Applied.no_repeat (app : Applied d c s x v a r actor (.exercise k path))
    (safe : Ready c s) (later : History c v z)
    (auth : Ledger.Admit n) (who : Fin n) (desired : Nat) :
    execute c.config auth z.cash who (.close k desired) = none := by
  obtain ⟨_,selected,ok,_⟩ := app.selected
  obtain ⟨_,calls⟩ := later.custody
  cases selected
  exact OptionsCustody.no_replay safe.1 ok calls who auth desired

theorem Applied.no_replay {other : Policy n} {y : MultiSigner.Call n} {after : State n m p}
    {approval : Approval n} {route : Route} {who : Fin n} {next : OptionsExercise.Projection.Route}
    (app : Applied d c s x v a r actor (.exercise k path))
    (safe : Ready c s) (later : History c v z) :
    ¬ Applied other c z y after approval route who (.exercise k next) := by
  intro again
  obtain ⟨_,selected,ok,_⟩ := again.selected
  cases selected
  rw [app.no_repeat safe later] at ok
  contradiction

/-- There was no new publication in the interval, so the fresh key
    cannot inherit an earlier ticket's mark or a previous round's result. -/
theorem Applied.fresh {other : Policy n} {y : MultiSigner.Call n} {after : State n m p}
    {approval : Approval n} {route : Route} {who : Fin n} {next : OptionsExercise.Projection.Route}
    (app : Applied d c s x v a r actor (.buy j kind q)) (issued : c.position s.next = some k) :
    ¬ Applied other c z y after approval route who (.exercise k next) := by
  obtain ⟨_,found,_,blank,_⟩ := app.purchased
  rw [issued] at found
  cases found
  intro again
  obtain ⟨_,selected,_⟩ := again.selected
  cases selected with
  | exercise _ oracle => rw [blank] at oracle; contradiction

end SoraSwap.OptionsPosted
