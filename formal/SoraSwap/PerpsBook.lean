/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.PositionMargin
import SoraSwap.LiquidationPass

/-!
A payment interval at one registered market. The finite list includes all
positions of the market, including closed receipts and any fresh IDs that
the interval will allocate. The host supplies an accurate initial book,
current positive prices, automation and pending risk terms, trusted heights
and grants. Price publications, changes of controls and activity on other
markets require a new interval. The projection carries the funding index,
next position ID, liquidation table and the cash-relevant fields; it omits
nonfinancial counters and display-only fields. Whole-unit internal arithmetic
is assumed representable. The ledger uses the canonical scale of 28.
-/
namespace SoraSwap.PerpsPosted
open AssetIntent (Ticket)
open ActivePositions (Dense Live)
open ActivePositions.Projection (Table scan pass)
open PerpsFunding (Position Accrual Exit send)
open PerpsFunding.Projection (pending settle pnl release claim)
open PositionMargin (Adjustment)
open PositionMargin.Projection (change entryPrice payments topUp)
open LiquidationPass (Terms Funds Receipt Plan Separate Covered)
open LiquidationPass.Projection (journal selected action)

variable {n : Nat}

structure Rates where
  leverage : Nat
  maintenance : Nat
  fee : Nat
  funding : Nat
  interval : Nat

structure Manager (n : Nat) where
  address : String
  asset : Ledger.Asset
  vault : Fin n
  owner : Fin n
  runner : Fin n
  market : Nat
  nextMarket : Nat
  keys : List Nat
  otherMargin : Nat
  otherFunding : Nat
  otherOwed : Nat
  now : Ticket → Nat
  assetOps : Ticket → Bool
  mark : Nat
  reference : Nat
  attestation : Nat
  oracleSlot : Nat
  stale : Nat
  current : Rates
  changes : Rates
  due : Nat
  active : Bool
  guarded : Bool
  withdrawalOnly : Bool
  safeMode : Bool
  cap : Nat
  clamp : Nat
  backlog : Nat
  backlogCap : Nat
  backlogLimit : Nat
  stressLimit : Nat
  enabled : Bool
  cadence : Nat
  limit : Nat

structure Row (n : Nat) where
  owner : Fin n
  status : Nat
  queued : Nat
  position : Position

structure Book (n : Nat) where
  funds : Funds
  table : Table
  rows : Nat → Row n
  next : Nat
  index : Int
  fundingSlot : Nat
  cursor : Nat
  nextTick : Nat

structure State (n : Nat) where
  ledger : Ledger.State n
  slot : Nat
  book : Book n

inductive Action (n : Nat) where
  | add (id amount : Nat)
  | claim (id : Nat)
  | close (id : Nat)
  | fund (amount : Nat)
  | modify (id : Nat) (size margin : Int) (leverage : Nat)
  | tick
  | enter (market : Nat) (size : Int) (margin leverage : Nat)
  | remove (id amount : Nat)
  | liquidate (market limit : Nat)
  | surplus (recipient : Fin n) (amount : Nat)

def rates (c : Manager n) (now : Nat) :=
  if 0 < c.due ∧ c.due ≤ now then c.changes else c.current

def leverage (c : Manager n) (now request : Nat) :=
  if request = 0 then (rates c now).leverage else request

def fresh (c : Manager n) (now : Nat) :=
  0 < c.mark ∧ 0 < c.reference ∧ 0 < c.attestation ∧
    c.oracleSlot ≤ now ∧ now - c.oracleSlot ≤ c.stale

instance (c : Manager n) (now : Nat) : Decidable (fresh c now) := by unfold fresh; infer_instance

def risk (c : Manager n) := c.withdrawalOnly = false ∧ c.safeMode = false

instance (c : Manager n) : Decidable (risk c) := by unfold risk; infer_instance

def queued (c : Manager n) (b : Book n) := (c.keys.filter fun k => (b.rows k).status == 3).length

def accepts (c : Manager n) (b : Book n) (interest : Nat) :=
  c.active = true ∧ c.guarded = false ∧
    (c.backlogCap = 0 ∨ c.backlog ≤ c.backlogCap) ∧
    (c.backlogLimit = 0 ∨ queued c b ≤ c.backlogLimit) ∧
    (c.stressLimit = 0 ∨ queued c b ≤ c.stressLimit) ∧
    (c.clamp = 0 ∨ (interest * 10000 + c.cap - 1) / c.cap ≤ c.clamp) ∧ interest ≤ c.cap

instance (c : Manager n) (b : Book n) (q : Nat) : Decidable (accepts c b q) := by
  unfold accepts; infer_instance

def Row.manageable (r : Row n) := r.status = 1 ∨ r.status = 3
def Row.terminal (r : Row n) := r.status = 2 ∨ r.status = 4

instance (r : Row n) : Decidable r.manageable := by unfold Row.manageable; infer_instance
instance (r : Row n) : Decidable r.terminal := by unfold Row.terminal; infer_instance

def sum (c : Manager n) (b : Book n) (f : Position → Nat) :=
  (c.keys.map fun k => f (b.rows k).position).sum

/-- The selected market's table and aggregates are checked against all
    its IDs. The remainder of every shared balance stays fixed. -/
def Exact (c : Manager n) (b : Book n) :=
  c.keys.Nodup ∧ 0 < c.market ∧ c.market < c.nextMarket ∧ 0 < c.cap ∧ 0 < b.next ∧
    Reserves.Backed b.funds.pool ∧
    b.funds.pool.reserved = c.otherMargin + sum c b Position.margin ∧
    b.funds.pool.earmarked = c.otherFunding + b.funds.pool.selected ∧
    b.funds.interest = sum c b (fun x => x.size.natAbs) ∧
    b.funds.owed = sum c b Position.owed ∧
    b.funds.totalOwed = c.otherOwed + b.funds.owed ∧
    (∀ i ∈ List.range b.table.count, b.table.slot i ∈ c.keys) ∧
    ∀ k ∈ c.keys,
      let row := b.rows k
      (row.status ≠ 0 → 0 < k ∧ k < b.next ∧ row.owner ≠ c.vault) ∧
      (row.manageable ↔ b.table.index k ≠ -1) ∧
      (if row.manageable then row.position.size ≠ 0 ∧ 0 < row.position.entry
       else (row.terminal ∨ (row.status = 0 ∧ row.position.owed = 0)) ∧
         row.position.margin = 0 ∧ row.position.size = 0)

instance (c : Manager n) (b : Book n) : Decidable (Exact c b) := by
  unfold Exact Reserves.Backed
  infer_instance

def Ready (c : Manager n) (s : State n) :=
  Ledger.Backed s.ledger ∧ Dense s.book.table ∧ Exact c s.book ∧
    s.ledger.balance c.asset c.vault = s.book.funds.pool.cash * 10 ^ 28

def Book.put (b : Book n) (id : Nat) (r : Row n) : Book n :=
  {b with rows := fun k => if k = id then r else b.rows k}

def revised (s : Funds) (pool : Reserves.Pool) (prior next : Nat) :=
  {s with pool, owed := s.owed - prior + next, totalOwed := s.totalOwed - prior + next}

def introduced (b : Book n) (actor : Fin n) (pool : Reserves.Pool) (p : Position) (t : Table) :=
  { b.put b.next ⟨actor,1,0,p⟩ with
    funds := {b.funds with pool, interest := b.funds.interest + p.size.natAbs}
    next := b.next + 1
    table := t }

/-- A top-up that still cannot cover the funding charge leaves the old
    index and receipt in force, exactly as a failed funding settlement. -/
def raised (b : Book n) (id q : Nat) :=
  let r := b.rows id
  let p := r.position
  let y := topUp b.funds.pool p b.index q
  let next := if (p.margin : Int) + q + pending p b.index < 0 then {p with margin := p.margin + q}
    else {p with margin := y.margin, owed := y.pending.toNat, settledIndex := b.index}
  {b.put id {r with position := next} with funds := revised b.funds y.pool p.owed next.owed}

def adjusted (b : Book n) (id : Nat) (size : Int) (entry : Nat) (u : Adjustment) :=
  let r := b.rows id
  let p := r.position
  let accrual := settle b.funds.pool p.margin (pending p b.index)
  let next : Position := ⟨size,entry,b.index,u.margin,accrual.pending.toNat⟩
  {b.put id {r with position := next} with
    funds := {revised b.funds u.pool p.owed next.owed with
      interest := b.funds.interest - p.size.natAbs + size.natAbs}}

def retirement (r : Row n) (status owed : Nat) : Row n :=
  ⟨r.owner,status,0,{r.position with margin := 0, size := 0, owed}⟩

def finished (b : Book n) (id : Nat) (out : Exit) :=
  let r := b.rows id
  let x := revised b.funds out.pool r.position.owed out.owed
  let interest := b.funds.interest - r.position.size.natAbs
  {b.put id (retirement r 2 out.owed) with
    table := ActivePositions.Projection.remove b.table id
    funds := {x with interest, pool := release x.pool (interest == 0) x.owed}}

def received (b : Book n) (id : Nat) (out : Exit) :=
  let r := b.rows id
  let x := revised b.funds out.pool r.position.owed out.owed
  {b.put id {r with position := {r.position with owed := out.owed}} with
    funds := {x with pool := release x.pool (x.interest == 0) x.owed}}

def closeQuote (b : Book n) (p : Position) (mark : Nat) :=
  PerpsFunding.Projection.close (settle b.funds.pool p.margin (pending p b.index)) (pnl p mark)

def eligible (c : Manager n) (b : Book n) (now id : Nat) :=
  let r := b.rows id
  let p := r.position
  r.status = 1 ∨ (r.status = 3 ∧
    (p.margin : Int) + pnl p c.mark + pending p b.index ≥
      (Liquidation.Projection.maintenance p.size c.mark (rates c now).maintenance : Int))

instance (c : Manager n) (b : Book n) (now id : Nat) : Decidable (eligible c b now id) := by
  unfold eligible; infer_instance

def selectedMarket (c : Manager n) (b : Book n) :=
  if b.cursor = 0 ∨ b.cursor ≥ c.nextMarket then 1 else b.cursor

def accrues (c : Manager n) (b : Book n) (now : Nat) (native : Bool) :=
  native && decide (b.fundingSlot + max (rates c now).interval 1 ≤ now)

def fundingIndex (c : Manager n) (b : Book n) (now : Nat) (native : Bool) :=
  let rate := ((rates c now).funding : Int) * ((c.mark : Int) - c.reference)
  if accrues c b now native then b.index + rate.tdiv 10000 else b.index

def terms (c : Manager n) (b : Book n) (actor : Fin n) (now : Nat) (native : Bool) : Terms n :=
  ⟨c.asset,c.vault,actor,fun k => (b.rows k).owner,fun k => (b.rows k).position,
    fun k => (b.rows k).status,fun k => (b.rows k).queued,now,c.mark,(rates c now).maintenance,
    fundingIndex c b now native,native,(rates c now).fee⟩

def visit (m : Terms n) (r : Row n) (k : Nat) (ids : List Nat) (rows : List Receipt) : Row n :=
  if k ∈ ids then
    match rows.find? (fun row => row.id == k) with
    | some row => retirement r 4 row.result.owed
    | none =>
      let p := r.position
      let net := (p.margin : Int) + pnl p m.mark + pending p m.index
      let next := Liquidation.Projection.scan r.status r.queued m.now net
        (Liquidation.Projection.maintenance p.size m.mark m.bps)
      {r with status := next.2.1, queued := next.2.2}
  else r

def scanned (c : Manager n) (b : Book n) (actor : Fin n) (now limit : Nat) (native : Bool) :=
  let m := terms c b actor now native
  let out := selected m b.table limit b.funds
  let ids := (scan b.table limit).ids
  let cursor := if c.market + 1 ≥ c.nextMarket then 1 else c.market + 1
  let next : Book n := ⟨out.funds,pass (action m) b.table limit,
    fun k => visit m (b.rows k) k ids out.rows,
    b.next,m.index,if accrues c b now native then now else b.fundingSlot,
    if native then cursor else b.cursor,if native then now + c.cadence else b.nextTick⟩
  (next,journal m out.rows)

def scanCheck (m : Terms n) (b : Book n) (limit : Nat) :=
  let ids := (scan b.table limit).ids
  let out := selected m b.table limit b.funds
  LiquidationPass.sumIds m ids Position.margin ≤ b.funds.pool.reserved ∧
    LiquidationPass.sumIds m ids (fun p => p.size.natAbs) ≤ b.funds.interest ∧
    LiquidationPass.sumIds m ids Position.owed ≤ b.funds.owed ∧
    ∀ row ∈ out.rows, (row.result.keeper > 0 → m.vault ≠ m.keeper) ∧
      (row.result.residual > 0 → m.vault ≠ m.owner row.id)

instance (m : Terms n) (b : Book n) (limit : Nat) : Decidable (scanCheck m b limit) := by
  unfold scanCheck; infer_instance

def trading (c : Manager n) (b : Book n) (actor : Fin n) (now id : Nat) :=
  id ∈ c.keys ∧ (b.rows id).owner = actor ∧ actor ≠ c.vault ∧
    fresh c now ∧ (b.rows id).position.margin ≤ b.funds.pool.reserved

instance (c : Manager n) (b : Book n) (actor : Fin n) (now id : Nat) :
    Decidable (trading c b actor now id) := by unfold trading; infer_instance

def extension (c : Manager n) (b : Book n) (p : Position) (sizeDelta delta : Int) :=
  let size := p.size + sizeDelta
  (change p size > 0 ∨ delta < 0 → risk c) ∧
    (change p size > 0 → accepts c b (b.funds.interest - p.size.natAbs + size.natAbs))

instance (c : Manager n) (b : Book n) (p : Position) (sizeDelta delta : Int) :
    Decidable (extension c b p sizeDelta delta) := by unfold extension; infer_instance

def scanAction (c : Manager n) (limit : Nat) (native : Bool) :=
  if native then Action.tick (n := n) else .liquidate c.market limit

def authorized (c : Manager n) (b : Book n) (actor : Fin n) (now limit : Nat) (native : Bool) :=
  0 < limit ∧ limit ≤ 4 ∧ fresh c now ∧
    (if native then c.enabled = true ∧ c.safeMode = false ∧ c.active = true ∧
        c.oracleSlot > 0 ∧ now ≥ b.nextTick ∧ selectedMarket c b = c.market ∧ limit = c.limit
     else actor = c.owner ∨ actor = c.runner)

instance (c : Manager n) (b : Book n) (actor : Fin n) (now limit : Nat) (native : Bool) :
    Decidable (authorized c b actor now limit native) := by unfold authorized; infer_instance

inductive Transition (c : Manager n) (b : Book n) (actor : Fin n) (now : Nat) :
    Action n → Book n × List (Ledger.Op n) → Prop where
  | fund {q : Nat} (positive : 0 < q) (apart : actor ≠ c.vault) :
      Transition c b actor now (.fund q)
        ({b with funds := {b.funds with pool := PositionMargin.Projection.fund b.funds.pool q}},
         send c.asset actor c.vault q)
  | surplus {dst : Fin n} {q : Nat} {pool : Reserves.Pool}
      (owner : actor = c.owner) (only : c.withdrawalOnly = true) (apart : c.vault ≠ dst)
      (ok : PositionMargin.Projection.take b.funds.pool b.funds.totalOwed q = some pool) :
      Transition c b actor now (.surplus dst q)
        ({b with funds := {b.funds with pool}},send c.asset c.vault dst q)
  | enter {size : Int} {margin request : Nat} {pool : Reserves.Pool} {p : Position} {t : Table}
      (apart : actor ≠ c.vault) (admit : risk c) (oracle : fresh c now)
      (bound : request ≤ (rates c now).leverage)
      (interest : accepts c b (b.funds.interest + size.natAbs))
      (seen : b.next ∈ c.keys) (unused : (b.rows b.next).status = 0) (absent : b.table.index b.next = -1)
      (opened : PositionMargin.Projection.start b.funds.pool size margin c.mark (leverage c now request)
        b.index = some (pool,p))
      (table : ActivePositions.Projection.append b.table b.next = some t) :
      Transition c b actor now (.enter c.market size margin request)
        (introduced b actor pool p t,send c.asset actor c.vault margin)
  | add {id q : Nat}
      (key : id ∈ c.keys) (owner : (b.rows id).owner = actor) (active : (b.rows id).manageable)
      (positive : 0 < q) (apart : actor ≠ c.vault)
      (locked : (b.rows id).position.margin ≤ b.funds.pool.reserved) :
      Transition c b actor now (.add id q) (raised b id q,send c.asset actor c.vault q)
  | remove {id q : Nat} {u : Adjustment}
      (allowed : trading c b actor now id) (status : (b.rows id).status = 1) (admit : risk c)
      (reduced : PositionMargin.Projection.remove b.funds.pool (b.rows id).position b.index
        c.mark (rates c now).leverage (rates c now).maintenance q = some u) :
      Transition c b actor now (.remove id q)
        (adjusted b id (b.rows id).position.size (b.rows id).position.entry.toNat u,
          payments c.asset c.vault actor u)
  | modify {id request : Nat} {sizeDelta delta : Int} {u : Adjustment}
      (allowed : trading c b actor now id) (status : (b.rows id).status = 1)
      (bound : request ≤ (rates c now).leverage)
      (extended : extension c b (b.rows id).position sizeDelta delta)
      (modified : PositionMargin.Projection.modify b.funds.pool (b.rows id).position b.index
        c.mark (leverage c now request) (rates c now).maintenance sizeDelta delta = some u) :
      Transition c b actor now (.modify id sizeDelta delta request)
        (adjusted b id ((b.rows id).position.size + sizeDelta)
          (entryPrice (b.rows id).position ((b.rows id).position.size + sizeDelta) c.mark) u,
          payments c.asset c.vault actor u)
  | close {id : Nat} (allowed : trading c b actor now id) (active : eligible c b now id)
      (live : b.table.index id ≠ -1) :
      Transition c b actor now (.close id)
        (finished b id (closeQuote b (b.rows id).position c.mark),
          send c.asset c.vault actor (closeQuote b (b.rows id).position c.mark).paid)
  | claim {id : Nat} {out : Exit}
      (key : id ∈ c.keys) (terminal : (b.rows id).terminal) (apart : c.vault ≠ (b.rows id).owner)
      (ok : PerpsFunding.Projection.claim b.funds.pool (b.rows id).position.owed = some out) :
      Transition c b actor now (.claim id)
        (received b id out,send c.asset c.vault (b.rows id).owner out.paid)
  | liquidate {limit : Nat} {native : Bool}
      (allowed : authorized c b actor now limit native)
      (covered : scanCheck (terms c b actor now native) b limit) :
      Transition c b actor now (scanAction c limit native) (scanned c b actor now limit native)

def schedule (c : Manager n) (b : Book n) (actor : Fin n) (now limit : Nat) (native : Bool) :
    Option {out // Transition c b actor now (scanAction c limit native) out} :=
  if ok : authorized c b actor now limit native ∧ scanCheck (terms c b actor now native) b limit then
    some ⟨_,.liquidate ok.1 ok.2⟩ else none

def plan (c : Manager n) (b : Book n) (actor : Fin n) (now : Nat) :
    (i : Action n) → Option {out // Transition c b actor now i out}
  | .fund q =>
    if ok : 0 < q ∧ actor ≠ c.vault then some ⟨_,.fund ok.1 ok.2⟩ else none
  | .surplus dst q => do
    let ⟨_,amount⟩ ← (PositionMargin.Projection.take b.funds.pool b.funds.totalOwed q).attach
    if ok : actor = c.owner ∧ c.withdrawalOnly = true ∧ c.vault ≠ dst then
      return ⟨_,.surplus ok.1 ok.2.1 ok.2.2 amount⟩
    else none
  | .enter market size margin request => do
    let ⟨(_, _),opened⟩ ← (PositionMargin.Projection.start b.funds.pool size margin
      c.mark (leverage c now request) b.index).attach
    let ⟨_,table⟩ ← (ActivePositions.Projection.append b.table b.next).attach
    if same : market = c.market then
      if ok : actor ≠ c.vault ∧ risk c ∧ fresh c now ∧ request ≤ (rates c now).leverage ∧
          accepts c b (b.funds.interest + size.natAbs) ∧ b.next ∈ c.keys ∧
          (b.rows b.next).status = 0 ∧ b.table.index b.next = -1 then
        return ⟨_,same.symm ▸ Transition.enter ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
          ok.2.2.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2 opened table⟩
      else none
    else none
  | .add id q =>
    if ok : id ∈ c.keys ∧ (b.rows id).owner = actor ∧ (b.rows id).manageable ∧ 0 < q ∧
        actor ≠ c.vault ∧ (b.rows id).position.margin ≤ b.funds.pool.reserved then
      some ⟨_,.add ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2⟩
    else none
  | .remove id q => do
    let ⟨_,reduced⟩ ← (PositionMargin.Projection.remove b.funds.pool (b.rows id).position b.index
      c.mark (rates c now).leverage (rates c now).maintenance q).attach
    if ok : trading c b actor now id ∧ (b.rows id).status = 1 ∧ risk c then
      return ⟨_,.remove ok.1 ok.2.1 ok.2.2 reduced⟩
    else none
  | .modify id sizeDelta delta request => do
    let ⟨_,modified⟩ ← (PositionMargin.Projection.modify b.funds.pool (b.rows id).position b.index
      c.mark (leverage c now request) (rates c now).maintenance sizeDelta delta).attach
    if ok : trading c b actor now id ∧ (b.rows id).status = 1 ∧ request ≤ (rates c now).leverage ∧
        extension c b (b.rows id).position sizeDelta delta then
      return ⟨_,.modify ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 modified⟩
    else none
  | .close id =>
    if ok : trading c b actor now id ∧ eligible c b now id ∧ b.table.index id ≠ -1 then
      some ⟨_,.close ok.1 ok.2.1 ok.2.2⟩
    else none
  | .claim id => do
    let ⟨_,success⟩ ← (claim b.funds.pool (b.rows id).position.owed).attach
    if ok : id ∈ c.keys ∧ (b.rows id).terminal ∧ c.vault ≠ (b.rows id).owner then
      return ⟨_,.claim ok.1 ok.2.1 ok.2.2 success⟩
    else none
  | .liquidate market limit =>
    if same : market = c.market then same.symm ▸ schedule c b actor now limit false else none
  | .tick => schedule c b actor now c.limit true

variable {c : Manager n} {b : Book n} {actor : Fin n} {now id limit : Nat} {native : Bool}
  {i : Action n} {out : Book n × List (Ledger.Op n)}
  {auth : Ledger.Admit n} {l u : Ledger.State n}

theorem covered {m : Terms n} (initial : Exact c b) (ok : scanCheck m b limit) :
    Covered m b.funds (scan b.table limit).ids ∧ Separate m (selected m b.table limit b.funds).rows := by
  obtain ⟨_,_,_,_,_,safe,_,_,_,_,global,_⟩ := initial
  exact ⟨⟨safe,ok.1,ok.2.1,ok.2.2.1,by omega⟩,ok.2.2.2⟩

theorem Transition.dense (tr : Transition c b actor now i out)
    (initial : Exact c b) (d : Dense b.table) : Dense out.1.table := by
  cases tr with
  | enter _ _ _ _ _ _ _ absent _ table =>
    exact (ActivePositions.added d initial.2.2.2.2.1 (fun h => h absent) table).1
  | close _ _ live => exact (ActivePositions.removed d live).1
  | liquidate permit _ => exact (ActivePositions.pass_correct d permit.2.1 _).1
  | _ => exact d

/-- Reconcile actual admitted transfers with the independent whole-unit
    pool formulas. The postcondition does not assume a cash test on exit. -/
theorem Transition.reconcile (tr : Transition c b actor now i out)
    (initial : Exact c b) (cash : l.balance c.asset c.vault = b.funds.pool.cash * 10^28)
    (ran : Ledger.run auth l out.2 = some u) :
    Reserves.Backed out.1.funds.pool ∧ u.balance c.asset c.vault = out.1.funds.pool.cash * 10^28 ∧
    u.supply = l.supply := by
  have safe := initial.2.2.2.2.2.1
  cases tr with
  | @fund q _ apart =>
    obtain ⟨balance,_,_,supply⟩ := PositionMargin.collected
      (PositionMargin.Projection.fund b.funds.pool q) rfl apart cash ran
    exact ⟨(PositionMargin.funded safe q).1,balance,supply⟩
  | surplus _ _ apart ok =>
    obtain ⟨balance,_,_,supply⟩ := PositionMargin.withdrawn safe _ _ ok apart cash ran
    exact ⟨(PositionMargin.owner_limit safe ok).2.1,balance,supply⟩
  | enter apart _ _ _ _ _ _ _ opened _ =>
    obtain ⟨backed,eq,_⟩ := PositionMargin.opening safe opened
    obtain ⟨balance,_,_,supply⟩ := PositionMargin.collected _ eq apart cash ran
    exact ⟨backed,balance,supply⟩
  | @add id q _ _ _ _ apart locked =>
    obtain ⟨backed,_,eq,_⟩ := PositionMargin.topped safe locked b.index q
    obtain ⟨balance,_,_,supply⟩ := PositionMargin.collected _ eq apart cash ran
    exact ⟨backed,balance,supply⟩
  | @remove id _ _ allowed _ _ reduced =>
    obtain ⟨_,effects,_,_,_,_,_,_⟩ := PositionMargin.removed safe allowed.2.2.2.2 reduced
    have eq := effects.cash
    have same := (PerpsFunding.settle_exact safe allowed.2.2.2.2
      (pending (b.rows id).position b.index)).2.2.1
    rw [same] at eq
    obtain ⟨balance,_,_,supply⟩ := PositionMargin.reconcile (Ne.symm allowed.2.2.1) cash eq ran
    exact ⟨effects.funded,balance,supply⟩
  | modify allowed _ _ _ changed =>
    obtain ⟨_,_,effects,eq,_⟩ := PositionMargin.modified safe allowed.2.2.2.2 changed
    obtain ⟨balance,_,_,supply⟩ := PositionMargin.reconcile (Ne.symm allowed.2.2.1) cash eq ran
    exact ⟨effects.funded,balance,supply⟩
  | @close id allowed _ _ =>
    let p := (b.rows id).position
    let exit := closeQuote b p c.mark
    obtain ⟨_,_,_,backed,eq,_⟩ := PerpsFunding.owner_close safe allowed.2.2.2.2 c.mark b.index
    obtain ⟨after,balance,_,_,supply⟩ := PerpsFunding.reconcile
      (b.funds.interest - p.size.natAbs == 0) (b.funds.owed - p.owed + exit.owed)
      exit backed eq cash (Ne.symm allowed.2.2.1) ran
    exact ⟨after,balance,supply⟩
  | @claim id exit _ _ apart ok =>
    obtain ⟨_,_,_,backed,eq,_⟩ := PerpsFunding.claim_exact safe ok
    obtain ⟨after,balance,_,_,supply⟩ := PerpsFunding.reconcile
      (b.funds.interest == 0) (b.funds.owed - (b.rows id).position.owed + exit.owed)
      exit backed eq cash apart ran
    exact ⟨after,balance,supply⟩
  | liquidate _ checked =>
    obtain ⟨sufficient,separate⟩ := covered initial checked
    obtain ⟨accounted,balance,_,_,supply⟩ := LiquidationPass.reconcile sufficient cash separate ran
    exact ⟨accounted.safe,balance,supply⟩

theorem Exact.inactive (initial : Exact c b) (key : id ∈ c.keys) (terminal : (b.rows id).terminal) :
    ¬ Live b.table id := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rows⟩ := initial
  have mode := (rows id key).2.1
  intro live
  have active := mode.mpr live
  unfold Row.terminal at terminal
  unfold Row.manageable at active
  omega

def Retained (c : Manager n) (s z : Book n) :=
  ∀ k ∈ c.keys, (s.rows k).terminal →
    (z.rows k).status = (s.rows k).status ∧ (z.rows k).owner = (s.rows k).owner ∧
      (z.rows k).position.owed ≤ (s.rows k).position.owed

theorem Retained.refl (c : Manager n) (s : Book n) : Retained c s s :=
  fun _ _ _ => ⟨rfl,rfl,Nat.le_refl _⟩

theorem Retained.trans {u v : Book n} (earlier : Retained c b u) (later : Retained c u v) :
    Retained c b v := by
  intro k mem prior
  obtain ⟨status,owner,owed⟩ := earlier k mem prior
  have live : (u.rows k).terminal := by unfold Row.terminal; rw [status]; exact prior
  obtain ⟨same,kept,payment⟩ := later k mem live
  exact ⟨same.trans status,kept.trans owner,Nat.le_trans payment owed⟩

theorem Transition.retained (tr : Transition c b actor now i out)
    (initial : Exact c b) (dense : Dense b.table) : Retained c b out.1 := by
  intro k mem terminal
  have inactive := initial.inactive mem terminal
  unfold Row.terminal at terminal
  cases tr with
  | fund | surplus => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | enter _ _ _ _ _ _ unused _ _ _ =>
    have diff : k ≠ b.next := by intro eq; rw [eq] at terminal; omega
    simp [introduced,Book.put,diff]
  | @add id _ _ _ active _ _ _ =>
    have diff : k ≠ id := by intro eq; subst id; unfold Row.manageable at active; omega
    simp [raised,Book.put,diff]
  | @remove id _ _ _ active _ _ =>
    have diff : k ≠ id := by intro eq; subst id; omega
    simp [adjusted,Book.put,diff]
  | @modify id _ _ _ _ _ active _ _ _ =>
    have diff : k ≠ id := by intro eq; subst id; omega
    simp [adjusted,Book.put,diff]
  | @close id _ _ live =>
    have diff : k ≠ id := fun eq => inactive (eq.symm ▸ live)
    simp [finished,Book.put,diff]
  | @claim id exit _ _ _ ok =>
    by_cases same : k = id
    · subst id
      have amount := (PerpsFunding.claim_exact initial.2.2.2.2.2.1 ok).2.2.1
      simp [received,Book.put]; omega
    · simp [received,Book.put,same]
  | @liquidate limit _ allowed _ =>
    have away : k ∉ (scan b.table limit).ids :=
      fun h => inactive (ActivePositions.scan_live dense allowed.2.1 h)
    simp [scanned,visit,away]

theorem scan_result (initial : Exact c b) (d : Dense b.table)
    (allowed : authorized c b actor now limit native)
    (checked : scanCheck (terms c b actor now native) b limit)
    (cash : l.balance c.asset c.vault = b.funds.pool.cash * 10^28)
    (ran : Ledger.run auth l (scanned c b actor now limit native).2 = some u) :
    let m := terms c b actor now native
    let out := selected m b.table limit b.funds
    let after := (scanned c b actor now limit native).1
    let closed := out.rows.map Receipt.id
    LiquidationPass.Accounted m b.funds out ∧
      closed = (scan b.table limit).ids.filter (fun k => action m k == 3) ∧
      closed.Nodup ∧ after.table.count + closed.length = b.table.count ∧
      (∀ id, Live after.table id ↔ Live b.table id ∧ id ∉ closed) ∧
      (journal m out.rows).length ≤ (if native then 4 else 8) ∧
      (∀ dst, dst ≠ c.vault → u.balance c.asset dst =
        l.balance c.asset dst + (out.rows.map (LiquidationPass.credit m dst)).sum) ∧
      ∀ a, a ≠ c.asset → u.balance a = l.balance a := by
  obtain ⟨sufficient,separate⟩ := covered initial checked
  obtain ⟨accounted,_,paid,frame,_⟩ := LiquidationPass.reconcile sufficient cash separate ran
  obtain ⟨_,unique,count,live⟩ :=
    LiquidationPass.removals d allowed.2.1 (terms c b actor now native) b.funds
  exact ⟨accounted,LiquidationPass.identities _ _ _,unique,count,live,
    (LiquidationPass.bounded allowed.2.1 sufficient).2,paid,frame⟩

end SoraSwap.PerpsPosted
