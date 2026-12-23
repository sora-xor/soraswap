/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammOnline
import SoraSwap.TwammHistory
import SoraSwap.AssetIntent

/-!
Replay the hook against one running DLMM book. Ticket names fix the row
even when two users place economically identical orders. A provisional
quote reads the inventory left by the preceding routes in the same tick.
-/
namespace SoraSwap.TwammIndexed
open TwammCustody (Venue Ticket)
open TwammOnline (Gate Plan Write IndexedLayout SamePrices)
open TwammTick.Projection (Pick batch)
open BinCache (orient keysFor)

variable {n : Nat}

structure Manager (n : Nat) where
  address : String
  market : SwapHistory.Market n
  venue : Venue n
  bound : TwammPool.Bound market venue
  terms : SwapArithmetic.Config
  impact : Nat
  limit : Nat
  limits : 0 < limit ∧ limit ≤ 64
  origin : Ledger.State n
  cadence : Nat
  positive : 0 < cadence
  most : Nat
  quota : 0 < most ∧ most ≤ 64
  wait : Nat
  skips : Nat
  bounds : 0 < skips ∧ skips ≤ 1000000
  minimum : Bool → Nat
  withdrawal : Bool
  enabled : Bool
  config : Option Bool
  allow : Gate n
  identify : String → Option Nat
  name : Nat → String
  inverse : ∀ raw id, identify raw = some id → name id = raw
  now : AssetIntent.Ticket → Nat
  assetOps : AssetIntent.Ticket → Bool

variable {c : Manager n}

def Manager.tick (c : Manager n) (base : Bool) :=
  SwapArithmetic.Projection.tick (if base then c.terms.baseScale else c.terms.quoteScale)

/-- Both directions read the current bin. The lower bound of one is
    inactive on the positive cache described by the opening invariant. -/
def pool (c : Manager n) (a : SwapHistory.State n) (d : Bool) : SwapExecution.Pool where
  cfg := {c.terms with baseInput := d}
  read j :=
    let k := orient d j
    ⟨max 1 ((a.cache.cache k).getD 0),Nat.le_max_left _ _,
     (a.inventory k true).reserve,(a.inventory k false).reserve⟩
  ids := keysFor d c.market.live
  active := orient d a.cache.active
  step := if d then a.cache.back else a.cache.next
  initial := max 1 a.cache.fallback
  positive := Nat.le_max_left _ _
  impactCap := c.impact
  limit := c.limit
  bounds := c.limits

def Manager.host (c : Manager n) : TwammReplay.Host n :=
  ⟨c.market,c.venue,c.config,fun a d => some (pool c a d),c.tick⟩

def Prices (a : SwapHistory.State n) :=
  0 < a.cache.fallback ∧ ∀ k v, a.cache.cache k = some v → 0 < v

theorem preserve_prices {a z : SwapHistory.State n} (init : Prices a) (same : SamePrices a z) :
    Prices z := by
  unfold Prices
  rw [same.1,same.2]
  exact init

theorem source (c : Manager n) {a : SwapHistory.State n} (init : Prices a)
    (d : Bool) (l : Ledger.State n) :
    TwammReplay.Source c.host {a with ledger := l} d (pool c a d) := by
  have orient_twice (k : Int) : orient d (orient d k) = k := by cases d <;> simp [orient]
  refine ⟨rfl,⟨⟨rfl,rfl,rfl,Nat.max_eq_right init.1,?_⟩,?_⟩,rfl,rfl,?_⟩
  · intro k v cached
    change max 1 ((a.cache.cache (orient d (orient d k))).getD 0) = v
    rw [orient_twice,cached]
    exact Nat.max_eq_right (init.2 _ _ cached)
  · intro k _
    change (a.inventory k true).reserve = (a.inventory (orient d (orient d k)) true).reserve ∧
      (a.inventory k false).reserve = (a.inventory (orient d (orient d k)) false).reserve
    rw [orient_twice]
    exact ⟨rfl,rfl⟩
  · cases d <;> rfl

def rows (ids : List Nat) (ticket : Nat → Ticket c.venue) (state : Nat → Twamm.State) :
    TwammCustody.Book c.venue :=
  ids.map (fun k => (ticket k,state k))

structure State (c : Manager n) where
  pool : SwapHistory.State n
  slots : TwammSlots.Projection.Book
  ids : List Nat
  ticket : Nat → Ticket c.venue
  side : Nat → Bool
  state : Nat → Twamm.State
  slot : Nat
  last : Nat
  first : Nat
  processed : Nat

def State.ledger (s : State c) := s.pool.ledger
def State.rows (s : State c) := TwammIndexed.rows (c := c) s.ids s.ticket s.state

def State.scan (s : State c) : TwammTick.Projection.Book :=
  ⟨true,c.withdrawal,c.enabled,s.last,c.cadence,s.first,c.most,s.slots.count,
   TwammSlots.Projection.lookup s.slots,fun i => (s.ticket i).order,s.state,
   fun i => c.minimum (s.side i),false,fun _ => 0⟩

def code : Twamm.Status → Nat
  | .live => 1
  | .finished => 3
  | .cancelled => 4
  | .stale => 5

theorem live_iff {v : Twamm.Status} : code v = 1 ↔ v = .live := by cases v <;> decide

structure Linked (c : Manager n) (d : Bool) (t : Ticket c.venue) : Prop where
  input : t.input = c.market.asset d
  output : t.output = c.market.asset (!d)
  src : c.tick d = t.order.inputTick
  dst : c.tick (!d) = t.order.outputTick
  outside : t.owner ≠ c.market.vault

structure Ready (c : Manager n) (s : State c) : Prop where
  backed : Ledger.Backed s.ledger
  market : SwapHistory.Sound c.market s.pool
  prices : Prices s.pool
  custody : TwammCustody.History c.venue c.origin s.rows s.ledger
  valid : TwammSlots.Valid s.slots
  unique : s.ids.Nodup
  owner : ∀ i, s.slots.owner i = if i ∈ s.ids then some (s.ticket i).owner.val else none
  status : ∀ i ∈ s.ids, s.slots.status i = code (s.state i).status
  terms : ∀ i ∈ s.ids, Linked c (s.side i) (s.ticket i)

variable {s z : State c} {now : Nat} {p : Plan n}

theorem Ready.known (init : Ready c s) {i : Nat} (active : s.slots.status i = 1) : i ∈ s.ids := by
  have known := init.valid.known _ active
  apply Classical.byContradiction
  intro miss
  exact known ((init.owner i).trans (ite_eq_right miss))

def Ready.snapshot (init : Ready c s) : TwammTick.Snapshot s.scan :=
  ⟨s.slots,init.valid,rfl,rfl,fun i h =>
    live_iff.mp ((init.status i (init.known h)).symm.trans h),c.positive⟩

def prepare (s : State c) (now : Nat) :=
  TwammOnline.prepare c.host c.allow s.scan now s.side s.pool

theorem faithful (init : Ready c s) (ok : prepare s now = .ready p) :
    TwammOnline.Faithful c.host p.reads := by
  intro r mem l
  obtain ⟨same,read⟩ := (TwammOnline.prices ok).2 r mem
  change some (pool c r.state r.base) = some r.pool at read
  rw [← Option.some.inj read]
  exact source c (preserve_prices init.prices same) _ _

def store {α : Type} (a : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i then x else a j

def patch (a : Nat → Twamm.State) (ws : List Write) : Nat → Twamm.State :=
  fun i => (ws.lookup i).getD (a i)

theorem absent {i : Nat} {ws : List Write} (miss : i ∉ ws.map Prod.fst) :
    ws.lookup i = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair mem
  simp only [bne_iff_ne]
  exact fun eq => miss (List.mem_map.mpr ⟨pair,mem,eq.symm⟩)

theorem patch_head {i : Nat} {ws : List Write} (miss : i ∉ ws.map Prod.fst)
    (a : Nat → Twamm.State) (x : Twamm.State) :
    patch a ((i,x)::ws) = patch (store a i x) ws := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [patch,store,absent miss]
  · simp [patch,store,eq,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]

theorem isolate (s : State c) (a : Nat → Twamm.State) {i : Nat}
    (mem : i ∈ s.ids) (nd : s.ids.Nodup) :
    ∃ left right, rows (c := c) s.ids s.ticket a = left ++ (s.ticket i,a i) :: right ∧
    ∀ x, rows (c := c) s.ids s.ticket (store a i x) = left ++ (s.ticket i,x) :: right := by
  obtain ⟨l,r,split⟩ := List.append_of_mem mem
  rw [split] at nd ⊢
  obtain ⟨_,tail,sep⟩ := List.nodup_append.mp nd
  have h₁ : i ∉ l := fun h => sep _ h i List.mem_cons_self rfl
  have h₂ := (List.nodup_cons.mp tail).1
  refine ⟨rows (c := c) l s.ticket a,rows (c := c) r s.ticket a,by simp [rows],?_⟩
  intro x
  have other (xs : List Nat) (miss : i ∉ xs) :
      rows (c := c) xs s.ticket (store a i x) = rows (c := c) xs s.ticket a := by
    apply List.map_congr_left
    intro j hj
    have neq : j ≠ i := by rintro rfl; contradiction
    simp [store,neq]
  rw [← other l h₁,← other r h₂]
  simp [rows,store]

/-- Track the exact named rows through the walk, including skips.
    No uniqueness of prices, order sizes or owners is required. -/
private theorem arrange (init : Ready c s) (ks : List Pick)
    (distinct : (ks.map Pick.id).Nodup) (present : ∀ k ∈ ks, k.id ∈ s.ids)
    (a : Nat → Twamm.State) (same : ∀ k ∈ ks, a k.id = s.state k.id) :
    IndexedLayout c.host s.scan s.side ks (rows (c := c) s.ids s.ticket a)
      (fun ws result => ws.map Prod.fst = ks.map Pick.id ∧
        result = rows (c := c) s.ids s.ticket (patch a ws)) := by
  induction ks generalizing a with
  | nil => exact .done ⟨rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have mem := present k List.mem_cons_self
    have link := init.terms k.id mem
    obtain ⟨l,r,atRow,write⟩ := isolate s a mem init.unique
    rw [atRow,same _ List.mem_cons_self]
    refine IndexedLayout.next (h := c.host) (b := s.scan) (side := s.side) (k := k) (left := l) (right := r) (s.ticket k.id)
      rfl link.input link.output link.src link.dst ?_
    intro x
    erw [← write x]
    have prev (u : Pick) (hit : u ∈ ks) : store a k.id x u.id = s.state u.id := by
      have ne : u.id ≠ k.id := fun eq => fresh (List.mem_map.mpr ⟨u,hit,eq⟩)
      rw [store,ite_eq_right ne,same _ (List.mem_cons_of_mem _ hit)]
    have sub := ih tail (fun u hu => present u (List.mem_cons_of_mem _ hu)) (store a k.id x) prev
    exact sub.weaken (by
      rintro ws result ⟨names,rfl⟩
      have miss : k.id ∉ ws.map Prod.fst := names.symm ▸ fresh
      simp only [List.map_cons,names,patch_head miss,true_and]
      rfl)

/-- The scan visits each occupied slot at most once. Release only the
    slots of orders whose published status has become terminal. -/
def retire (b : TwammSlots.Projection.Book) (w : Write) :=
  if w.2.status = .live then b else TwammSlots.retired b w.1 (code w.2.status)

def releases (b : TwammSlots.Projection.Book) (ws : List Write) : TwammSlots.Projection.Book :=
  ws.foldr (fun w rest => retire rest w) b

theorem released {b : TwammSlots.Projection.Book} {ws : List Write}
    (v : TwammSlots.Valid b) (unique : (ws.map Prod.fst).Nodup)
    (active : ∀ i ∈ ws.map Prod.fst, b.status i = 1) :
    let z := releases b ws
    TwammSlots.Valid z ∧ z.owner = b.owner ∧
    ∀ i, z.status i = match ws.lookup i with
      | some x => code x.status
      | none => b.status i := by
  induction ws with
  | nil => exact ⟨v,rfl,fun _ => rfl⟩
  | cons w ws ih =>
    obtain ⟨i,x⟩ := w
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    obtain ⟨valid,owner,status⟩ := ih tail (fun j mem => active j (List.mem_cons_of_mem _ mem))
    have live : (releases b ws).status i = 1 := by
      rw [status,absent fresh]
      exact active _ List.mem_cons_self
    change TwammSlots.Valid (retire (releases b ws) (i,x)) ∧ _
    have eq : releases b ((i,x)::ws) = retire (releases b ws) (i,x) := rfl
    simp only [eq,retire]
    split
    · rename_i h
      refine ⟨valid,owner,fun j => ?_⟩
      by_cases same : j = i
      · subst j; simp [h,code,live]
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same,status]
    · rename_i h
      refine ⟨TwammSlots.retired_valid valid live (mt live_iff.mp h),owner,fun j => ?_⟩
      by_cases same : j = i
      · subst j; simp [TwammSlots.retired]
      · simp [TwammSlots.retired,same,List.lookup_cons,beq_eq_false_iff_ne.mpr same,status]

def publish (s : State c) (now : Nat) (p : Plan n) (after : Ledger.State n) : State c :=
  let out := TwammOnline.after c.host s.scan now s.processed p after
  {s with
    pool := out.pool, slots := releases s.slots p.writes,
    state := out.rows, slot := now, last := out.counters.1, first := out.counters.2.1,
    processed := out.counters.2.2}

theorem selected (init : Ready c s) (ok : prepare s now = .ready p) :
    (p.writes.map Prod.fst).Nodup ∧
    ∀ i ∈ p.writes.map Prod.fst, s.slots.status i = 1 := by
  rw [(TwammOnline.generated init.snapshot ok).2.1]
  have snap := TwammOnline.snapshot init.snapshot c.host now p.prices
  refine ⟨(TwammTick.at_most_once snap now).1,?_⟩
  intro i mem
  obtain ⟨k,inBatch,rfl⟩ := List.mem_map.mp mem
  exact ((init.valid.index k.slot k.id).mp ((TwammTick.bounded _ _).eligible k inBatch).1).1

variable {after : Ledger.State n}

theorem booked (init : Ready c s) (ok : prepare s now = .ready p)
    (paid : Ledger.run c.market.auth s.ledger p.ops = some after) :
    let b := TwammOnline.observed c.host s.scan now p
    let out := publish s now p after
    TwammPool.Batch c.market c.venue b now (batch b now) s.rows s.pool out.rows out.pool := by
  let picks := batch (TwammOnline.opening c.host s.scan now) now
  have snap : TwammTick.Snapshot (TwammOnline.opening c.host s.scan now) :=
    TwammOnline.snapshot init.snapshot c.host now (fun _ => 0)
  have present : ∀ k ∈ picks, k.id ∈ s.ids := by
    intro k mem
    exact init.known ((init.valid.index k.slot k.id).mp
      ((TwammTick.bounded (TwammOnline.opening c.host s.scan now) now).eligible k mem).1).1
  have layout := arrange init picks (TwammTick.at_most_once snap now).1 present
    s.state (fun _ _ => rfl)
  obtain ⟨result,steps,_,_,rfl⟩ := TwammOnline.indexed_commit init.snapshot layout ok
    (faithful init ok) paid
  exact steps

theorem funded {auth : Ledger.Admit n} {before : Ledger.State n} {ops : List (Ledger.Op n)}
    (backed : Ledger.Backed before) (run : Ledger.run auth before ops = some after) :
    Ledger.Backed after := by
  have paid := Ledger.batch_preserves auth ops backed
  rw [Ledger.commit,run] at paid
  exact paid

theorem publish_ready (init : Ready c s) (ok : prepare s now = .ready p)
    (paid : Ledger.run c.market.auth s.ledger p.ops = some after) :
    Ready c (publish s now p after) := by
  have snap : TwammTick.Snapshot (TwammOnline.observed c.host s.scan now p) :=
    TwammOnline.snapshot init.snapshot c.host now p.prices
  obtain ⟨poolRun,hook⟩ := TwammPool.project init.market .first c.bound
    (fun _ mem => mem) (booked init ok paid)
  obtain ⟨unique,active⟩ := selected init ok
  obtain ⟨valid,owner,status⟩ := released init.valid unique active
  refine ⟨funded init.backed paid,(SwapHistory.preserved init.market poolRun).1,
    preserve_prices init.prices (TwammOnline.prices ok).1,
    TwammTick.history snap (fun _ mem => mem) init.custody hook,valid,init.unique,?_,?_,init.terms⟩
  · intro i
    exact (congrFun owner i).trans (init.owner i)
  · intro i mem
    change (releases s.slots p.writes).status i = code (patch s.state p.writes i).status
    rw [status,patch]
    cases p.writes.lookup i with
    | none => exact init.status i mem
    | some => rfl

/-- A regular order operation transfers between the user and custody,
    outside the pool vault. Both histories share the same ledger. -/
theorem outside {x y : Fin n} {asset : Ledger.Asset} {q : Nat}
    (init : Ready c s) (d : Bool) (coin : asset = c.market.asset d)
    (src : x ≠ c.market.vault) (dst : y ≠ c.market.vault)
    (paid : Ledger.run c.market.auth s.ledger [⟨asset,.transfer x y q⟩] = some after) :
    SwapHistory.Sound c.market {s.pool with ledger := after} := by
  subst asset
  obtain ⟨mid,ran,last⟩ := Option.bind_eq_some_iff.mp paid
  have eq : mid = after := Option.some.inj last
  subst mid
  exact (SwapHistory.preserved init.market
    (.outside (q := q) d .first src dst ran)).1

theorem away (c : Manager n) : c.venue.custody ≠ c.market.vault :=
  c.bound.vault ▸ c.venue.separate

def place (s : State c) (i : Nat) (t : Ticket c.venue) (base : Bool)
    (now : Nat) (after : Ledger.State n) : State c :=
  {s with
    pool := {s.pool with ledger := after}
    slots := TwammSlots.placed s.slots i t.owner.val
    ids := i :: s.ids
    ticket := store s.ticket i t
    side := store s.side i base
    state := store s.state i (Twamm.initial t.order)
    slot := now}

theorem place_rows {i : Nat} (fresh : i ∉ s.ids) (t : Ticket c.venue) (base : Bool)
    (now : Nat) (after : Ledger.State n) :
    (place s i t base now after).rows = (t,Twamm.initial t.order) :: s.rows := by
  simp only [place,State.rows,rows,List.map_cons,store,ite_true]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro j mem
  have ne : j ≠ i := by rintro rfl; contradiction
  simp [ne]

theorem place_ready {i : Nat} {t : Ticket c.venue} {base : Bool}
    (init : Ready c s) (fresh : s.slots.owner i = none) (space : s.slots.count < 64)
    (link : Linked c base t) (paid : Ledger.run c.market.auth s.ledger
      (TwammCustody.fund t) = some after) (now : Nat) :
    Ready c (place s i t base now after) := by
  have miss : i ∉ s.ids := by
    intro mem
    rw [init.owner,ite_eq_left mem] at fresh
    contradiction
  refine ⟨funded init.backed paid,outside init base link.input link.outside (away c) paid,
    init.prices,?_,TwammSlots.placed_valid init.valid fresh space _,
    List.nodup_cons.mpr ⟨miss,init.unique⟩,?_,?_,?_⟩
  · rw [place_rows miss]
    exact .schedule t init.custody paid
  · intro j
    by_cases eq : j = i
    · subst j; simp [place,TwammSlots.placed,store]
    · simp [place,TwammSlots.placed,TwammSlots.Projection.occupy,store,eq,init.owner]
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · simp [place,TwammSlots.placed,store,code,Twamm.initial]
    · have ne : j ≠ i := by rintro rfl; contradiction
      simp [place,TwammSlots.placed,TwammSlots.Projection.occupy,store,ne,init.status _ mem]
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · simpa [place,store] using link
    · have ne : j ≠ i := by rintro rfl; contradiction
      simpa [place,store,ne] using init.terms _ mem

def edit (s : State c) (i : Nat) (state : Twamm.State) (slots : TwammSlots.Projection.Book)
    (now : Nat) (after : Ledger.State n) : State c :=
  {s with
    pool := {s.pool with ledger := after}, slots, state := store s.state i state, slot := now}

variable {i : Nat} {x : Twamm.State} {event : Twamm.Event}

theorem edit_ready (init : Ready c s) (known : i ∈ s.ids)
    (step : Twamm.Step (s.ticket i).order (s.state i) event x)
    (paid : Ledger.run c.market.auth s.ledger (TwammCustody.movements (s.ticket i) event) = some after)
    (poolOk : SwapHistory.Sound c.market {s.pool with ledger := after})
    {slots : TwammSlots.Projection.Book} (valid : TwammSlots.Valid slots)
    (owner : slots.owner = s.slots.owner)
    (status : ∀ j, slots.status j = if j = i then code x.status else s.slots.status j) (now : Nat) :
    Ready c (edit s i x slots now after) := by
  refine ⟨funded init.backed paid,poolOk,init.prices,?_,valid,init.unique,
    fun j => (congrFun owner j).trans (init.owner j),?_,init.terms⟩
  · obtain ⟨l,r,orig,replace⟩ := isolate s s.state known init.unique
    have prev := init.custody
    unfold State.rows at prev
    rw [orig] at prev
    change TwammCustody.History _ _ (rows (c := c) s.ids s.ticket (store s.state i x)) after
    rw [replace]
    exact .update prev step paid
  · intro j mem
    change slots.status j = code (store s.state i x j).status
    by_cases eq : j = i
    · subst j; simp [status,store]
    · simp [status,store,eq,init.status _ mem]

def close (s : State c) (i : Nat) (stale : Bool) (now : Nat) (after : Ledger.State n) :=
  let a := s.state i
  edit s i {a with
    remaining := 0, refunded := a.refunded + a.remaining,
    status := if stale then .stale else .cancelled}
    (TwammSlots.retired s.slots i (if stale then 5 else 4)) now after

def claim (s : State c) (i now : Nat) (after : Ledger.State n) :=
  edit s i {s.state i with claimed := (s.state i).executedOut} s.slots now after

def refundOps (s : State c) (i : Nat) : List (Ledger.Op n) :=
  [⟨(s.ticket i).input,.transfer c.venue.custody (s.ticket i).owner (s.state i).remaining⟩]

def claimOps (s : State c) (i : Nat) : List (Ledger.Op n) :=
  [⟨(s.ticket i).output,.transfer c.venue.custody (s.ticket i).owner
    ((s.state i).executedOut - (s.state i).claimed)⟩]

theorem close_ready (init : Ready c s) {stale : Bool} {actor : Fin n}
    (live : (s.state i).status = .live) (mem : i ∈ s.ids)
    (allowed : if stale then c.skips < (s.state i).skips else actor = (s.ticket i).owner)
    (paid : Ledger.run c.market.auth s.ledger (refundOps s i) = some after) (now : Nat) :
    Ready c (close s i stale now after) := by
  have link := init.terms _ mem
  have active := (init.status _ mem).trans (live_iff.mpr live)
  have caller : if stale then c.skips < (s.state i).skips else actor.val = (s.ticket i).order.owner := by
    split
    · rename_i h; rw [ite_eq_left h] at allowed; exact allowed
    · rename_i h; rw [ite_eq_right h] at allowed
      rw [allowed,(s.ticket i).bound]
  exact edit_ready init mem (.close actor.val c.skips stale live c.bounds caller) paid
    (outside init _ link.input (away c) link.outside paid)
    (TwammSlots.retired_valid (code := if stale then 5 else 4) init.valid active (by cases stale <;> decide))
    rfl (by intro j; cases stale <;> rfl) now

theorem claim_ready (init : Ready c s) (mem : i ∈ s.ids)
    (dead : (s.state i).status ≠ .live) (positive : (s.state i).claimed < (s.state i).executedOut)
    (paid : Ledger.run c.market.auth s.ledger (claimOps s i) = some after) (now : Nat) :
    Ready c (claim s i now after) := by
  have link := init.terms _ mem
  refine edit_ready init mem (.claim dead positive) paid
    (outside init _ link.output (away c) link.outside paid) init.valid rfl ?_ now
  intro j
  by_cases eq : j = i
  · subst j; rw [ite_eq_left rfl]; exact init.status _ mem
  · exact (ite_eq_right eq).symm

/-- Names cannot be recycled. A closed order retains all quantities
    except for claims, and a fully paid order stays paid. -/
structure Retained (s z : State c) : Prop where
  time : s.slot ≤ z.slot
  last : s.last ≤ z.last
  names : ∀ i ∈ s.ids, i ∈ z.ids ∧ z.ticket i = s.ticket i ∧ z.side i = s.side i
  dead : ∀ i ∈ s.ids, (s.state i).status ≠ .live →
    (z.state i).status = (s.state i).status ∧
    (z.state i).executedOut = (s.state i).executedOut ∧
    (s.state i).claimed ≤ (z.state i).claimed

theorem Retained.refl (s : State c) : Retained s s :=
  ⟨Nat.le_refl _,Nat.le_refl _,fun _ h => ⟨h,rfl,rfl⟩,fun _ _ _ => ⟨rfl,rfl,Nat.le_refl _⟩⟩

theorem Retained.trans {v : State c} (one : Retained s v) (two : Retained v z) : Retained s z := by
  refine ⟨Nat.le_trans one.time two.time,Nat.le_trans one.last two.last,?_,?_⟩
  · intro j mem
    obtain ⟨present,t,d⟩ := one.names j mem
    obtain ⟨later,u,e⟩ := two.names j present
    exact ⟨later,u.trans t,e.trans d⟩
  · intro j mem dead
    obtain ⟨a,b,h⟩ := one.dead j mem dead
    obtain ⟨u,v,g⟩ := two.dead j (one.names j mem).1 (by rwa [a])
    exact ⟨u.trans a,v.trans b,Nat.le_trans h g⟩

theorem place_keeps (init : Ready c s) (fresh : s.slots.owner i = none) (time : s.slot ≤ now)
    (t : Ticket c.venue) (base : Bool) (after : Ledger.State n) :
    Retained s (place s i t base now after) := by
  have ne (j : Nat) (mem : j ∈ s.ids) : j ≠ i := by
    intro eq
    subst j
    rw [init.owner,ite_eq_left mem] at fresh
    contradiction
  refine ⟨time,Nat.le_refl _,?_,?_⟩
  · intro j mem
    simp [place,store,mem,ne _ mem]
  · intro j mem _
    simp [place,store,ne _ mem]

theorem close_keeps (live : (s.state i).status = .live) (time : s.slot ≤ now)
    (stale : Bool) (after : Ledger.State n) : Retained s (close s i stale now after) := by
  refine ⟨time,Nat.le_refl _,fun _ h => ⟨h,rfl,rfl⟩,?_⟩
  intro j _ dead
  have ne : j ≠ i := by rintro rfl; contradiction
  simp [close,edit,store,ne]

theorem claim_keeps (pos : (s.state i).claimed < (s.state i).executedOut)
    (time : s.slot ≤ now) (after : Ledger.State n) : Retained s (claim s i now after) := by
  refine ⟨time,Nat.le_refl _,fun _ h => ⟨h,rfl,rfl⟩,?_⟩
  intro j _ _
  by_cases eq : j = i
  · subst j; simp [claim,edit,store,Nat.le_of_lt pos]
  · simp [claim,edit,store,eq]

def Due (s : State c) (now : Nat) : Prop :=
  c.withdrawal = false ∧ c.enabled = true ∧ s.last + c.cadence = now

instance (s : State c) (now : Nat) : Decidable (Due s now) := by unfold Due; infer_instance

theorem published_last (due : Due s now) (p : Plan n) (after : Ledger.State n) :
    (publish s now p after).last = now := by
  have ready : TwammTick.Projection.ready (TwammOnline.observed c.host s.scan now p) now = true := by
    obtain ⟨open_,enabled,eq⟩ := due
    simp [TwammTick.Projection.ready,TwammTick.Projection.due,TwammOnline.observed,
      TwammOnline.opening,State.scan,open_,enabled,eq]
  simp only [publish,TwammOnline.after,TwammTick.Projection.report,ready,ite_true]

theorem publish_keeps (init : Ready c s) (ok : prepare s now = .ready p)
    (due : Due s now) (time : s.slot ≤ now) (after : Ledger.State n) :
    Retained s (publish s now p after) := by
  refine ⟨time,?_,fun _ h => ⟨h,rfl,rfl⟩,?_⟩
  · rw [published_last due,← due.2.2]; exact Nat.le_add_right _ _
  · intro j mem dead
    have miss : j ∉ p.writes.map Prod.fst := fun hit =>
      dead (live_iff.mp ((init.status _ mem).symm.trans ((selected init ok).2 _ hit)))
    have eq : (publish s now p after).state j = s.state j := by
      change patch s.state p.writes j = _
      rw [patch,absent miss]
      rfl
    simp [eq]

end SoraSwap.TwammIndexed
