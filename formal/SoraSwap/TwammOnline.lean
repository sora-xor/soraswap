/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammReplay

/-!
Run the tick with live replies from a deterministic model of one pool.
A successful route changes the provisional bins immediately. Its principal
movements join an ordered queue that is settled only after all children
return. The published projection includes hook rows and tick counters.
See TWAMM_ONLINE.md for omitted storage and host behavior.
-/
namespace SoraSwap.TwammOnline

open TwammReplay (Host Call Reply Entry Source Trace Layout transfers)
open TwammTick.Projection
open TwammPool (size)
open SwapHistory (State swapped)
open SwapExecution (Pool execute)

variable {n : Nat}

abbrev Prices := Nat → Nat
abbrev Write := Nat × Twamm.State
abbrev Gate (n : Nat) := State n → Call → Bool

/-- Snapshot used by an actual quote. -/
structure Read (n : Nat) where
  state : State n
  base : Bool
  pool : Pool

structure Plan (n : Nat) where
  overlay : State n
  prices : Prices
  entries : List Entry
  ops : List (Ledger.Op n)
  reads : List (Read n)
  writes : List Write

inductive Attempt (n : Nat) where
  | stopped (entries : List Entry)
  | ready (plan : Plan n)

def extend (events : List Entry) (ops : List (Ledger.Op n))
    (reads : List (Read n)) (writes : List Write) (p : Plan n) : Plan n :=
  {p with
    entries := events ++ p.entries, ops := ops ++ p.ops
    reads := reads ++ p.reads, writes := writes ++ p.writes}

def prepend (events : List Entry) (ops : List (Ledger.Op n))
    (reads : List (Read n)) (writes : List Write) : Attempt n → Attempt n
  | .stopped es => .stopped (events ++ es)
  | .ready p => .ready (extend events ops reads writes p)

def quote (b : Book) (side : Nat → Bool) (k : Pick) : Call :=
  .quote (side k.id) (size b k) 0

def limit (b : Book) (k : Pick) :=
  Twamm.required (b.order k.id) (b.state k.id)

def route (b : Book) (side : Nat → Bool) (k : Pick) : Call :=
  .route (side k.id) (size b k) (limit b k)

def price (h : Host n) (a : State n) (d : Bool) (q : Nat) : Option (Pool × Nat) := do
  let p ← h.read a d
  let (used,paid) ← execute p q 0 true
  guard (used = q)
  pure (p,paid)

def setPrice (q : Prices) (id value : Nat) : Prices :=
  fun i => if i = id then value else q i

/-- A child can fail synchronously, including after a successful quote.
    The route gate covers additional admission checks. Repricing at the
    minimum is justified below, using the same pool as the quote. -/
def walk (h : Host n) (allow : Gate n) (b : Book) (now : Nat) (side : Nat → Bool) :
    State n → Prices → List Pick → Attempt n
  | a, q, [] => .ready ⟨a,q,[],[],[],[]⟩
  | a, q, k :: ks =>
    if !sized b k.id || decide (due b < now) then
      prepend [] [] [] [(k.id, skipped b now k.id)] (walk h allow b now side a q ks)
    else
      let request := quote b side k
      match price h a (side k.id) (size b k) with
      | none => .stopped [(request,none)]
      | some (p,v) =>
        let reply : Entry := (request,some (.amount v))
        let read : Read n := ⟨a,side k.id,p⟩
        let next := setPrice q k.id v
        if v < limit b k then
          prepend [reply] [] [read] [(k.id, skipped {b with quoted := next} now k.id)]
            (walk h allow b now side a next ks)
        else if allow a (route b side k) then
          let row := TwammPool.filled p (b.order k.id) (b.state k.id) now v
          prepend [reply,(route b side k,some (.amount v))]
            (transfers h (side k.id) (size b k) v) [read] [(k.id,row)]
            (walk h allow b now side (swapped a p (size b k) a.ledger) next ks)
        else .stopped [reply,(route b side k,none)]

/-- Ignore any venue or quote observations supplied with the opening book.
    If no probe is needed, the open scan encounters no on-time routable pick. -/
def opening (h : Host n) (b : Book) (now : Nat) : Book :=
  {b with venue := if TwammReplay.probe b now then h.config.getD false else true,
          quoted := fun _ => 0}

def prepare (h : Host n) (allow : Gate n) (b : Book) (now : Nat)
    (side : Nat → Bool) (a : State n) : Attempt n :=
  let book := opening h b now
  let body := walk h allow book now side a book.quoted (batch book now)
  if TwammReplay.probe b now then
    match h.config with
    | none => .stopped [(.config,none)]
    | some ok => prepend [(.config,some (.venue ok))] [] [] [] body
  else body

structure Published (n : Nat) where
  pool : State n
  rows : Nat → Twamm.State
  counters : Nat × Nat × Nat

def before (a : State n) (b : Book) (previous : Nat) : Published n :=
  ⟨a,b.state,b.last,b.first,previous⟩

def observed (h : Host n) (b : Book) (now : Nat) (p : Plan n) : Book :=
  {opening h b now with quoted := p.prices}

def after (h : Host n) (b : Book) (now previous : Nat)
    (p : Plan n) (l : Ledger.State n) : Published n :=
  ⟨{p.overlay with ledger := l}, fun id => (p.writes.lookup id).getD (b.state id),
    report (observed h b now p) now previous⟩

inductive Status where
  | childFailure
  | settlementFailure
  | committed
  deriving DecidableEq

structure Result (n : Nat) where
  status : Status
  entries : List Entry
  published : Published n

def run (h : Host n) (allow : Gate n) (b : Book) (now previous : Nat)
    (side : Nat → Bool) (a : State n) : Result n :=
  match prepare h allow b now side a with
  | .stopped es => ⟨.childFailure,es,before a b previous⟩
  | .ready p =>
    match Ledger.run h.market.auth a.ledger p.ops with
    | none => ⟨.settlementFailure,p.entries,before a b previous⟩
    | some l => ⟨.committed,p.entries,after h b now previous p l⟩

variable {h : Host n} {allow : Gate n} {b : Book} {now previous : Nat}
  {side : Nat → Bool} {a : State n} {p : Plan n}

theorem rollback
    (failed : (run h allow b now previous side a).status ≠ .committed) :
    (run h allow b now previous side a).published = before a b previous := by
  unfold run at *
  split <;> simp_all
  split at * <;> simp_all

theorem settled (ok : (run h allow b now previous side a).status = .committed) :
    ∃ p l, prepare h allow b now side a = .ready p ∧
      Ledger.run h.market.auth a.ledger p.ops = some l ∧
      run h allow b now previous side a = ⟨.committed,p.entries,after h b now previous p l⟩ := by
  unfold run at *
  cases step : prepare h allow b now side a with
  | stopped es => simp [step] at ok
  | ready p =>
    cases pay : Ledger.run h.market.auth a.ledger p.ops with
    | none => simp [step,pay] at ok
    | some l => exact ⟨p,l,rfl,pay,by simp [pay]⟩

theorem extended {next : Attempt n} {es ops rs ws}
    (ok : prepend es ops rs ws next = .ready p) :
    ∃ tail, next = .ready tail ∧ p = extend es ops rs ws tail := by
  cases next with
  | stopped => contradiction
  | ready t => exact ⟨t,rfl,(Attempt.ready.inj ok).symm⟩

theorem priced {d : Bool} {q v : Nat} {pool : Pool}
    (ok : price h a d q = some (pool,v)) : execute pool q 0 true = some (q,v) := by
  cases read : h.read a d with
  | none => simp [price,read] at ok
  | some r =>
    cases result : execute r q 0 true with
    | none => simp [price,read,result] at ok
    | some pair =>
      obtain ⟨used,paid⟩ := pair
      by_cases full : used = q
      · simp [price,read,result,guard,full] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rwa [full] at result
      · simp [price,read,result,guard,full] at ok
        contradiction

theorem split_run {ops more : List (Ledger.Op n)} {l z : Ledger.State n}
    {auth : Ledger.Admit n} (ok : Ledger.run auth l (ops ++ more) = some z) :
    ∃ mid, Ledger.run auth l ops = some mid ∧ Ledger.run auth mid more = some z := by
  induction ops generalizing l with
  | nil => exact ⟨l,rfl,ok⟩
  | cons op ops ih =>
    cases paid : Ledger.step auth l op with
    | none => simp [Ledger.run,paid] at ok
    | some next =>
      simp only [List.cons_append,Ledger.run,paid,Option.bind_some] at ok ⊢
      exact ih ok

variable {picks : List Pick} {q : Prices} {k : Pick}

/-- Each used snapshot matches its direction and scales. Quoting from
    the durable overlay must be independent of the principal balances
    substituted later when reconstructing a settled trace. -/
def Faithful (h : Host n) (reads : List (Read n)) : Prop :=
  ∀ r ∈ reads, ∀ l, Source h {r.state with ledger := l} r.base r.pool

/-- Successful deferred settlement can be split at exactly the original
    route boundaries. No principal admission fact is used during walk. -/
theorem realize (ok : walk h allow b now side a q picks = .ready p)
    (valid : Faithful h p.reads) {l z : Ledger.State n}
    (paid : Ledger.run h.market.auth l p.ops = some z) :
    Trace h {a with ledger := l} p.entries (some {p.overlay with ledger := z}) := by
  induction picks generalizing a q p l with
  | nil =>
    simp [walk] at ok
    subst p
    have same : l = z := Option.some.inj paid
    subst z
    exact .done
  | cons k ks ih =>
    simp only [walk] at ok
    split at ok
    · obtain ⟨t,step,rfl⟩ := extended ok
      exact ih step valid paid
    · split at ok
      · contradiction
      · rename_i pool v view
        have full := priced view
        split at ok
        · obtain ⟨t,step,rfl⟩ := extended ok
          exact .quote (valid ⟨a,side k.id,pool⟩ List.mem_cons_self l) full
            (ih step (fun r hr => valid r (List.mem_cons_of_mem _ hr)) paid)
        · rename_i enough
          split at ok
          · obtain ⟨t,step,rfl⟩ := extended ok
            obtain ⟨mid,moved,later⟩ := split_run (ops := transfers h (side k.id) (size b k) v)
              (more := t.ops) paid
            have read := valid ⟨a,side k.id,pool⟩ List.mem_cons_self l
            have hit := (TwammPool.reprice (minimum := limit b k) full).mpr (Nat.le_of_not_gt enough)
            exact .quote read full (.route read hit moved
              (ih step (fun r hr => valid r (List.mem_cons_of_mem _ hr)) later))
          · contradiction

/-- The computed quotation table is sparse. Unvisited keys retain their
    incoming value, and every selected row has exactly one write. -/
structure Schedule (b : Book) (now : Nat) (side : Nat → Bool) (a : State n)
    (q : Prices) (picks : List Pick) (p : Plan n) : Prop where
  untouched : ∀ id ∉ picks.map Pick.id, p.prices id = q id
  entries : p.entries =
    picks.flatMap (TwammReplay.slice {b with quoted := p.prices} now side p.prices)
  written : p.writes.map Prod.fst = picks.map Pick.id
  deferred : p.overlay.ledger = a.ledger

private theorem visible {v : Nat} (s : Schedule b now side a (setPrice q k.id v) picks p)
    (fresh : k.id ∉ picks.map Pick.id) : p.prices k.id = v := by
  rw [s.untouched _ fresh,setPrice,ite_eq_left rfl]

private theorem keep {v : Nat} (s : Schedule b now side a (setPrice q k.id v) picks p)
    (id : Nat) (notSeen : id ∉ (k :: picks).map Pick.id) : p.prices id = q id := by
  simp only [List.map_cons,List.mem_cons,not_or] at notSeen
  rw [s.untouched _ notSeen.2,setPrice,ite_eq_right notSeen.1]

private theorem idle_slice (idle : (!sized b k.id || decide (due b < now)) = true)
    (side : Nat → Bool) (prices : Prices) :
    TwammReplay.slice {b with quoted := prices} now side prices k = [] := by
  by_cases enough : sized b k.id = true
  · simp [enough] at idle
    simp [TwammReplay.slice,action,show sized {b with quoted := prices} k.id = true from enough,
      show due {b with quoted := prices} < now from idle]
  · simp [TwammReplay.slice,action,show ¬ sized {b with quoted := prices} k.id = true from enough]

private theorem decision (active : ¬ (!sized b k.id || decide (due b < now)) = true)
    {prices : Prices} {v : Nat} (seen : prices k.id = v) :
    action {b with quoted := prices} now k.id =
      if v < limit b k then .miss else .swap := by
  have info : sized b k.id = true ∧ ¬ due b < now := by simpa using active
  simp [action,show sized {b with quoted := prices} k.id = true from info.1,
    show ¬ due {b with quoted := prices} < now from info.2,seen,limit]
  rfl

theorem schedule (ok : walk h allow b now side a q picks = .ready p)
    (unique : (picks.map Pick.id).Nodup) : Schedule b now side a q picks p := by
  induction picks generalizing a q p with
  | nil =>
    simp [walk] at ok
    subst p
    exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    simp only [walk] at ok
    split at ok
    · rename_i idle
      obtain ⟨t,step,rfl⟩ := extended ok
      have s := ih step tail
      refine ⟨fun id hn => s.untouched id (fun mem => hn (List.mem_cons_of_mem _ mem)),
        ?_,?_,s.deferred⟩
      · simp only [extend,List.flatMap_cons,idle_slice idle,List.nil_append,s.entries]
      · simp [extend,s.written]
    · rename_i active
      split at ok
      · contradiction
      · rename_i pool v _
        split at ok
        · rename_i low
          obtain ⟨t,step,rfl⟩ := extended ok
          have s := ih step tail
          have seen := visible (k := k) s fresh
          have miss := (decision active seen).trans (ite_eq_left low)
          refine ⟨keep (k := k) (p := t) s,?_,?_,s.deferred⟩
          · simp only [extend,List.flatMap_cons,List.cons_append,List.nil_append,s.entries]
            simp only [TwammReplay.slice,miss,seen,quote,size]
            rfl
          · simp [extend,s.written]
        · rename_i enough
          split at ok
          · obtain ⟨t,step,rfl⟩ := extended ok
            have s := ih step tail
            have seen := visible (k := k) s fresh
            have hit := (decision active seen).trans (ite_eq_right enough)
            refine ⟨keep (k := k) (p := t) s,?_,?_,s.deferred⟩
            · simp only [extend,List.flatMap_cons,List.cons_append,List.nil_append,s.entries]
              simp only [TwammReplay.slice,hit,seen,quote,route,size,limit]
              rfl
            · simp [extend,s.written]
          · contradiction

/-! Changing observations cannot affect which slot is considered next,
    except through the configured venue flag. -/
private theorem unchanged (b : Book) (prices : Prices) (now : Nat) :
    batch {b with quoted := prices} now = batch b now := by
  have eq (v : Bool) (slots : List Nat) (cap live : Nat) (fresh : Bool) :
      scan {b with quoted := prices} v slots cap live fresh = scan b v slots cap live fresh := by
    induction slots generalizing cap live fresh with
    | nil => rfl
    | cons slot slots ih =>
      cases cap with
      | zero => rfl
      | succ cap =>
        cases live with
        | zero => rfl
        | succ live =>
          simp only [scan,ih]
          rfl
  simp only [batch,eq]
  rfl

private theorem same_probe (h : Host n) (b : Book) (now : Nat) (p : Plan n) :
    TwammReplay.probe (observed h b now p) now = TwammReplay.probe b now := by
  exact congrArg (fun xs : List Pick => now == due b && xs.any (fun k => sized b k.id))
    (unchanged {b with venue := true} p.prices now)

def snapshot (s : TwammTick.Snapshot b) (h : Host n) (now : Nat) (prices : Prices) :
    TwammTick.Snapshot {opening h b now with quoted := prices} :=
  ⟨s.slots,s.valid,s.lookup,s.live,s.status,s.cadence⟩

def header (h : Host n) (b : Book) (now : Nat) : List Entry :=
  if TwammReplay.probe b now then [(.config,some (.venue (opening h b now).venue))] else []

theorem prepared (ok : prepare h allow b now side a = .ready p) :
    let book := opening h b now
    ∃ t, walk h allow book now side a book.quoted (batch book now) = .ready t ∧
      p = extend (header h b now) [] [] [] t ∧
      (TwammReplay.probe b now = true → h.config = some book.venue) := by
  unfold prepare at ok
  dsimp only at ok ⊢
  split at ok
  · rename_i probe
    split at ok
    · contradiction
    · rename_i yes answer
      obtain ⟨t,step,rfl⟩ := extended ok
      exact ⟨t,step,by simp [header,opening,probe,answer],by simp [opening,probe,answer]⟩
  · rename_i no
    exact ⟨p,ok,by simp [header,no,extend],fun test => False.elim (no test)⟩

/-- Every overlay changes the active cursor and inventory only. In
    particular, all price reads came from the host at their own overlay. -/
def SamePrices (a z : State n) :=
  z.cache.cache = a.cache.cache ∧ z.cache.fallback = a.cache.fallback

private theorem read_price {d : Bool} {q v : Nat} {pool : Pool}
    (ok : price h a d q = some (pool,v)) : h.read a d = some pool := by
  obtain ⟨r,src,step⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨used,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj out
  exact src

private theorem walk_prices (ok : walk h allow b now side a q picks = .ready p) :
    SamePrices a p.overlay ∧
    ∀ r ∈ p.reads, SamePrices a r.state ∧ h.read r.state r.base = some r.pool := by
  induction picks generalizing a q p with
  | nil =>
    simp [walk] at ok
    subst p
    exact ⟨⟨rfl,rfl⟩,by simp⟩
  | cons k ks ih =>
    simp only [walk] at ok
    split at ok
    · obtain ⟨t,step,rfl⟩ := extended ok
      exact ih (p := t) step
    · split at ok
      · contradiction
      · rename_i pool v pricedHere
        split at ok
        · obtain ⟨t,step,rfl⟩ := extended ok
          obtain ⟨same,reads⟩ := ih step
          refine ⟨same,fun r mem => ?_⟩
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨⟨rfl,rfl⟩,read_price pricedHere⟩
          · exact reads _ later
        · split at ok
          · obtain ⟨t,step,rfl⟩ := extended ok
            obtain ⟨same,reads⟩ := ih step
            refine ⟨same,fun r mem => ?_⟩
            rcases List.mem_cons.mp mem with rfl | later
            · exact ⟨⟨rfl,rfl⟩,read_price pricedHere⟩
            · exact reads _ later
          · contradiction

theorem prices (ok : prepare h allow b now side a = .ready p) :
    SamePrices a p.overlay ∧
    ∀ r ∈ p.reads, SamePrices a r.state ∧ h.read r.state r.base = some r.pool := by
  obtain ⟨t,step,rfl,_⟩ := prepared ok
  exact walk_prices (p := t) step

/-- The actual observed book and calls, with no assumption on settlement. -/
theorem generated (s : TwammTick.Snapshot b)
    (ok : prepare h allow b now side a = .ready p) :
    p.entries = TwammReplay.calls (observed h b now p) now side p.prices ∧
    p.writes.map Prod.fst = (batch (observed h b now p) now).map Pick.id ∧
    p.overlay.ledger = a.ledger := by
  obtain ⟨t,step,rfl,_⟩ := prepared ok
  have start : TwammTick.Snapshot (opening h b now) :=
    snapshot s h now (opening h b now).quoted
  have plan := schedule step (TwammTick.at_most_once start now).1
  unfold TwammReplay.calls
  rw [same_probe]
  simp only [observed,unchanged,extend,List.nil_append,plan.entries,plan.written,plan.deferred]
  exact ⟨rfl,trivial,trivial⟩

theorem trace (ok : prepare h allow b now side a = .ready p)
    (valid : Faithful h p.reads) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z) :
    Trace h a p.entries (some {p.overlay with ledger := z}) := by
  obtain ⟨t,step,rfl,config⟩ := prepared ok
  have tvalid : Faithful h t.reads := valid
  have tmoved : Ledger.run h.market.auth a.ledger t.ops = some z := paid
  have tail := realize step tvalid tmoved
  simp only [extend,header]
  split
  · exact .config (config (by assumption)) tail
  · exact tail

/-! Relate the exact rows published by the interpreter to the ticket
    replacements used by custody accounting. -/

open TwammCustody (Venue Ticket)

inductive Applied (v : Venue n) (b : Book) :
    List Pick → List Write → TwammCustody.Book v → TwammCustody.Book v → Prop
  | done {rows} : Applied v b [] [] rows rows
  | next {pick : Pick} {rest ws left right finalRows} (t : Ticket v) (s : Twamm.State)
      (order : b.order pick.id = t.order)
      (later : Applied v b rest ws (left ++ (t,s) :: right) finalRows) :
      Applied v b (pick :: rest) ((pick.id,s) :: ws) (left ++ (t,b.state pick.id) :: right) finalRows

private theorem idle_row (idle : (!sized b k.id || decide (due b < now)) = true)
    (prices : Prices) :
    action {b with quoted := prices} now k.id ≠ .swap ∧
    skipped b now k.id = skipped {b with quoted := prices} now k.id := by
  by_cases enough : sized b k.id = true
  · simp [enough] at idle
    simp [skipped,action,enough,idle,show sized {b with quoted := prices} k.id = true from enough,
      show due {b with quoted := prices} < now from idle]
  · simp [skipped,action,enough,show ¬ sized {b with quoted := prices} k.id = true from enough]

private theorem miss_row {v : Nat} {prices : Prices}
    (active : ¬ (!sized b k.id || decide (due b < now)) = true)
    (low : v < limit b k) (seen : prices k.id = v) (q : Prices) :
    skipped {b with quoted := setPrice q k.id v} now k.id =
      skipped {b with quoted := prices} now k.id := by
  have first := decision active (prices := setPrice q k.id v) (v := v) (by simp [setPrice])
  simp only [skipped,first,decision active seen,ite_eq_left low]

variable {rows : TwammCustody.Book h.venue}

/-- A layout can retain how each selected order maps to a custody row.
    A verifier using stable order IDs supplies a postcondition describing
    the new book as a function of the exact writes in execution order. -/
inductive IndexedLayout (h : Host n) (b : Book) (side : Nat → Bool) :
    List Pick → TwammCustody.Book h.venue → (List Write → TwammCustody.Book h.venue → Prop) → Prop
  | done {rows : TwammCustody.Book h.venue} {post : List Write → TwammCustody.Book h.venue → Prop}
      (final : post [] rows) : IndexedLayout h b side [] rows post
  | next {k : Pick} {rest left right}
      {post : List Write → TwammCustody.Book h.venue → Prop} (t : Ticket h.venue)
      (order : b.order k.id = t.order)
      (src : t.input = h.market.asset (side k.id))
      (dst : t.output = h.market.asset (!(side k.id)))
      (input : h.tick (side k.id) = (b.order k.id).inputTick)
      (output : h.tick (!(side k.id)) = (b.order k.id).outputTick)
      (later : ∀ s, IndexedLayout h b side rest (left ++ (t,s) :: right)
        (fun ws result => post ((k.id,s) :: ws) result)) :
      IndexedLayout h b side (k :: rest) (left ++ (t,b.state k.id) :: right) post

variable {post : List Write → TwammCustody.Book h.venue → Prop}

theorem IndexedLayout.weaken {other : List Write → TwammCustody.Book h.venue → Prop}
    (layout : IndexedLayout h b side picks rows post)
    (map : ∀ ws result, post ws result → other ws result) :
    IndexedLayout h b side picks rows other := by
  induction layout generalizing other with
  | done final => exact .done (map _ _ final)
  | @next k rest left right pred t order src dst input output _ ih =>
    refine .next (left := left) (right := right) t order src dst input output ?_
    exact fun s => ih s (fun ws out => map _ out)

private theorem indexed (layout : Layout h b side picks rows) :
    IndexedLayout h b side picks rows (fun _ _ => True) := by
  induction layout with
  | done => exact .done trivial
  | @next k rest left right t order src dst input output _ ih =>
    exact .next (left := left) (right := right) t order src dst input output ih

private theorem booked (ok : walk h allow b now side a q picks = .ready p)
    (unique : (picks.map Pick.id).Nodup) (layout : IndexedLayout h b side picks rows post)
    (valid : Faithful h p.reads) {l z : Ledger.State n}
    (paid : Ledger.run h.market.auth l p.ops = some z) :
    ∃ result, TwammPool.Batch h.market h.venue {b with quoted := p.prices} now picks rows
        {a with ledger := l} result {p.overlay with ledger := z} ∧
      Applied h.venue b picks p.writes rows result ∧ post p.writes result := by
  induction picks generalizing a q p rows l post with
  | nil =>
    simp [walk] at ok
    subst p
    have same : l = z := Option.some.inj paid
    subst z
    cases layout with
    | done final => exact ⟨_,.done,.done,final⟩
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    cases layout with
    | @next _ _ left right _ t order src dst input output later =>
      simp only [walk] at ok
      split at ok
      · rename_i idle
        obtain ⟨r,step,rfl⟩ := extended ok
        obtain ⟨miss,eq⟩ := idle_row idle r.prices
        obtain ⟨result,steps,writes,kept⟩ := ih step tail (later (skipped b now k.id)) valid paid
        rw [eq] at steps
        exact ⟨result,.skip (left := left) (right := right) t order miss steps,
          .next (left := left) (right := right) t _ order writes,kept⟩
      · rename_i active
        split at ok
        · contradiction
        · rename_i pool v pricedHere
          split at ok
          · rename_i low
            obtain ⟨r,step,rfl⟩ := extended ok
            have seen := visible (k := k) (schedule step tail) fresh
            have miss := (decision active seen).trans (ite_eq_left low)
            obtain ⟨result,steps,writes,kept⟩ := ih step tail
              (later (skipped {b with quoted := setPrice q k.id v} now k.id))
              (fun x hx => valid x (List.mem_cons_of_mem _ hx)) paid
            rw [miss_row active low seen q] at steps
            exact ⟨result,.skip (left := left) (right := right) t order
              (fun eq => by cases miss.symm.trans eq) steps,
              .next (left := left) (right := right) t _ order writes,kept⟩
          · rename_i enough
            split at ok
            · obtain ⟨r,step,rfl⟩ := extended ok
              have seen := visible (k := k) (schedule step tail) fresh
              have hit := (decision active seen).trans (ite_eq_right enough)
              obtain ⟨mid,moved,rest⟩ := split_run (ops := transfers h (side k.id) (size b k) v)
                (more := r.ops) paid
              have read := valid ⟨a,side k.id,pool⟩ List.mem_cons_self l
              have direction : pool.cfg.baseInput = side k.id := read.dir
              have slice : TwammPool.Slice h.market {a with ledger := l} pool
                  {b with quoted := r.prices} k.id t :=
                ⟨read.snap,order,by rw [direction]; exact src,by rw [direction]; exact dst,
                  read.src.trans input,read.dst.trans output,by
                    change execute pool (size b k) 0 true = some (size b k,r.prices k.id)
                    rw [seen]
                    exact priced pricedHere⟩
              obtain ⟨result,steps,writes,kept⟩ := ih step tail
                (later (TwammPool.filled pool (b.order k.id) (b.state k.id) now v))
                (fun x hx => valid x (List.mem_cons_of_mem _ hx)) rest
              rw [← seen] at steps moved
              refine ⟨result,.fill (left := left) (right := right) t pool slice hit ?_ steps,
                .next (left := left) (right := right) t _ order writes,kept⟩
              rw [src,dst]
              exact moved
            · contradiction

/-- Replaying the generated requests in the original model agrees for
    successful settlement. This equality is intentionally conditional
    because the original model admits a route's payments immediately. -/
theorem replay (ok : prepare h allow b now side a = .ready p)
    (valid : Faithful h p.reads) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z) :
    TwammReplay.replay h a (p.entries.map Prod.fst) =
      (p.entries,some {p.overlay with ledger := z}) :=
  TwammReplay.reconstruct (trace ok valid paid)

private theorem rebase (now : Nat) (layout : IndexedLayout h b side picks rows post) :
    IndexedLayout h (opening h b now) side picks rows post := by
  induction layout with
  | done final => exact .done final
  | @next k rest left right _ t order src dst input output _ ih =>
    exact .next (left := left) (right := right) t order src dst input output ih

theorem indexed_commit (s : TwammTick.Snapshot b)
    (layout : IndexedLayout h b side (batch (opening h b now) now) rows post)
    (ok : prepare h allow b now side a = .ready p)
    (valid : Faithful h p.reads) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z) :
    let book := observed h b now p
    ∃ result, TwammPool.Batch h.market h.venue book now (batch book now) rows a result
        {p.overlay with ledger := z} ∧
      Applied h.venue (opening h b now) (batch book now) p.writes rows result ∧ post p.writes result := by
  obtain ⟨t,step,rfl,_⟩ := prepared ok
  have start : TwammTick.Snapshot (opening h b now) :=
    snapshot s h now (opening h b now).quoted
  have tvalid : Faithful h t.reads := valid
  have tmoved : Ledger.run h.market.auth a.ledger t.ops = some z := paid
  simp only [observed,unchanged,extend,List.nil_append]
  exact booked step (TwammTick.at_most_once start now).1 (rebase now layout) tvalid tmoved

theorem committed (s : TwammTick.Snapshot b)
    (layout : Layout h b side (batch (opening h b now) now) rows)
    (ok : prepare h allow b now side a = .ready p)
    (valid : Faithful h p.reads) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z) :
    let book := observed h b now p
    ∃ result, TwammPool.Batch h.market h.venue book now (batch book now) rows a result
        {p.overlay with ledger := z} ∧
      Applied h.venue (opening h b now) (batch book now) p.writes rows result := by
  obtain ⟨result,steps,writes,_⟩ := indexed_commit s (indexed layout) ok valid paid
  exact ⟨result,steps,writes⟩

theorem conservation (previous : Nat) {origin : Ledger.State n}
    (sound : SwapHistory.Sound h.market a) (bound : TwammPool.Bound h.market h.venue)
    (s : TwammTick.Snapshot b)
    (prior : TwammCustody.History h.venue origin rows a.ledger)
    (layout : Layout h b side (batch (opening h b now) now) rows)
    (ok : prepare h allow b now side a = .ready p)
    (valid : Faithful h p.reads) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z) :
    let final := (run h allow b now previous side a).published.pool
    ∃ result,
      Applied h.venue (opening h b now) (batch (observed h b now p) now) p.writes rows result ∧
      SwapHistory.Sound h.market final ∧
      TwammCustody.History h.venue origin result final.ledger ∧
      ∀ d, let asset := h.market.asset d
           let first := SwapHistory.book h.market.keys a.inventory d
           let last := SwapHistory.book h.market.keys final.inventory d
           BinLedger.assets last + TwammCustody.owed asset result =
             BinLedger.assets first + TwammCustody.owed asset rows ∧
           h.market.initial.balance asset h.market.vault * BinFees.scale +
             BinLedger.obligations last ≤ final.ledger.balance asset h.market.vault * BinFees.scale ∧
           final.ledger.balance asset h.venue.custody =
             origin.balance asset h.venue.custody + TwammCustody.owed asset result ∧
           final.ledger.supply asset = a.ledger.supply asset ∧
           ∀ i, i ≠ h.venue.custody → i ≠ h.venue.vault →
             final.ledger.balance asset i = a.ledger.balance asset i := by
  obtain ⟨result,steps,writes⟩ := committed s layout ok valid paid
  have snap : TwammTick.Snapshot (observed h b now p) := snapshot s h now p.prices
  obtain ⟨pool,tick⟩ := TwammPool.project sound .first bound (fun _ h => h) steps
  simp only [run,ok,paid]
  exact ⟨result,writes,(SwapHistory.preserved sound pool).1,
    TwammTick.history snap (fun _ h => h) prior tick,
    TwammPool.conservation sound bound snap prior steps⟩

theorem lookup {ws : List Write} {id : Nat} {s : Twamm.State}
    (unique : (ws.map Prod.fst).Nodup) (mem : (id,s) ∈ ws) : ws.lookup id = some s := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨i,x⟩ := w
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      simp
    · have ne : id ≠ i := by
        rintro rfl
        exact fresh (List.mem_map_of_mem (f := Prod.fst) (a := (id,s)) later)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
      exact ih tail later

theorem published_row (previous : Nat) (s : TwammTick.Snapshot b)
    (ok : prepare h allow b now side a = .ready p) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z)
    {id : Nat} {value : Twamm.State} (mem : (id,value) ∈ p.writes) :
    (run h allow b now previous side a).published.rows id = value := by
  have unique : (p.writes.map Prod.fst).Nodup := by
    rw [(generated s ok).2.1]
    exact (TwammTick.at_most_once (snapshot s h now p.prices) now).1
  simp [run,ok,paid,after,lookup unique mem]

theorem unselected_row (previous : Nat) (s : TwammTick.Snapshot b)
    (ok : prepare h allow b now side a = .ready p) {z : Ledger.State n}
    (paid : Ledger.run h.market.auth a.ledger p.ops = some z)
    {id : Nat} (miss : id ∉ (batch (observed h b now p) now).map Pick.id) :
    (run h allow b now previous side a).published.rows id = b.state id := by
  rw [← (generated s ok).2.1] at miss
  have absent : p.writes.lookup id = none := by
    apply List.lookup_eq_none_iff.mpr
    intro row mem
    exact bne_iff_ne.mpr (fun eq => miss (List.mem_map.mpr ⟨row,mem,eq.symm⟩))
  simp [run,ok,paid,after,absent]

/-- Settlement policy is used only at the boundary. Changing it cannot
    prevent later children from running, even if the first payment fails. -/
theorem admission (auth : Ledger.Admit n) :
    prepare {h with market := {h.market with auth := auth}} allow b now side a =
      prepare h allow b now side a := by
  let other := {h with market := {h.market with auth := auth}}
  have same (a : State n) (q : Prices) (ks : List Pick) :
      walk other allow (opening h b now) now side a q ks =
        walk h allow (opening h b now) now side a q ks := by
    induction ks generalizing a q with
    | nil => rfl
    | cons k ks ih =>
      simp only [walk,ih]
      rfl
  have body := same a (opening h b now).quoted (batch (opening h b now) now)
  unfold prepare
  dsimp only
  rw [← body]
  rfl

/-- Supplied venue status and prices are never the oracle for the tick. -/
theorem independent (venue : Bool) (prices : Prices) :
    prepare h allow {b with venue, quoted := prices} now side a =
      prepare h allow b now side a := by
  have probe : TwammReplay.probe {b with venue, quoted := prices} now = TwammReplay.probe b now :=
    congrArg (fun xs : List Pick => now == due b && xs.any (fun k => sized b k.id))
      (unchanged {b with venue := true} prices now)
  have start : opening h {b with venue, quoted := prices} now = opening h b now := by
    simp only [opening,probe]
  simp only [prepare,start,probe]

def Answered (xs : List Entry) : Prop := ∀ x ∈ xs, x.2.isSome = true

def Refused (xs : List Entry) : Prop :=
  ∃ prior call, Answered prior ∧ xs = prior ++ [(call,none)]

def Shape : Attempt n → Prop
  | .stopped es => Refused es
  | .ready plan => Answered plan.entries

private theorem extend_shape {es : List Entry} (ok : Answered es)
    {ops : List (Ledger.Op n)} {rs ws} {next : Attempt n} (more : Shape next) :
    Shape (prepend es ops rs ws next) := by
  have add {tail : List Entry} (later : Answered tail) : Answered (es ++ tail) := by
    intro x hx
    exact (List.mem_append.mp hx).elim (ok x) (later x)
  cases next with
  | stopped xs =>
    obtain ⟨prior,call,accepted,rfl⟩ := more
    exact ⟨es ++ prior,call,add accepted,(List.append_assoc _ _ _).symm⟩
  | ready p => exact add more

private theorem walk_shape : Shape (walk h allow b now side a q picks) := by
  induction picks generalizing a q with
  | nil => simp [walk,Shape,Answered]
  | cons k ks ih =>
    simp only [walk]
    split
    · exact extend_shape (by simp [Answered]) ih
    · split
      · exact ⟨[],quote b side k,by simp [Answered],rfl⟩
      · rename_i pool v _
        split
        · exact extend_shape (by simp [Answered]) ih
        · split
          · exact extend_shape (by simp [Answered]) ih
          · exact ⟨[(quote b side k,some (.amount v))],route b side k,by simp [Answered],rfl⟩

/-- A synchronous failure ends with exactly the first unanswered call.
    A rejected settlement follows an entirely answered child transcript. -/
theorem responses (h : Host n) (allow : Gate n) (b : Book) (now previous : Nat)
    (side : Nat → Bool) (a : State n) :
    let result := run h allow b now previous side a
    match result.status with
    | .childFailure => Refused result.entries
    | .settlementFailure | .committed => Answered result.entries := by
  have shape : Shape (prepare h allow b now side a) := by
    simp only [prepare]
    split
    · split
      · exact ⟨[],.config,by simp [Answered],rfl⟩
      · exact extend_shape (by simp [Answered]) walk_shape
    · exact walk_shape
  unfold run
  generalize prepare h allow b now side a = attempt at shape ⊢
  cases attempt with
  | stopped es => exact shape
  | ready p =>
    dsimp only
    cases Ledger.run h.market.auth a.ledger p.ops <;> exact shape

/-- Only an answered route contributes transfer instructions. Keep the
    argument and reply from that very entry, and preserve call order. -/
def effects (h : Host n) : Entry → List (Ledger.Op n)
  | (.route d input _,some (.amount paid)) => transfers h d input paid
  | _ => []

private theorem planned (ok : walk h allow b now side a q picks = .ready p) :
    p.ops = p.entries.flatMap (effects h) := by
  induction picks generalizing a q p with
  | nil => simp [walk] at ok; subst p; rfl
  | cons k ks ih =>
    simp only [walk] at ok
    split at ok
    · obtain ⟨t,step,rfl⟩ := extended ok
      exact ih (p := t) step
    · split at ok
      · contradiction
      · split at ok
        · obtain ⟨t,step,rfl⟩ := extended ok
          exact ih (p := t) step
        · split at ok
          · obtain ⟨t,step,rfl⟩ := extended ok
            simp only [extend,List.cons_append,List.nil_append,List.flatMap_cons,effects,
              quote,route,ih step]
          · contradiction

theorem queue (ok : prepare h allow b now side a = .ready p) :
    p.ops = p.entries.flatMap (effects h) := by
  obtain ⟨t,step,rfl,_⟩ := prepared ok
  simp only [extend,header]
  split <;> exact planned step

def routed : Entry → Bool
  | (.route ..,some (.amount _)) => true
  | _ => false

private theorem count (b : Book) (now : Nat) (side : Nat → Bool) (prices : Prices)
    (ks : List Pick) :
    ((ks.flatMap (TwammReplay.slice b now side prices)).filter routed).length =
      (ks.filter fun k => decide (action b now k.id = .swap)).length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_cons]
    cases act : action b now k.id <;>
      simp [TwammReplay.slice,List.filter_cons,routed,act,Nat.add_comm]

/-- Count the completed route calls. On an inactive tick the original
    counter is retained, so this compares against the batch count alone. -/
theorem processed_count (s : TwammTick.Snapshot b)
    (ok : prepare h allow b now side a = .ready p) :
    (p.entries.filter routed).length = processed (observed h b now p) now := by
  rw [(generated s ok).1]
  simp only [TwammReplay.calls,List.filter_append,List.length_append,count,processed]
  split <;> simp [routed]


end SoraSwap.TwammOnline
