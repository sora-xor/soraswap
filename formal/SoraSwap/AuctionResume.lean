/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionErrors

/-!
EpochAuction closes over several calls. A call evaluates the next price of
the grid, or the next two if the epoch has at most 32 rows, and stores its
place with the best price so far. The epoch stays active meanwhile. The
call after the last price tests the midpoint and closes the epoch. Every
other call leaves the epoch, its archive and all balances alone. The close
stores the same epoch as one uninterrupted search would. Submission and
cancellation both reject from the deadline on, so the rows are the same in
every call. Heap and gas are outside this model.
The table supplies the stored rows and scales faithfully.
-/
namespace SoraSwap.AuctionResume
open AuctionScan (Table Indexed)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (capacity)
open AuctionBook.Projection (Config Book slots nextIndex)
open Ledger AuctionClose
open AuctionClose.Projection (Grid Action blank legal count caps compute close)
open AuctionTotals.Projection (Pair Totals Record imbalance update sweep finish)
open AuctionErrors.Projection (Cause Side encode)

namespace Projection

def add (e : Epoch) (side : Int) (x : Slot) (a : Pair) : Pair :=
  if side = 1 ∧ x.limit ≥ e.tick then (a.1 + capacity e {x with bid := true}, a.2)
  else if side = 2 ∧ x.limit ≤ e.tick then (a.1, a.2 + capacity e {x with bid := false})
  else a

def rows (t : Table) (side : Side) (key stop : Nat) (e : Epoch) :
    Nat → Nat → Pair → Except Cause Pair
  | 0, _, a => .ok a
  | n+1, j, a =>
    if j ≥ stop then .ok a
    else match t.name j with
    | none => .error (.index j)
    | some id =>
      let x := t.slot id
      rows t side key stop e n (j+1)
        (if x.status = 1 ∧ (t.storedEpoch id).getD 0 = key then add e (side id) x a else a)

def totals (t : Table) (side : Side) (key stop : Nat) (e : Epoch) : Except Cause Totals :=
  match t.first with
  | none => .error .first
  | some first => (rows t side key stop e 64 first (0,0)).bind fun v =>
    .ok ⟨v.1, v.2, min v.1 v.2⟩

/-- The seven sweep fields. A tick above the grid means that every price
    has been evaluated. -/
structure Progress where
  tick : Nat
  best : Record

/-- `configure_epoch` opens every epoch here. -/
def start (g : Grid) : Progress := ⟨g.lower, ⟨0,0,0,0,0,0⟩⟩

def pass (read : Nat → Except Cause Totals) (g : Grid) (size : Nat) :
    Nat → Nat → Progress → Except Cause Progress
  | 0, _, p => .ok p
  | n+1, step, p =>
    if p.tick > g.upper ∨ (step > 0 ∧ (step + 1) * size > 64) then .ok p
    else (read p.tick).bind fun v =>
      pass read g size n (step+1) ⟨p.tick + g.spacing, update p.best p.tick v⟩

def settle (read : Nat → Except Cause Totals) (g : Grid) (w : Record) : Except Cause Epoch :=
  let steps := (w.last - w.first) / g.spacing / 2
  let fallback := Cache.store g w.first w.matched (w.bids, w.asks)
  if steps > 0 ∧ w.matched > 0 then
    let mid := w.first + steps * g.spacing
    (read mid).bind fun v =>
      if v.volume = w.matched ∧ imbalance v = w.gap then
        .ok (Cache.store g mid w.matched (v.bid, v.ask))
      else .ok fallback
  else .ok fallback

/-- What one call commits: its place in the grid, or the close. -/
structure Outcome where
  progress : Option Progress
  action : Action

def invoke (t : Table) (side : Side) (key stop active : Nat) (g : Grid) (p : Progress)
    (native : Bool) (status deadline now : Nat) (base quote : Bool) : Except Cause Outcome :=
  let read := fun tick => totals t side key stop (blank g tick)
  if status ≠ 1 then
    if native then .ok ⟨none,none,true⟩ else .error .inactive
  else if now < deadline then
    if native then .ok ⟨none,none,false⟩ else .error .early
  else if active = 0 then .ok ⟨none,some (blank g 0,now),native⟩
  else if base = false then .error .base
  else if quote = false then .error .quote
  else if p.tick ≤ g.upper then
    match t.first with
    | none => .error .first
    | some first => (pass read g (stop - first) 2 0 p).bind fun q => .ok ⟨some q,none,false⟩
  else (settle read g p.best).bind fun e => .ok ⟨none,some (e,now),native⟩

end Projection
open Projection

variable {g : Grid} {read : Nat → Totals} {p q : Progress} {size n k : Nat}

/-! ## Splitting the price search -/

private abbrev whole (read : Nat → Totals) (g : Grid) (n : Nat) (p : Progress) :=
  sweep (fun tick => some (read tick)) g n p.tick p.best

private theorem ended (past : p.tick > g.upper) : whole read g n p = some p.best := by
  cases n with
  | zero => rfl
  | succ n => simp [whole, sweep, past]

private def next (read : Nat → Totals) (g : Grid) (p : Progress) : Progress :=
  ⟨p.tick + g.spacing, update p.best p.tick (read p.tick)⟩

private theorem one (step : 0 < g.spacing) (more : p.tick ≤ g.upper) :
    whole read g (n+1) p = whole read g n (next read g p) := by
  by_cases last : p.tick = g.upper
  · rw [ended (p := next read g p) (by simp only [next]; omega)]
    simp [whole, sweep, last, next]
  · simp [whole, sweep, Nat.not_lt.mpr more, last, next]

/-- The place after k prices, with the totals stored for the best of them.
    Without any volume so far the record is still empty. -/
structure Reached (read : Nat → Totals) (g : Grid) (k : Nat) (p : Progress) : Prop where
  tick : p.tick = g.lower + k * g.spacing
  same : ∀ n, whole read g (k + n) (start g) = whole read g n p
  kept : 0 < p.best.matched → (read p.best.first).bid = p.best.bids ∧
    (read p.best.first).ask = p.best.asks
  idle : p.best.matched = 0 → p.best.first = 0 ∧ p.best.gap = 0 ∧ p.best.bids = 0 ∧
    p.best.asks = 0

theorem begun : Reached read g 0 (start g) :=
  ⟨by simp [start], fun n => by simp, fun h => absurd h (Nat.lt_irrefl 0),
    fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

private theorem stepped (step : 0 < g.spacing) (at_ : Reached read g k p)
    (more : p.tick ≤ g.upper) : Reached read g (k+1) (next read g p) where
  tick := by simp only [next, at_.tick, Nat.add_mul]; omega
  same n := by rw [show k + 1 + n = k + (n+1) by omega, at_.same, one step more]
  kept := by
    simp only [next, update]
    split
    · exact fun _ => ⟨rfl,rfl⟩
    · split <;> exact at_.kept
  idle := by
    simp only [next, update]
    split
    · rename_i better
      intro none_
      have := at_.idle
      dsimp only at none_
      omega
    · split <;> exact at_.idle

/-- How many prices one call evaluates for a book with this many rows. -/
def rate (size : Nat) : Nat := if 2 * size > 64 then 1 else 2

variable {reads : Nat → Except Cause Totals}

/-- A searching call evaluates its prices or reaches the end of the grid. -/
theorem pass_step (step : 0 < g.spacing) (total : ∀ i, reads i = .ok (read i))
    (at_ : Reached read g k p) (more : p.tick ≤ g.upper) :
    ∃ m q, pass reads g size 2 0 p = .ok q ∧ Reached read g (k+m) q ∧
      1 ≤ m ∧ (rate size ≤ m ∨ q.tick > g.upper) := by
  have s1 := stepped step at_ more
  have first : pass reads g size 2 0 p = pass reads g size 1 1 (next read g p) := by
    rw [pass, ite_eq_right (by omega), total]; rfl
  rw [first, pass]
  generalize next read g p = r at *
  split
  · rename_i stop
    refine ⟨1, r, rfl, s1, Nat.le_refl 1, ?_⟩
    rcases stop with past | ⟨_, large⟩
    · exact .inr past
    · exact .inl (by simp [rate, show 2 * size > 64 by omega])
  · rename_i go
    rw [total]
    refine ⟨2, next read g r, rfl, stepped step s1 (by omega), by omega, .inl ?_⟩
    unfold rate; split <;> omega

/-- The midpoint test of the last call selects the same epoch. -/
private theorem settled (total : ∀ i, reads i = .ok (read i)) (at_ : Reached read g k p) :
    ∃ e, settle reads g p.best = .ok e ∧
      finish (fun tick => some (read tick)) g p.best = some e := by
  by_cases empty : p.best.matched = 0
  · obtain ⟨first, _, bids, asks⟩ := at_.idle empty
    refine ⟨blank g 0, ?_, by simp [finish, empty]⟩
    simp [settle, empty, first, bids, asks, Cache.store, blank]
  have pos : p.best.matched > 0 := Nat.pos_of_ne_zero empty
  by_cases steps : (p.best.last - p.best.first) / g.spacing / 2 > 0
  · simp only [settle, finish, empty, steps, pos, and_self, ite_true, ite_false, total, bind,
      Option.bind, Except.bind]
    split <;> exact ⟨_, rfl, rfl⟩
  · simp only [settle, finish, empty, steps, false_and, ite_false]
    exact ⟨_, rfl, rfl⟩

/-- A place inside the grid has at most 63 prices behind it. -/
theorem inside (config : legal g) (at_ : Reached read g k p) :
    p.tick ≤ g.upper ↔ k < count g := by
  obtain ⟨_, order, step, exact_, _⟩ := config
  rw [at_.tick, count, Nat.lt_succ_iff, Nat.le_div_iff_mul_le step]
  omega

/-- Once every price is evaluated, the best record is that of one search. -/
private theorem complete (config : legal g) (at_ : Reached read g k p) (past : p.tick > g.upper) :
    sweep (fun tick => some (read tick)) g 64 g.lower ⟨0,0,0,0,0,0⟩ = some p.best := by
  obtain ⟨_, order, step, _, cap⟩ := id config
  -- More fuel than prices changes nothing.
  have grow (i n : Nat) : ∀ (x : Progress), g.upper < x.tick + n * g.spacing →
      whole read g (n + i) x = whole read g n x := by
    induction n with
    | zero => intro x far; rw [ended (by omega), ended (by omega)]
    | succ n ih =>
      intro x far
      by_cases over : x.tick > g.upper
      · rw [ended over, ended over]
      · rw [show n + 1 + i = (n + i) + 1 by omega, one step (by omega), one step (by omega)]
        exact ih _ (by simp only [next]; rw [Nat.add_mul] at far; omega)
  have room : g.upper < (start g).tick + 64 * g.spacing := by
    have := Nat.lt_div_mul_add step (a := g.upper - g.lower)
    have := Nat.mul_le_mul_right g.spacing cap
    simp only [count, Nat.add_mul, start] at this ⊢
    omega
  change whole read g 64 (start g) = _
  rw [← grow k 64 _ room, Nat.add_comm, at_.same, ended past]

/-! ## Reading the book -/

variable {N : Nat} {c : Config} {b : Book N} {origin initial : Ledger.State N}
  {P : Pool N} {t : Table} {side : Side} {key stop fuel j active status deadline now : Nat}
  {native base quote : Bool} {e : Epoch} {a v : Pair} {f : Cause}

private theorem refined
    (ok : AuctionErrors.Projection.rows t side key stop e fuel j a = .ok v) :
    rows t side key stop e fuel j a = .ok v := by
  induction fuel generalizing j a with
  | zero => exact ok
  | succ n ih =>
    unfold AuctionErrors.Projection.rows at ok
    unfold rows
    split
    · rename_i done; rw [ite_eq_left done] at ok; exact ok
    rename_i more
    rw [ite_eq_right more] at ok
    unfold AuctionErrors.Projection.visit at ok
    cases name : t.name j with
    | none => simp [name, Except.bind] at ok
    | some id =>
      simp only [name] at ok ⊢
      apply ih
      by_cases on : (t.slot id).status = 1
      · cases owner : t.hasOwner id with
        | false => simp [on, owner, Except.bind] at ok
        | true =>
          cases stored : t.storedEpoch id with
          | none => simp [on, owner, stored, Except.bind] at ok
          | some s =>
            by_cases same : s = key
            · simp only [on, owner, stored, same, ne_eq, not_true_eq_false, ite_false,
                Bool.true_eq_false] at ok
              simp only [Option.getD_some, same, and_self, ite_true, add, on]
              split at ok
              · rename_i yes; rw [ite_eq_left yes]; exact ok
              · rename_i no; rw [ite_eq_right no]
                split at ok
                · rename_i yes; rw [ite_eq_left yes]; exact ok
                · rename_i no; rw [ite_eq_right no]; exact ok
            · simpa [on, owner, stored, same, Except.bind] using ok
      · simpa [on, Except.bind] using ok

/-- Whenever the uninterrupted search can read its rows, a call reads the
    same totals. It needs fewer fields: an unreadable owner is no error. -/
theorem refines {v : Totals}
    (ok : AuctionErrors.Projection.totals t side key stop e = .ok v) :
    totals t side key stop e = .ok v := by
  unfold AuctionErrors.Projection.totals at ok
  unfold totals
  cases first : t.first with
  | none => simp [first] at ok
  | some i =>
    simp only [first] at ok ⊢
    cases h : AuctionErrors.Projection.rows t side key stop e 64 i (0,0) with
    | error x => simp [h, Except.bind] at ok
    | ok w => rw [refined h]; rw [h] at ok; exact ok

/-- The capacity of the live orders that accept a price, on either side. -/
def reader (g : Grid) (b : Book N) (tick : Nat) : Totals :=
  let bids := (caps (blank g tick) true (slots b)).sum
  let asks := (caps (blank g tick) false (slots b)).sum
  ⟨bids, asks, min bids asks⟩

/-- Every price reads exactly the live orders of a reachable book. -/
theorem agrees (history : AuctionBook.Reachable P c origin b initial)
    (indexed : Indexed t c b []) (tick : Nat) :
    totals t (encode t) c.epoch (nextIndex c b) (blank c.grid tick) =
      .ok (reader c.grid b tick) := by
  apply refines
  have erased := AuctionErrors.erase_totals (t := t) (side := encode t) (key := c.epoch)
    (stop := nextIndex c b) (e := blank c.grid tick)
  rw [AuctionErrors.normalized, AuctionTotals.summed history indexed] at erased
  cases h : AuctionErrors.Projection.totals t (encode t) c.epoch (nextIndex c b)
      (blank c.grid tick) with
  | error x => simp [h, Except.toOption] at erased
  | ok w => simpa [h, Except.toOption, reader] using erased

/-- The uninterrupted search chooses the mathematical optimum. -/
private theorem chooses (history : AuctionBook.Reachable P c origin b initial)
    (indexed : Indexed t c b []) :
    (sweep (fun tick => some (reader c.grid b tick)) c.grid 64 c.grid.lower ⟨0,0,0,0,0,0⟩).bind
      (finish (fun tick => some (reader c.grid b tick)) c.grid) =
      some (compute c.grid (slots b)) := by
  rw [← AuctionTotals.computed history indexed]
  refine AuctionTotals.substitute_totals (AuctionBook.safe history).grid fun i _ => ?_
  exact (AuctionTotals.summed history indexed).symm

private theorem height (indexed : Indexed t c b []) :
    ∃ first, t.first = some first ∧ nextIndex c b - first = b.rows.length :=
  ⟨c.first, indexed.first, by simp [nextIndex]⟩

/-- What a due call does to a nonempty book, wherever the search stands. It
    never fails. It stores a later place, or the epoch of a complete search. -/
theorem due (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (late : c.deadline ≤ now) (some_ : b.active ≠ 0)
    (at_ : Reached (reader c.grid b) c.grid k p) :
    (p.tick ≤ c.grid.upper → ∃ m q,
      invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
        true true = .ok ⟨some q, none, false⟩ ∧ Reached (reader c.grid b) c.grid (k+m) q ∧
      1 ≤ m ∧ (rate b.rows.length ≤ m ∨ q.tick > c.grid.upper)) ∧
    (p.tick > c.grid.upper →
      invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
        true true = .ok ⟨none, some (compute c.grid (slots b), now), native⟩) := by
  have grid := (AuctionBook.safe history).grid
  have total := agrees history indexed
  obtain ⟨first, opened, rows_⟩ := height indexed
  constructor
  · intro more
    obtain ⟨m, q, ran, place, large, all⟩ :=
      pass_step (size := b.rows.length) grid.2.2.1 total at_ more
    refine ⟨m, q, ?_, place, large, all⟩
    simp [invoke, Nat.not_lt.mpr late, some_, more, opened, rows_, ran, Except.bind]
  · intro past
    obtain ⟨e, ran, final⟩ := settled total at_
    have best := chooses history indexed
    rw [complete grid at_ past, Option.bind_some, final, Option.some.injEq] at best
    simp [invoke, Nat.not_lt.mpr late, some_, Nat.not_le.mpr past, ran, best, Except.bind]

/-- No order can enter, leave or change between two calls of one search. -/
theorem frozen (late : c.deadline ≤ now) {auth : Admit N} {s : Ledger.State N}
    {caller : Fin N} {paused : Bool} {id side amount limit : Nat} :
    AuctionBook.Projection.submit P c auth s b caller paused now id side amount limit = none ∧
    AuctionBook.Projection.cancel P c auth s b caller now id = none := by
  constructor
  · unfold AuctionBook.Projection.submit
    rw [ite_eq_right (by omega)]
  · unfold AuctionBook.Projection.cancel
    cases b.lookup id with
    | none => rfl
    | some x => simp [Nat.not_lt.mpr late]

/-- Whichever call writes the epoch, it writes the one `close` describes. -/
theorem written (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (at_ : Reached (reader c.grid b) c.grid k p) {out : Option Progress} {time : Nat} {disable : Bool}
    (ran : invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
      base quote = .ok ⟨out, some (e,time), disable⟩) :
    close c.grid (slots b) native 1 c.deadline now = some ⟨some (e,time),disable⟩ := by
  by_cases early : now < c.deadline
  · cases native <;> simp [invoke, early] at ran
  have late : c.deadline ≤ now := by omega
  by_cases empty : b.active = 0
  · have none_ := (AuctionBook.empty history).mp empty
    simp only [invoke, ne_eq, not_true_eq_false, ite_false, early, empty, ite_true, Except.ok.injEq,
      Outcome.mk.injEq, Action.mk.injEq, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨_, ⟨rfl, rfl⟩, rfl⟩ := ran
    simp [close, early, compute, none_]
  cases base with
  | false => simp [invoke, early, empty] at ran
  | true => cases quote with
    | false => simp [invoke, early, empty] at ran
    | true =>
      obtain ⟨search, final⟩ := due (native := native) history indexed late empty at_
      by_cases more : p.tick ≤ c.grid.upper
      · obtain ⟨_, _, went, _⟩ := search more
        rw [went] at ran
        simp at ran
      · rw [final (by omega)] at ran
        simp only [Except.ok.injEq, Outcome.mk.injEq, Action.mk.injEq, Option.some.injEq,
          Prod.mk.injEq] at ran
        obtain ⟨_, ⟨rfl, rfl⟩, rfl⟩ := ran
        simp [close, early]

/-- The vault covers every payout of the epoch the last call wrote. -/
theorem reserves (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (at_ : Reached (reader c.grid b) c.grid k p) {out : Option Progress} {time m : Nat}
    {disable : Bool} {final : Ledger.State N} {ys : List Slot}
    (ran : invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
      base quote = .ok ⟨out, some (e,time), disable⟩)
    (payments : History P e initial (slots b) final ys m) :
    held P e (origin.balance P.base P.vault) (origin.balance P.quote P.vault) final (pending e [] ys) ∧
    liveCount ys + m = b.active ∧ ys.length ≤ 64 :=
  AuctionBook.settled history (written history indexed at_ ran) payments

/-! ## Closing always succeeds -/

/-- A run of due calls at any later slots, by the trigger or by anyone. -/
inductive Calls (t : Table) (c : Config) (b : Book N) : Nat → Progress → Prop
  | opened : Calls t c b 0 (start c.grid)
  | more {i now : Nat} {native : Bool} {p q : Progress} (before : Calls t c b i p)
      (late : c.deadline ≤ now)
      (ran : invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
        true true = .ok ⟨some q, none, false⟩) : Calls t c b (i+1) q

/-- Where a run of searching calls stands. -/
theorem placed (history : AuctionBook.Reachable P c origin b initial)
    (indexed : Indexed t c b []) (some_ : b.active ≠ 0) (run : Calls t c b n p) :
    ∃ k, Reached (reader c.grid b) c.grid k p ∧
      (n = 0 ∨ (n - 1) * rate b.rows.length < count c.grid) ∧
      (n * rate b.rows.length ≤ k ∨ p.tick > c.grid.upper) := by
  have grid := (AuctionBook.safe history).grid
  induction run with
  | opened => exact ⟨0, begun, .inl rfl, .inl (by simp)⟩
  | @more i now native p q before late ran ih =>
    obtain ⟨k, at_, _, far⟩ := ih
    obtain ⟨search, final⟩ := due (native := native) history indexed late some_ at_
    by_cases more : p.tick ≤ c.grid.upper
    · obtain ⟨m, r, went, place, _, all⟩ := search more
      rw [went] at ran
      simp only [Except.ok.injEq, Outcome.mk.injEq, Option.some.injEq, and_true] at ran
      subst ran
      have := (inside grid at_).mp more
      have behind := far.resolve_right (by omega)
      refine ⟨k+m, place, .inr (by simpa using Nat.lt_of_le_of_lt behind this), ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [final (by omega)] at ran
      simp at ran

/-- The searching calls are at most the prices of the grid divided by the
    prices of one call, rounded up. The call after them, by anyone, closes
    the epoch with the optimum. -/
theorem closes (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (some_ : b.active ≠ 0) (run : Calls t c b n p) :
    (n = 0 ∨ (n - 1) * rate b.rows.length < count c.grid) ∧
    (count c.grid ≤ n * rate b.rows.length → ∀ now ≥ c.deadline, ∀ native,
      invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
        true true = .ok ⟨none, some (compute c.grid (slots b), now), native⟩) := by
  obtain ⟨k, at_, bound, far⟩ := placed history indexed some_ run
  refine ⟨bound, fun all now late native => ?_⟩
  refine (due (native := native) history indexed late some_ at_).2 ?_
  have := inside (AuctionBook.safe history).grid at_
  omega

/-- No grid and no book needs more than 65 calls. -/
theorem always (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (some_ : b.active ≠ 0) (run : Calls t c b n p) :
    n ≤ 64 ∧ (n = 64 → ∀ now ≥ c.deadline, ∀ native,
      invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
        true true = .ok ⟨none, some (compute c.grid (slots b), now), native⟩) := by
  obtain ⟨bound, last⟩ := closes history indexed some_ run
  obtain ⟨_, _, _, _, cap⟩ := (AuctionBook.safe history).grid
  unfold rate at bound last
  split at bound
  · rename_i large
    rw [ite_eq_left large] at last
    exact ⟨by omega, fun full => last (by omega)⟩
  · rename_i small
    rw [ite_eq_right small] at last
    exact ⟨by omega, fun full => last (by omega)⟩

/-- With at most 32 rows 33 calls are enough. -/
theorem quickly (history : AuctionBook.Reachable P c origin b initial) (indexed : Indexed t c b [])
    (some_ : b.active ≠ 0) (few : b.rows.length ≤ 32) (run : Calls t c b n p) :
    n ≤ 32 ∧ (n = 32 → ∀ now ≥ c.deadline, ∀ native,
      invoke t (encode t) c.epoch (nextIndex c b) b.active c.grid p native 1 c.deadline now
        true true = .ok ⟨none, some (compute c.grid (slots b), now), native⟩) := by
  obtain ⟨bound, last⟩ := closes history indexed some_ run
  obtain ⟨_, _, _, _, cap⟩ := (AuctionBook.safe history).grid
  rw [rate, ite_eq_right (by omega)] at bound last
  exact ⟨by omega, fun full => last (by omega)⟩

/-! ## Failures -/

theorem rows_error : rows t side key stop e fuel j a = .error f ↔
    ∃ u, j ≤ u ∧ u < stop ∧ u < j + fuel ∧ (∀ i, j ≤ i → i < u → (t.name i).isSome = true) ∧
      t.name u = none ∧ f = .index u := by
  induction fuel generalizing j a with
  | zero => simp [rows]; omega
  | succ m ih =>
    rw [rows]
    by_cases done : j ≥ stop
    · simp [done]; omega
    rw [ite_eq_right done]
    cases name : t.name j with
    | none =>
      simp only [Except.error.injEq]
      constructor
      · rintro rfl
        exact ⟨j, Nat.le_refl _, by omega, by omega, by omega, name, rfl⟩
      · rintro ⟨u, lo, _, _, before, _, rfl⟩
        by_cases eq : j = u
        · rw [eq]
        · have := before j (Nat.le_refl _) (by omega)
          simp [name] at this
    | some id =>
      simp only
      rw [ih]
      constructor
      · rintro ⟨u, lo, hi, room, before, missing, rfl⟩
        refine ⟨u, by omega, hi, by omega, ?_, missing, rfl⟩
        intro i a z
        by_cases eq : i = j
        · simp [eq, name]
        · exact before i (by omega) z
      · rintro ⟨u, lo, hi, room, before, missing, rfl⟩
        have ne : j ≠ u := by rintro rfl; simp [name] at missing
        exact ⟨u, by omega, hi, by omega, fun i a z => before i (by omega) z, missing, rfl⟩

/-- The stored index lacks the epoch's first row number, or a row. The error
    always names the first one that is missing. -/
def Missing (t : Table) (stop : Nat) (f : Cause) : Prop :=
  (t.first = none ∧ f = .first) ∨ ∃ first u, t.first = some first ∧ first ≤ u ∧ u < stop ∧
    u < first + 64 ∧ (∀ i, first ≤ i → i < u → (t.name i).isSome = true) ∧
    t.name u = none ∧ f = .index u

/-- The price, the sides and the epoch compared have no influence. -/
theorem totals_error : totals t side key stop e = .error f ↔ Missing t stop f := by
  unfold totals Missing
  cases first : t.first with
  | none =>
    simp only [Except.error.injEq, true_and, reduceCtorEq, false_and, exists_false, or_false]
    exact eq_comm
  | some i =>
    simp only [reduceCtorEq, false_and, Option.some.injEq, false_or, exists_and_left,
      exists_eq_left']
    rw [← rows_error (side := side) (key := key) (e := e) (a := (0,0))]
    cases rows t side key stop e 64 i (0,0) <;> simp [Except.bind]

/-- Every way a call can fail, in the order in which the checks run. The
    closing call reads the rows only if there is a midpoint to test. -/
def Reason (t : Table) (stop active : Nat) (g : Grid) (p : Progress) (native : Bool)
    (status deadline now : Nat) (base quote : Bool) (f : Cause) : Prop :=
  if status ≠ 1 then native = false ∧ f = .inactive
  else if now < deadline then native = false ∧ f = .early
  else if active = 0 then False
  else if base = false then f = .base
  else if quote = false then f = .quote
  else (p.tick ≤ g.upper ∨
    ((p.best.last - p.best.first) / g.spacing / 2 > 0 ∧ p.best.matched > 0)) ∧ Missing t stop f

theorem fails : invoke t side key stop active g p native status deadline now base quote = .error f ↔
    Reason t stop active g p native status deadline now base quote f := by
  unfold invoke Reason
  dsimp only
  split
  · cases native <;> simp [eq_comm]
  split
  · cases native <;> simp [eq_comm]
  split
  · simp
  split
  · simp [eq_comm]
  split
  · simp [eq_comm]
  have reason (tick : Nat) (f : Cause) := totals_error (t := t) (side := side) (key := key)
    (stop := stop) (e := blank g tick) (f := f)
  split
  · rename_i more
    rw [← reason p.tick f]
    simp only [more, true_or, true_and]
    cases first : t.first with
    | none => simp [totals, first]
    | some i =>
      dsimp only
      rw [pass, ite_eq_right (by omega)]
      cases h : totals t side key stop (blank g p.tick) with
      | error x => simp [Except.bind]
      | ok v =>
        -- One readable price means that every price is readable.
        have fine (tick : Nat) : ∃ w, totals t side key stop (blank g tick) = .ok w := by
          cases w : totals t side key stop (blank g tick) with
          | ok w => exact ⟨_, rfl⟩
          | error x =>
            have := (reason p.tick x).mpr ((reason tick x).mp w)
            simp [h] at this
        obtain ⟨w, ok⟩ := fine (p.tick + g.spacing)
        simp only [Except.bind, pass, ok, reduceCtorEq, iff_false]
        by_cases stop_ : p.tick + g.spacing > g.upper ∨ 0 + 1 > 0 ∧ (0 + 1 + 1) * (stop - i) > 64
        · rw [ite_eq_left stop_]; simp
        · rw [ite_eq_right stop_]; simp
  · rename_i past
    by_cases mid : (p.best.last - p.best.first) / g.spacing / 2 > 0 ∧ p.best.matched > 0
    · rw [← reason (p.best.first + (p.best.last - p.best.first) / g.spacing / 2 * g.spacing) f,
        settle, ite_eq_left mid]
      simp only [mid, and_self, or_true, true_and]
      cases totals t side key stop (blank g (p.best.first +
          (p.best.last - p.best.first) / g.spacing / 2 * g.spacing)) with
      | error x => simp [Except.bind]
      | ok v =>
        by_cases hit : v.volume = p.best.matched ∧ imbalance v = p.best.gap <;>
          simp [Except.bind, hit]
    · rw [settle, ite_eq_right mid]
      simp only [past, mid, or_self, false_and, Except.bind, reduceCtorEq]

end SoraSwap.AuctionResume
