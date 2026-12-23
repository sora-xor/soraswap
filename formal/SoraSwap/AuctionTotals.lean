/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionScan

/-!
Both bounded loops of EpochAuction.compute_clearing. The first index
and every order name, status and epoch are read from the archived table.
The outer loop uses physical prices and the stored extrema. Host scale
queries and representable arithmetic are assumed. See AUCTION_TOTALS.md.
-/
namespace SoraSwap.AuctionTotals

open AuctionScan (Table Indexed)
open AuctionBook.Projection (Book Row Config slots nextIndex)
open AuctionSettlement (Slot Epoch)
open AuctionSettlement.Projection (capacity crosses)
open AuctionClose (Pool)
open AuctionClose.Projection
open Ledger (State)
open AuctionClose

namespace Projection

abbrev Pair := Nat × Nat

def visit (t : Table) (key : Nat) (e : Epoch) (j : Nat) (acc : Pair) : Option Pair := do
  let id ← t.name j
  let x := t.slot id
  if x.status ≠ 1 then return acc
  let stored ← t.epoch id
  if stored ≠ key ∨ crosses e x = false then return acc
  let v := capacity e x
  if x.bid then return (acc.1 + v, acc.2)
  else return (acc.1, acc.2 + v)

def rows (t : Table) (key stop : Nat) (e : Epoch) : Nat → Nat → Pair → Option Pair
  | 0, _, acc => some acc
  | n+1, j, acc =>
    if j ≥ stop then some acc
    else (visit t key e j acc).bind (rows t key stop e n (j+1))

structure Totals where
  bid : Nat
  ask : Nat
  volume : Nat

def totals (t : Table) (key stop : Nat) (e : Epoch) : Option Totals := do
  let first ← t.first
  let (bid, ask) ← rows t key stop e 64 first (0,0)
  return ⟨bid, ask, min bid ask⟩

structure Record where
  first : Nat
  last : Nat
  matched : Nat
  gap : Nat
  bids : Nat
  asks : Nat

def imbalance (v : Totals) := if v.bid ≥ v.ask then v.bid - v.ask else v.ask - v.bid

def update (w : Record) (tick : Nat) (v : Totals) : Record :=
  if v.volume > w.matched ∨ (v.volume = w.matched ∧ imbalance v < w.gap) then
    ⟨tick,tick,v.volume,imbalance v,v.bid,v.ask⟩
  else if v.volume = w.matched ∧ imbalance v = w.gap then {w with last := tick}
  else w

def sweep (read : Nat → Option Totals) (g : Grid) : Nat → Nat → Record → Option Record
  | 0, _, w => some w
  | n+1, tick, w => do
    if tick > g.upper then return w
    let v ← read tick
    let best := update w tick v
    if tick = g.upper then return best
    sweep read g n (tick + g.spacing) best

def finish (read : Nat → Option Totals) (g : Grid) (w : Record) : Option Epoch := do
  if w.matched = 0 then return blank g 0
  let steps := (w.last - w.first) / g.spacing / 2
  if steps > 0 then
    let mid := w.first + steps * g.spacing
    let v ← read mid
    if v.volume = w.matched ∧ imbalance v = w.gap then
      return Cache.store g mid w.matched (v.bid, v.ask)
  return Cache.store g w.first w.matched (w.bids, w.asks)

def clearing (t : Table) (key stop : Nat) (g : Grid) : Option Epoch :=
  let read := fun tick => totals t key stop (blank g tick)
  (sweep read g 64 g.lower ⟨0,0,0,0,0,0⟩).bind (finish read g)

def invoke (t : Table) (key stop active : Nat) (g : Grid) (native : Bool)
    (status deadline now : Nat) : Option Action := do
  if status ≠ 1 then
    if native then return ⟨none,true⟩ else none
  else if now < deadline then
    if native then return ⟨none,false⟩ else none
  else
    let e ← if active = 0 then some (blank g 0) else clearing t key stop g
    return ⟨some (e,now),native⟩

end Projection

open Projection

variable {t : Table} {key stop fuel j i id active status deadline now : Nat}
  {e : Epoch} {g : Grid} {native : Bool} {acc : Pair}

def Readable (t : Table) (j : Nat) :=
  ∃ id, t.name j = some id ∧
    ((t.slot id).status = 1 → t.hasOwner id = true ∧ (t.storedEpoch id).isSome)

theorem visit_ok : (visit t key e j acc).isSome = true ↔ Readable t j := by
  cases atJ : t.name j with
  | none => simp [Readable, visit, atJ]
  | some k =>
    by_cases live : (t.slot k).status = 1
    · cases has : t.hasOwner k <;> cases stored : t.storedEpoch k <;>
        simp [Readable, visit, atJ, live, AuctionScan.Table.epoch, has, stored] <;>
        split <;> try rfl
      split <;> rfl
    · simp [Readable, visit, atJ, live]

/-- Inactive rows need no owner/epoch read. A different stored epoch
    excludes an active row without making the call fail. -/
theorem foreign (atJ : t.name j = some id) (valid : t.epoch id = some i) (different : i ≠ key) :
    visit t key e j acc = some acc := by
  by_cases live : (t.slot id).status = 1 <;> simp [visit, atJ, valid, different, live]

theorem rows_ok : (rows t key stop e fuel j acc).isSome = true ↔
    ∀ u, j ≤ u → u < stop → u < j + fuel → Readable t u := by
  induction fuel generalizing j acc with
  | zero => simp [rows]; omega
  | succ n ih =>
    by_cases done : j ≥ stop
    · simp [rows, done]; omega
    rw [rows, ite_eq_right done]
    cases checked : visit t key e j acc with
    | none =>
      have unreadable : ¬Readable t j := by rw [← visit_ok (key := key) (e := e) (acc := acc), checked]; simp
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => unreadable (h j (by omega) (by omega) (by omega))
    | some more =>
      have first := (visit_ok (key := key) (e := e) (acc := acc) (t := t) (j := j)).mp (by simp [checked])
      rw [Option.bind_some, ih]
      constructor
      · intro all u lo hi bound
        by_cases eq : j = u
        · exact eq ▸ first
        · exact all u (by omega) hi (by omega)
      · exact fun all u lo hi bound => all u (by omega) hi (by omega)


theorem totals_ok : (totals t key stop e).isSome = true ↔
    ∃ first, t.first = some first ∧
      ∀ u, first ≤ u → u < stop → u < first + 64 → Readable t u := by
  cases first : t.first with
  | none => simp [totals, first]
  | some start =>
    simp only [totals, first, bind, Option.bind, Option.some.injEq]
    conv => rhs; simp
    rw [← rows_ok (key := key) (e := e) (acc := (0,0))]
    cases rows t key stop e 64 start (0,0) <;> rfl

variable {n : Nat} {c : Config} {b : Book n} {origin initial : State n} {p : Pool n}

private theorem row_eq {x : Row n} (name : t.name j = some x.id)
    (epoch : t.epoch x.id = some key) (slot : t.slot x.id = x.slot) :
    visit t key e j acc =
      some (acc.1 + (caps e true [x.slot]).sum, acc.2 + (caps e false [x.slot]).sum) := by
  simp only [visit, name, bind, Option.bind, slot, epoch, caps, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  by_cases live : x.slot.status = 1
  · cases x.slot.bid <;> cases crosses e x.slot <;> simp [live]
  · simp [live]

private theorem row_sums (xs : List (Row n))
    (indexed : ∀ i x, xs[i]? = some x → t.name (j+i) = some x.id ∧
      t.epoch x.id = some key ∧ t.slot x.id = x.slot)
    (bound : xs.length ≤ fuel) (endAt : stop = j + xs.length) :
    rows t key stop e fuel j acc = some (acc.1 + (caps e true (xs.map Row.slot)).sum,
      acc.2 + (caps e false (xs.map Row.slot)).sum) := by
  induction xs generalizing fuel j acc with
  | nil =>
    cases fuel <;> simp [caps, rows, endAt]
  | cons a xs ih =>
    cases fuel with
    | zero => simp at bound
    | succ m =>
      simp only [List.length_cons] at bound endAt
      obtain ⟨atJ, epoch, slot⟩ := indexed 0 a rfl
      rw [Nat.add_zero] at atJ
      have rest : ∀ i x, xs[i]? = some x → t.name (j+1+i) = some x.id ∧
          t.epoch x.id = some key ∧ t.slot x.id = x.slot := by
        intro i x h
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using indexed (i+1) x h
      rw [rows, ite_eq_right (show ¬j ≥ stop by omega), row_eq (x := a) atJ epoch slot,
        Option.bind_some, ih rest (fuel := m) (by omega) (by omega)]
      simp [caps, Nat.add_assoc]

theorem summed (history : AuctionBook.Reachable p c origin b initial)
    (indexed : Indexed t c b []) :
    totals t c.epoch (nextIndex c b) e =
      some ⟨(caps e true (slots b)).sum, (caps e false (slots b)).sum,
        min (caps e true (slots b)).sum (caps e false (slots b)).sum⟩ := by
  have size : b.rows.length ≤ 64 := by simpa [slots] using (AuctionBook.ready history).1
  have read := row_sums (t := t) (key := c.epoch) (e := e) (acc := (0,0))
    (stop := nextIndex c b) (j := c.first) b.rows
    (by simpa [AuctionEpoch.current] using indexed.rows) size rfl
  simp [totals, indexed.first, read, slots]


private def value (b : Clearing.Book) : Totals := ⟨b.bids.sum,b.asks.sum,Clearing.volume b⟩

private theorem gap_eq (u : Clearing.Book) : imbalance (value u) = Clearing.gap u := by
  have dist (v : Totals) : imbalance v = v.bid - v.ask + (v.ask - v.bid) := by
    unfold imbalance
    split <;> omega
  exact dist (value u)

private abbrev toPrice (g : Grid) := Clearing.price g.lower g.spacing

/-- A zero-volume record need not remember its first endpoint. The contract
    initializes that field to zero, whereas index zero denotes the lower tick. -/
private def Same (g : Grid) (w : Record) (r : Clearing.Best × Nat × Nat) :=
  w.matched = r.1.amount ∧ w.gap = r.1.imbalance ∧
  (0 < w.matched → w.first = toPrice g r.1.lo ∧ w.last = toPrice g r.1.hi ∧
    (w.bids, w.asks) = r.2)

variable {xs : List Slot} {w : Record} {read : Nat → Option Totals}

private theorem advance {f : Nat → Clearing.Book} (same : Same g w (Cache.scan f i)) :
    Same g (update w (toPrice g i) (value (f i))) (Cache.scan f (i+1)) := by
  have better : ((value (f i)).volume > w.matched ∨
      (value (f i)).volume = w.matched ∧ imbalance (value (f i)) < w.gap) ↔
      Clearing.Better (f i) (Cache.scan f i).1 := by
    rw [same.1, same.2.1, gap_eq]
    rfl
  have tie : ((value (f i)).volume = w.matched ∧ imbalance (value (f i)) = w.gap) ↔
      Clearing.Tie (f i) (Cache.scan f i).1 := by
    rw [same.1, same.2.1, gap_eq]
    rfl
  rw [Cache.scan, update, Clearing.update]
  simp only [better, tie]
  by_cases wins : Clearing.Better (f i) (Cache.scan f i).1
  · simp only [wins, ite_true, Same, gap_eq]
    exact ⟨rfl,trivial,fun _ => ⟨trivial,trivial,rfl⟩⟩
  simp only [wins, ite_false]
  split
  · refine ⟨same.1, same.2.1, ?_⟩
    intro pos
    obtain ⟨first, _, cached⟩ := same.2.2 pos
    exact ⟨first, rfl,cached⟩
  · exact same

private theorem outer (legalGrid : legal g)
    (atGrid : ∀ k, read (toPrice g k) = some (value (book g xs k)))
    (live : i < count g) (room : count g ≤ i + fuel)
    (same : Same g w (Cache.scan (book g xs) i)) :
    ∃ final, sweep read g fuel (toPrice g i) w = some final ∧
      Same g final (Cache.scan (book g xs) (count g)) := by
  obtain ⟨_, ordered, step, aligned, cap⟩ := legalGrid
  have grid := Clearing.grid g.lower g.upper g.spacing step ordered (Nat.dvd_of_mod_eq_zero aligned) cap
  have endAt : toPrice g (count g - 1) = g.upper := grid.2.1
  induction fuel generalizing i w with
  | zero => omega
  | succ n ih =>
    have bounded : ¬toPrice g i > g.upper := Nat.not_lt.mpr ((grid.2.2 i).mp live)
    have next := advance same
    simp only [sweep, bounded, ite_false, atGrid, bind, Option.bind]
    by_cases upper : toPrice g i = g.upper
    · have last : i + 1 = count g := by
        have eq : i = count g - 1 := Nat.eq_of_mul_eq_mul_right step
          (Nat.add_left_cancel (upper.trans endAt.symm))
        omega
      rw [last] at next
      exact ⟨_, by simp [upper], next⟩
    · have more : i + 1 < count g := by
        have diff : i ≠ count g - 1 := fun eq => upper (eq ▸ endAt)
        omega
      have price : toPrice g i + g.spacing = toPrice g (i+1) := by
        simp [toPrice, Clearing.price, Nat.add_mul, Nat.add_assoc]
      rw [ite_eq_right upper, price]
      exact ih more (by omega) next


private theorem final_eq (legalGrid : legal g)
    (atGrid : ∀ k, read (toPrice g k) = some (value (book g xs k)))
    (same : Same g w (Cache.scan (book g xs) (count g))) :
    finish read g w = some (Cache.read g xs) := by
  let f := book g xs
  generalize h : Cache.scan (book g xs) (count g) = best at same
  unfold Cache.read
  dsimp only
  rw [h]
  by_cases zero : w.matched = 0
  · simp [finish, zero, ← same.1]
  obtain ⟨lo, hi, pair⟩ := same.2.2 (Nat.pos_of_ne_zero zero)
  have nz : best.1.amount ≠ 0 := same.1 ▸ zero
  have center := Clearing.midpoint g.lower g.spacing best.1 legalGrid.2.2.1
  let steps := (toPrice g best.1.hi - toPrice g best.1.lo) / g.spacing / 2
  have mid : toPrice g best.1.lo + steps * g.spacing = toPrice g (Clearing.middle best.1) := center
  let atMid := f (Clearing.middle best.1)
  have check : ((value atMid).volume = best.1.amount ∧ imbalance (value atMid) = best.1.imbalance) ↔
      Clearing.Tie atMid best.1 := by rw [gap_eq]; rfl
  have readMid : read (toPrice g best.1.lo + steps * g.spacing) = some (value atMid) :=
    mid.symm ▸ atGrid (Clearing.middle best.1)
  unfold finish
  rw [ite_eq_right zero, lo, hi, same.1, same.2.1, pair, ite_eq_right nz]
  let fallback := Cache.store g (toPrice g best.1.lo) best.1.amount best.2
  let midTick := toPrice g best.1.lo + steps * g.spacing
  change (if steps > 0 then (read midTick).bind fun v =>
      if v.volume = best.1.amount ∧ imbalance v = best.1.imbalance then
        some (Cache.store g midTick best.1.amount (v.bid,v.ask)) else some fallback
    else some fallback) =
    some (if steps > 0 ∧ Clearing.Tie atMid best.1 then
        Cache.store g midTick best.1.amount (Cache.totals atMid) else fallback)
  change read midTick = some (value atMid) at readMid
  by_cases test : steps > 0
  · simp only [test, ite_true, readMid, Option.bind, check, true_and]
    by_cases hit : Clearing.Tie atMid best.1
    · simp only [hit, ite_true]; rfl
    · simp only [hit, ite_false]
  · simp only [test, ite_false, false_and]

/-- With a faithful snapshot of a reachable book, every actual table read
    succeeds and the bounded physical scan returns the mathematical choice. -/
theorem computed (history : AuctionBook.Reachable p c origin b initial)
    (indexed : Indexed t c b []) :
    clearing t c.epoch (nextIndex c b) c.grid = some (compute c.grid (slots b)) := by
  let read := fun tick => totals t c.epoch (nextIndex c b) (blank c.grid tick)
  have grid := (AuctionBook.safe history).grid
  have reads (k : Nat) :
      read (toPrice c.grid k) = some (value (book c.grid (slots b) k)) := summed history indexed
  have initialSame :
      Same c.grid ⟨0,0,0,0,0,0⟩ (Cache.scan (book c.grid (slots b)) 0) := by
    simp [Same, Cache.scan]
  obtain ⟨w, ok, same⟩ := outer (fuel := 64) grid reads (by simp [count])
    (by simpa using grid.2.2.2.2) initialSame
  have zero : toPrice c.grid 0 = c.grid.lower := by simp [toPrice, Clearing.price]
  rw [zero] at ok
  change (sweep read c.grid 64 c.grid.lower ⟨0,0,0,0,0,0⟩).bind (finish read c.grid) = _
  rw [ok, Option.bind_some, final_eq grid reads same, read_eq grid]

theorem closed (history : AuctionBook.Reachable p c origin b initial)
    (indexed : Indexed t c b []) :
    invoke t c.epoch (nextIndex c b) b.active c.grid native status c.deadline now =
      close c.grid (slots b) native status c.deadline now := by
  by_cases empty : b.active = 0
  · have none := (AuctionBook.empty history).mp empty
    simp [invoke, close, empty, compute, none, pure]
  · simp [invoke, close, empty, computed history indexed, pure]

theorem from_book (history : AuctionBook.Reachable p c origin b initial) :
    invoke (AuctionScan.table c b []) c.epoch (nextIndex c b) b.active c.grid native status
      c.deadline now = close c.grid (slots b) native status c.deadline now :=
  closed history (AuctionScan.indexed history)


/-- A close writing an epoch from the raw table suffices for the reserve
    proof. No successful scan or independently selected winner is assumed. -/
theorem reserves (history : AuctionBook.Reachable p c origin b initial)
    (indexed : Indexed t c b []) {time k : Nat} {disable : Bool}
    {final : State n} {ys : List Slot}
    (written : invoke t c.epoch (nextIndex c b) b.active c.grid native 1 c.deadline now =
      some ⟨some (e,time),disable⟩)
    (payments : History p e initial (slots b) final ys k) :
    held p e (origin.balance p.base p.vault) (origin.balance p.quote p.vault) final (pending e [] ys) ∧
    liveCount ys + k = b.active ∧ ys.length ≤ 64 := by
  rw [closed history indexed] at written
  exact AuctionBook.settled history written payments

private theorem sweep_ok (all : ∀ tick, (read tick).isSome = true) :
    (sweep read g fuel i w).isSome = true := by
  induction fuel generalizing i w with
  | zero => rfl
  | succ n ih =>
    rw [sweep]
    by_cases past : i > g.upper
    · simp [past]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (all i)
    simp only [past, ite_false, hv, bind, Option.bind]
    split
    · rfl
    · exact ih

private theorem finish_ok (all : ∀ tick, (read tick).isSome = true) :
    (finish read g w).isSome = true := by
  unfold finish
  split
  · rfl
  dsimp only
  split
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (all (w.first + ((w.last-w.first) / g.spacing / 2) * g.spacing))
    simp only [hv, bind, Option.bind]
    split <;> rfl
  · rfl

/-- On an arbitrary table a due, nonempty close fails precisely when the
    first index or a required row read is missing. No reachable-book premise.
    A malformed epoch longer than the loop budget reads only its first 64. -/
theorem clearing_ok (ordered : g.lower ≤ g.upper) :
    (clearing t key stop g).isSome = true ↔
      ∃ first, t.first = some first ∧
        ∀ u, first ≤ u → u < stop → u < first + 64 → Readable t u := by
  let read := fun tick => totals t key stop (blank g tick)
  change ((sweep read g 64 g.lower ⟨0,0,0,0,0,0⟩).bind (finish read g)).isSome = true ↔ _
  constructor
  · intro ok
    apply (totals_ok (key := key) (e := blank g g.lower)).mp
    change (read g.lower).isSome = true
    cases hr : read g.lower with
    | some => rfl
    | none =>
      rw [show 64 = 63+1 from rfl, sweep, ite_eq_right (Nat.not_lt.mpr ordered)] at ok
      simp [hr] at ok
  · intro readable
    have all (tick : Nat) : (read tick).isSome = true := totals_ok.mpr readable
    obtain ⟨win, hw⟩ := Option.isSome_iff_exists.mp
      (sweep_ok (g := g) (fuel := 64) (i := g.lower) (w := ⟨0,0,0,0,0,0⟩) all)
    rw [hw, Option.bind_some]
    exact finish_ok all

theorem due_ok (ordered : g.lower ≤ g.upper) (due : deadline ≤ now) :
    (invoke t key stop active g native 1 deadline now).isSome = true ↔
      active = 0 ∨ ∃ first, t.first = some first ∧
        ∀ u, first ≤ u → u < stop → u < first + 64 → Readable t u := by
  rw [← clearing_ok (key := key) ordered]
  by_cases empty : active = 0
  · simp [invoke, empty, Nat.not_lt.mpr due]
  · cases read : clearing t key stop g <;> simp [invoke, read, empty, Nat.not_lt.mpr due]

/-- Before iteration i, every positive first/last endpoint came from a
    previously visited price. This holds for arbitrary helper replies. -/
private def Fits (g : Grid) (i : Nat) (w : Record) :=
  0 < w.matched → ∃ lo hi, lo ≤ hi ∧ hi < i ∧ hi < count g ∧
    w.first = toPrice g lo ∧ w.last = toPrice g hi

private theorem fits_update (h : Fits g i w) (atGrid : i < count g) (v : Totals) :
    Fits g (i+1) (update w (toPrice g i) v) := by
  unfold update
  split
  · exact fun _ => ⟨i,i,Nat.le_refl _, Nat.lt_succ_self _, atGrid, rfl,rfl⟩
  split
  · intro pos
    obtain ⟨lo,hi,le,visited,_,first,_⟩ := h pos
    exact ⟨lo,i,by omega,Nat.lt_succ_self _,atGrid,first,rfl⟩
  intro pos
  obtain ⟨lo,hi,le,visited,bound,first,last⟩ := h pos
  exact ⟨lo,hi,le,by omega,bound,first,last⟩

variable {other : Nat → Option Totals}

private theorem same_finish (grid : legal g)
    (agree : ∀ k < count g, read (toPrice g k) = other (toPrice g k))
    (fits : Fits g i w) : finish read g w = finish other g w := by
  by_cases empty : w.matched = 0
  · simp [finish, empty]
  obtain ⟨lo,hi,le,_,bound,first,last⟩ := fits (Nat.pos_of_ne_zero empty)
  let pair : Clearing.Best := ⟨lo,hi,0,0⟩
  have k : Clearing.middle pair < count g := by
    have small := Nat.div_le_self (hi-lo) 2
    simp only [Clearing.middle,pair]
    omega
  have mid : read (w.first + (w.last - w.first) / g.spacing / 2 * g.spacing) =
      other (w.first + (w.last - w.first) / g.spacing / 2 * g.spacing) := by
    have eq := Clearing.midpoint g.lower g.spacing pair grid.2.2.1
    change toPrice g lo + (toPrice g hi - toPrice g lo) / g.spacing / 2 * g.spacing =
      toPrice g (Clearing.middle pair) at eq
    rw [first,last,eq]
    exact agree _ k
  simp only [finish, mid]

private theorem same_sweep (grid : legal g)
    (agree : ∀ k < count g, read (toPrice g k) = other (toPrice g k))
    (fits : Fits g i w) :
    (sweep read g fuel (toPrice g i) w).bind (finish read g) =
    (sweep other g fuel (toPrice g i) w).bind (finish other g) := by
  induction fuel generalizing i w with
  | zero => exact same_finish grid agree fits
  | succ n ih =>
    by_cases past : toPrice g i > g.upper
    · simp [sweep, past, same_finish grid agree fits]
    have valid := Clearing.grid g.lower g.upper g.spacing grid.2.2.1 grid.2.1
      (Nat.dvd_of_mod_eq_zero grid.2.2.2.1) grid.2.2.2.2
    have inRange : i < count g := (valid.2.2 i).mpr (Nat.le_of_not_gt past)
    simp only [sweep, past, ite_false, agree i inRange]
    cases reply : other (toPrice g i) with
    | none => rfl
    | some v =>
      have next := fits_update fits inRange v
      have price : toPrice g i + g.spacing = toPrice g (i+1) := by
        simp [toPrice, Clearing.price, Nat.add_mul, Nat.add_assoc]
      simp only [bind, Option.bind_some, price]
      by_cases atEnd : toPrice g i = g.upper
      · rw [atEnd] at next
        simp only [atEnd, ↓reduceIte]
        exact same_finish grid agree next
      · simp only [atEnd, ↓reduceIte]
        exact ih next

/-- A side-effect-free replacement needs agreement only at the finitely
    many grid prices. A failed read must be preserved, including on malformed
    snapshots. Each call uses the same fixed inputs. -/
theorem substitute_totals (grid : legal g)
    (agree : ∀ k < count g, read (Clearing.price g.lower g.spacing k) =
      totals t key stop (blank g (Clearing.price g.lower g.spacing k))) :
    (sweep read g 64 g.lower ⟨0,0,0,0,0,0⟩).bind (finish read g) =
      clearing t key stop g := by
  have start : Fits g 0 ⟨0,0,0,0,0,0⟩ := by simp [Fits]
  have eq := same_sweep (fuel := 64) (other := fun tick => totals t key stop (blank g tick))
    grid agree start
  rw [show toPrice g 0 = g.lower by simp [toPrice, Clearing.price]] at eq
  exact eq

end SoraSwap.AuctionTotals
