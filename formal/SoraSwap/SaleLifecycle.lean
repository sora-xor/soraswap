/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Launchpad
import SoraSwap.CoverScan

/-!
SaleFactory closing and the native lifecycle cursor. The one-based
swap-delete is shared with CoverScan. A sale tick differs in that an
unclosed sale may be visited more than once, even within a single tick.
-/
namespace SoraSwap.SaleLifecycle

open CoverScan
open CoverScan.Projection (normal erase)

namespace Projection

structure Terms where
  start : Nat → Nat
  soft : Nat → Nat
  hard : Nat → Nat
  grace : Nat
  owner : Nat → Nat

structure Book where
  table : Table
  sale : Nat → Launchpad.Sale
  cursor : Nat

def empty : Book :=
  ⟨⟨0, fun _ => 0, fun _ => 0⟩, fun _ => Launchpad.initial 0 0, 1⟩

def addSale (b : Book) (id : Nat) (s : Launchpad.Sale) : Book :=
  let next := b.table.count + 1
  { b with
    table :=
      { count := next
        slot := fun j => if j = next then id else b.table.slot j
        index := fun x => if x = id then next else b.table.index x }
    sale := fun x => if x = id then s else b.sale x }

def due (c : Terms) (now id : Nat) := decide (c.start id ≤ now)

def finish (c : Terms) (now id : Nat) (s : Launchpad.Sale) :=
  { s with phase := if c.soft id ≤ s.raised then .ready (now + c.grace) else .refundable }

def closeAt (c : Terms) (now : Nat) (b : Book) (i : Nat) : Book :=
  let id := b.table.slot i
  { b with
    table := erase b.table i
    sale := fun x => if x = id then finish c now id (b.sale id) else b.sale x }

def request (c : Terms) (now caller id : Nat) (byOwner : Bool) (b : Book) :=
  if b.table.index id ≠ 0 ∧ (if byOwner then c.owner id = caller else due c now id = true)
  then some (closeAt c now b (b.table.index id)) else none

def advance (c : Terms) (now : Nat) (b : Book) :=
  let i := normal b.table.count b.cursor
  if due c now (b.table.slot i) then { closeAt c now b i with cursor := i }
  else { b with cursor := i + 1 }

def scan (c : Terms) (now : Nat) : Nat → Book → Book × Nat
  | 0, b => (b, 0)
  | fuel+1, b =>
    if b.table.count = 0 then (b, 0)
    else
      let (next, n) := scan c now fuel (advance c now b)
      (next, n+1)

def tick (c : Terms) (now limit : Nat) (b : Book) :=
  let (next, n) := scan c now (min 64 limit) b
  ({ next with cursor := if next.cursor ≥ next.table.count + 1 then 1 else next.cursor }, n)

def enabled (init active : Bool) (next now : Nat) :=
  init && active && !(decide (0 < next ∧ now < next))

def run (c : Terms) (now limit cadence next : Nat) (init active : Bool) (b : Book) :=
  if enabled init active next now then
    let (r, count) := tick c now limit b
    some (r, count, now, now+cadence)
  else none

end Projection

open Projection

structure Sound (c : Terms) (b : Book) : Prop where
  dense : Dense b.table
  active : ∀ id, b.table.index id ≠ 0 → (b.sale id).phase = .collecting
  backing : ∀ id, Launchpad.Valid (c.hard id) (b.sale id)

variable {b t u : Book} {c : Terms} {now id i : Nat}

structure Effect (c : Terms) (now : Nat) (b t : Book) : Prop where
  valid : Sound c t
  count : t.table.count ≤ b.table.count
  rows : ∀ id,
    ((t.table.index id ≠ 0 ↔ b.table.index id ≠ 0) ∧ t.sale id = b.sale id) ∨
    (b.table.index id ≠ 0 ∧ t.table.index id = 0 ∧ c.start id ≤ now ∧
      t.sale id = finish c now id (b.sale id))

theorem close_valid (s : Sound c b) (ok : Valid b.table.count i) :
    Sound c (closeAt c now b i) := by
  have openSale := s.active (b.table.slot i) (by rw [s.dense.forward _ ok]; have := ok.1; omega)
  refine ⟨s.dense.after ok, ?_, ?_⟩
  · intro x h
    obtain ⟨live, ne⟩ := (s.dense.removed ok x).mp h
    simpa [closeAt, ne] using s.active x live
  · intro x
    by_cases eq : x = b.table.slot i
    · subst x
      simp only [closeAt, ite_true]
      exact (Launchpad.preserves (s.backing _) (.close _ _ openSale)).1
    · simpa [closeAt, eq] using s.backing x

theorem explicit_close (s : Sound c b) (caller : Nat) (byOwner : Bool)
    (h : request c now caller id byOwner b = some t) :
    Sound c t ∧ (if byOwner then c.owner id = caller else c.start id ≤ now) ∧
    t.table.index id = 0 ∧ request c now caller id byOwner t = none ∧
    Launchpad.Step (c.hard id) (b.sale id) (t.sale id) 0 0 0 0 := by
  unfold request at h
  by_cases conditions : b.table.index id ≠ 0 ∧
      (if byOwner then c.owner id = caller else due c now id = true)
  · rw [ite_eq_left conditions] at h
    obtain ⟨live, allowed⟩ := conditions
    have permit : if byOwner then c.owner id = caller else c.start id ≤ now := by
      cases byOwner <;> simpa [due] using allowed
    obtain ⟨range, eq⟩ := s.dense.reverse id live
    cases h
    have cleared : (closeAt c now b (b.table.index id)).table.index id = 0 := by
      simp [closeAt, erase, eq]
    refine ⟨close_valid s range, permit, cleared, by simp [request, cleared], ?_⟩
    simpa [closeAt, eq, finish] using
      (Launchpad.Step.close (hard := c.hard id) (c.soft id) (now+c.grace) (s.active _ live))
  · rw [ite_eq_right conditions] at h
    cases h

theorem Effect.refl (s : Sound c b) : Effect c now b b :=
  ⟨s, Nat.le_refl _, fun _ => Or.inl ⟨Iff.rfl, rfl⟩⟩

theorem Effect.trans (h : Effect c now b t) (k : Effect c now t u) : Effect c now b u := by
  refine ⟨k.valid, Nat.le_trans k.count h.count, ?_⟩
  intro x
  rcases h.rows x with ⟨first, a⟩ | ⟨live, gone, time, a⟩ <;>
    rcases k.rows x with ⟨second, b'⟩ | ⟨present, closed, whenDue, b'⟩
  · exact .inl ⟨second.trans first, b'.trans a⟩
  · exact .inr ⟨first.mp present, closed, whenDue, by rw [b', a]⟩
  · exact .inr ⟨live, by grind, time, b'.trans a⟩
  · exact False.elim (present gone)

theorem normalized (b : Book) (active : b.table.count ≠ 0) :
    Valid b.table.count (normal b.table.count b.cursor) := by
  unfold Valid normal
  split <;> omega

theorem advance_ok (s : Sound c b) (active : b.table.count ≠ 0) :
    Effect c now b (advance c now b) := by
  have ok := normalized b active
  unfold advance
  dsimp only
  split
  · rename_i reached
    have good := close_valid (now := now) s ok
    refine ⟨⟨good.dense, good.active, good.backing⟩, Nat.sub_le _ _, ?_⟩
    intro x
    by_cases same : x = b.table.slot (normal b.table.count b.cursor)
    · subst x
      exact .inr ⟨by rw [s.dense.forward _ ok]; have := ok.1; omega,
        by simp [closeAt, erase], of_decide_eq_true reached, by simp [closeAt]⟩
    · exact .inl ⟨by simpa [same, closeAt] using s.dense.removed ok x, by simp [closeAt, same]⟩
  · exact ⟨⟨s.dense, s.active, s.backing⟩, Nat.le_refl _, fun _ => Or.inl ⟨Iff.rfl,rfl⟩⟩

theorem scan_ok (s : Sound c b) (fuel : Nat) :
    Effect c now b (scan c now fuel b).1 ∧ (scan c now fuel b).2 ≤ fuel := by
  induction fuel generalizing b with
  | zero => exact ⟨.refl s, Nat.zero_le _⟩
  | succ n ih =>
    rw [SoraSwap.SaleLifecycle.Projection.scan]
    split
    · exact ⟨.refl s, Nat.zero_le _⟩
    · rename_i active
      have first := advance_ok (now := now) s active
      have next := ih first.valid
      exact ⟨first.trans next.1, Nat.succ_le_succ next.2⟩

theorem tick_ok (s : Sound c b) (limit : Nat) :
    Effect c now b (tick c now limit b).1 ∧ (tick c now limit b).2 ≤ min 64 limit := by
  have r := scan_ok (now := now) s (min 64 limit)
  exact ⟨⟨⟨r.1.valid.dense, r.1.valid.active, r.1.valid.backing⟩, r.1.count, r.1.rows⟩, r.2⟩

theorem Effect.accounting (s : Sound c b) (h : Effect c now b t) (id : Nat) :
    Launchpad.cash (t.sale id) = Launchpad.cash (b.sale id) ∧
    Launchpad.stock (t.sale id) = Launchpad.stock (b.sale id) ∧
    ((t.sale id).phase = (b.sale id).phase ∨
      ((b.sale id).phase = .collecting ∧ c.start id ≤ now ∧
        (t.sale id).phase =
          if c.soft id ≤ (b.sale id).raised then .ready (now+c.grace) else .refundable)) := by
  rcases h.rows id with ⟨_, eq⟩ | ⟨live, _, whenDue, eq⟩
  · simp [eq]
  · have op : Launchpad.Step (c.hard id) (b.sale id) (t.sale id) 0 0 0 0 := by
      rw [eq]
      exact Launchpad.Step.close (c.soft id) (now + c.grace) (s.active _ live)
    obtain ⟨_, cash, stock⟩ := Launchpad.preserves (s.backing _) op
    exact ⟨cash, stock, .inr ⟨s.active _ live, whenDue, by rw [eq]; rfl⟩⟩

/-- The circular distance alone need not decrease on a deletion. Count
    open sales as well, so replacing the current slot costs one step. -/
def distance (last cursor j : Nat) :=
  last + (if cursor ≤ j then j - cursor else last - cursor + j)

def rank (b : Book) (id : Nat) :=
  distance b.table.count (normal b.table.count b.cursor) (b.table.index id)

theorem rank_bound (s : Sound c b) (live : b.table.index id ≠ 0) :
    rank b id < 2 * b.table.count := by
  obtain ⟨⟨lo, hi⟩, _⟩ := s.dense.reverse id live
  obtain ⟨start, stop⟩ := normalized b (by omega)
  unfold rank distance
  split <;> omega

private theorem closer (n i j : Nat) (pos : Valid n i) (target : Valid n j)
    (ne : j ≠ i) :
    distance n (normal n (i+1)) j < distance n i j ∧
    distance (n-1) (normal (n-1) i) (if j = n then i else j) < distance n i j := by
  unfold Valid at *
  unfold distance normal
  grind

theorem progress (s : Sound c b) (openBook : b.table.count ≠ 0)
    (whenDue : c.start id ≤ now) (live : (advance c now b).table.index id ≠ 0) :
    b.table.index id ≠ 0 ∧ rank (advance c now b) id < rank b id := by
  let i := normal b.table.count b.cursor
  have range := normalized b openBook
  have old : b.table.index id ≠ 0 := by
    rcases (advance_ok (now := now) s openBook).rows id with ⟨same, _⟩ | ⟨_, gone, _⟩
    · exact same.mp live
    · contradiction
  refine ⟨old, ?_⟩
  obtain ⟨target, lookup⟩ := s.dense.reverse _ old
  have ne : b.table.index id ≠ i := by
    intro eq
    rw [eq] at lookup
    have selected : due c now (b.table.slot i) = true := by simp [due, lookup, whenDue]
    unfold advance at live
    dsimp only at live
    rw [ite_eq_left selected] at live
    exact ((s.dense.removed range _).mp live).2 lookup.symm
  have change := closer _ _ _ range target ne
  unfold advance
  dsimp only
  split
  · have diff : id ≠ b.table.slot i := by
      intro same
      apply ne
      rw [same, s.dense.forward _ range]
    have moved : id = b.table.slot b.table.count ↔ b.table.index id = b.table.count := by
      constructor
      · intro same
        rw [same, s.dense.forward b.table.count ⟨by omega, Nat.le_refl _⟩]
      · intro same
        rw [same] at lookup
        exact lookup.symm
    simpa only [rank, closeAt, erase, show id ≠ b.table.slot (normal b.table.count b.cursor)
      from diff, ite_false, moved] using change.2
  · exact change.1

theorem remaining (s : Sound c b) (whenDue : c.start id ≤ now) (fuel : Nat)
    (live : (scan c now fuel b).1.table.index id ≠ 0) :
    b.table.index id ≠ 0 ∧ (scan c now fuel b).2 = fuel ∧
    rank (scan c now fuel b).1 id + fuel ≤ rank b id := by
  induction fuel generalizing b with
  | zero => exact ⟨live, rfl, Nat.le_refl _⟩
  | succ n ih =>
    rw [SoraSwap.SaleLifecycle.Projection.scan] at live ⊢
    split at live
    · rename_i exhausted
      have v : b.table.index id ≠ 0 := live
      obtain ⟨⟨_, _⟩, _⟩ := s.dense.reverse _ v
      omega
    · rename_i more
      rw [ite_eq_right more]
      obtain ⟨active, count, bound⟩ := ih (advance_ok s more).valid live
      have change := progress s more whenDue active
      refine ⟨change.1, congrArg Nat.succ count, ?_⟩
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt bound change.2)

theorem tick_progress (s : Sound c b) (whenDue : c.start id ≤ now) (limit : Nat)
    (live : (tick c now limit b).1.table.index id ≠ 0) :
    b.table.index id ≠ 0 ∧ (tick c now limit b).2 = min 64 limit ∧
    rank (tick c now limit b).1 id + min 64 limit ≤ rank b id := by
  have h := remaining (id := id) s whenDue (min 64 limit) live
  have twice (last cursor : Nat) :
      normal last (if cursor ≥ last + 1 then 1 else cursor) = normal last cursor := by
    unfold normal
    grind
  exact ⟨h.1, h.2.1, by simpa only [SoraSwap.SaleLifecycle.Projection.tick, rank, twice] using h.2.2⟩

/-- Even with tail replacements and repeated visits, two committed ticks
    at full capacity close every originally due sale if nobody changes the
    book between them. The second height can make other sales due as well. -/
theorem two_ticks (s : Sound c b) (size : b.table.count ≤ 64) (whenDue : c.start id ≤ now)
    (later : Nat) (monotone : now ≤ later) :
    let t := (tick c now 64 b).1
    (tick c later 64 t).1.table.index id = 0 := by
  dsimp only
  apply Classical.byContradiction
  intro live
  obtain ⟨mid, _, second⟩ := tick_progress (tick_ok s 64).1.valid
    (Nat.le_trans whenDue monotone) 64 live
  obtain ⟨first, _, before⟩ := tick_progress s whenDue 64 mid
  have maximum := rank_bound s first
  omega

theorem deadline (h : Effect c now b t)
    (live : b.table.index id ≠ 0) (closed : t.table.index id = 0)
    (met : c.soft id ≤ (b.sale id).raised) (later : Nat) (late : now + c.grace < later) :
    (t.sale id).phase = .ready (now+c.grace) ∧
    Launchpad.Step (c.hard id) (t.sale id) { t.sale id with phase := .refundable } 0 0 0 0 := by
  rcases h.rows id with ⟨same, _⟩ | ⟨_, _, _, finishEq⟩
  · exact False.elim (same.mpr live closed)
  · have exactDeadline : (t.sale id).phase = .ready (now+c.grace) := by
      rw [finishEq]
      simp [finish, met]
    exact ⟨exactDeadline, .expire _ _ exactDeadline late⟩


theorem committed {limit cadence next last scheduled processed : Nat} {init active : Bool}
    (valid : Sound c b) (pos : 0 < cadence)
    (h : run c now limit cadence next init active b = some (t, processed, last, scheduled)) :
    init = true ∧ active = true ∧ next ≤ now ∧ last = now ∧ scheduled = now + cadence ∧
    Effect c now b t ∧ processed ≤ min 64 limit ∧
    run c now limit cadence scheduled init active t = none := by
  unfold run at h
  split at h
  · rename_i yes
    simp only [enabled, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at yes
    obtain ⟨⟨initOK, activeOK⟩, time⟩ := yes
    cases h
    have good := tick_ok (now := now) valid limit
    exact ⟨initOK, activeOK, by omega, rfl, rfl, good.1, good.2, by
      simp [run, enabled, show 0 < now + cadence by omega, show now < now + cadence by omega]⟩
  · cases h


/-- The list of names contains all admitted sales, including closed ones.
    Only open sales have an index and count toward the limit. -/
structure Indexed (c : Terms) (names : List Nat) (b : Book) : Prop where
  sound : Sound c b
  limit : b.table.count ≤ 64
  lookup : ∀ id, b.table.index id ≠ 0 ↔ id ∈ names ∧ (b.sale id).phase = .collecting

variable {names : List Nat}

theorem start : Indexed c [] empty := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, Nat.zero_le _, ?_⟩
  · simp [empty, Valid]
    omega
  · simp [empty]
  · simp [empty]
  · intro x
    exact (Launchpad.accounting (.start 0 0)).1
  · simp [empty]

theorem addSale_dense (d : Dense b.table) (fresh : b.table.index id = 0) (sale : Launchpad.Sale) :
    Dense (addSale b id sale).table := by
  constructor
  · intro j range
    change Valid (b.table.count+1) j at range
    by_cases last : j = b.table.count+1
    · simp [last, addSale]
    have old : Valid b.table.count j := by unfold Valid at *; omega
    have ne : b.table.slot j ≠ id := by
      intro eq
      have h := d.forward j old
      rw [eq, fresh] at h
      have := old.1
      omega
    simp [addSale, ne, last, d.forward j old]
  · intro x live
    by_cases same : x = id
    · simp [addSale, same, Valid]
    simp only [addSale, ite_eq_right same] at live ⊢
    obtain ⟨pos, eq⟩ := d.reverse _ live
    have bound := pos.2
    exact ⟨⟨pos.1, by omega⟩, by rw [ite_eq_right (by omega), eq]⟩

theorem admit_sale (inv : Indexed c names b) (fresh : id ∉ names) (space : b.table.count < 64)
    {sale : Launchpad.Sale} (valid : Launchpad.Valid (c.hard id) sale)
    (collecting : sale.phase = .collecting) :
    Indexed c (id :: names) (addSale b id sale) := by
  have absent : b.table.index id = 0 := by
    have := inv.lookup id
    grind
  have iffOpen : ∀ x, (addSale b id sale).table.index x ≠ 0 ↔
      x ∈ id :: names ∧ ((addSale b id sale).sale x).phase = .collecting := by
    intro x
    by_cases eq : x = id
    · simp [addSale, eq, collecting]
    · simpa [addSale, eq] using inv.lookup x
  refine ⟨⟨addSale_dense inv.sound.dense absent sale, fun x h => ((iffOpen x).mp h).2,
    ?_⟩, space, iffOpen⟩
  intro x
  by_cases eq : x = id
  · simpa [eq, addSale] using valid
  · simpa [eq, addSale] using inv.sound.backing x

theorem indexed_tick (inv : Indexed c names b) (limit now : Nat) :
    Indexed c names (tick c now limit b).1 := by
  have effect := (tick_ok (now := now) inv.sound limit).1
  refine ⟨effect.valid, Nat.le_trans effect.count inv.limit, ?_⟩
  intro x
  rcases effect.rows x with ⟨unchanged, same⟩ | ⟨_, gone, _, closed⟩
  · rw [unchanged, same, inv.lookup]
  · rw [gone, closed]
    simp only [finish]
    split <;> simp

theorem indexed_request (inv : Indexed c names b) (caller : Nat) (byOwner : Bool)
    (h : request c now caller id byOwner b = some t) : Indexed c names t := by
  have ok := (explicit_close inv.sound caller byOwner h).1
  unfold request at h
  by_cases conditions : b.table.index id ≠ 0 ∧
      (if byOwner then c.owner id = caller else due c now id = true)
  · rw [ite_eq_left conditions] at h
    cases h
    obtain ⟨range, eq⟩ := inv.sound.dense.reverse id conditions.1
    refine ⟨ok, Nat.le_trans (Nat.sub_le _ _) inv.limit, ?_⟩
    intro x
    have removed := inv.sound.dense.removed range x
    rw [eq, inv.lookup] at removed
    simp only [closeAt, removed, eq]
    by_cases same : x = id
    · simp only [same, ite_true, finish]
      split <;> simp
    · simp [same]
  · rw [ite_eq_right conditions] at h
    cases h

end SoraSwap.SaleLifecycle
