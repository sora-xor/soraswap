/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CoverExecution

/-!
The one-based live policy table and reverse lookup. A tick starts at
a normalized position and uses the original count to set its budget.
Moving cursor normalization from the next iteration to the end of each
step is valid because no intervening operation changes the live table.
-/
namespace SoraSwap.CoverScan

structure Table where
  count : Nat
  slot : Nat → Nat
  index : Nat → Nat

def Valid (last j : Nat) := 1 ≤ j ∧ j ≤ last

structure Dense (b : Table) : Prop where
  forward : ∀ j, Valid b.count j → b.index (b.slot j) = j
  reverse : ∀ id, b.index id ≠ 0 → Valid b.count (b.index id) ∧ b.slot (b.index id) = id

namespace Projection

def erase (b : Table) (i : Nat) : Table :=
  { count := b.count - 1
    slot := fun j => if j = b.count then 0 else if j = i then b.slot b.count else b.slot j
    index := fun id => if id = b.slot i then 0 else if id = b.slot b.count then i else b.index id }

def normal (last cursor : Nat) :=
  if cursor < 1 ∨ cursor > last then 1 else cursor

def bump (first cursor last : Nat) (drop : Bool) :=
  if drop then
    if cursor < first ∧ last ≥ first then cursor + 1 else cursor
  else cursor + 1

structure Result where
  table : Table
  cursor : Nat
  visits : List Nat

def scan (expire : Nat → Bool) (first : Nat) : Nat → Table → Nat → Result
  | 0, b, cursor => ⟨b, cursor, []⟩
  | fuel + 1, b, cursor =>
    let id := b.slot cursor
    let drop := expire id
    let next := if drop then erase b cursor else b
    let after := normal next.count (bump first cursor b.count drop)
    let result := scan expire first fuel next after
    { result with visits := id :: result.visits }

def tick (expire : Nat → Bool) (limit cursor : Nat) (b : Table) : Result :=
  let first := normal b.count cursor
  scan expire first (min 64 (min limit b.count)) b first

end Projection
open Projection

variable {b : Table} {first i j p last fuel : Nat}

theorem Dense.unique (d : Dense b) (hi : Valid b.count i) (hj : Valid b.count j)
    (eq : b.slot i = b.slot j) : i = j := by
  rw [← d.forward i hi, eq, d.forward j hj]

theorem Dense.after (d : Dense b) (hi : Valid b.count i) : Dense (erase b i) := by
  have tail : Valid b.count b.count := ⟨Nat.le_trans hi.1 hi.2, Nat.le_refl _⟩
  constructor
  · intro k vk
    change Valid (b.count - 1) k at vk
    unfold Valid at hi vk
    have prev : Valid b.count k := ⟨vk.1, by omega⟩
    by_cases here : k = i
    · subst k
      have diff : b.slot b.count ≠ b.slot i := fun e => by
        have := d.unique tail hi e
        omega
      simp [erase, show i ≠ b.count by omega, diff]
    · have ni : b.slot k ≠ b.slot i := fun e => here (d.unique prev hi e)
      have nt : b.slot k ≠ b.slot b.count := fun e => by
        have := d.unique prev tail e
        omega
      simp [erase, show k ≠ b.count by omega, here, ni, nt, d.forward k prev]
  · intro id present
    have ne : id ≠ b.slot i := by intro eq; simp [erase, eq] at present
    by_cases moved : id = b.slot b.count
    · have neq : i ≠ b.count := by intro h; rw [h] at ne; contradiction
      have v : Valid (b.count - 1) i := ⟨hi.1, by have := hi.2; omega⟩
      simp only [erase, ite_eq_right ne, ite_eq_left moved]
      exact ⟨v, by simp [neq, moved]⟩
    · simp only [erase, ite_eq_right ne, ite_eq_right moved] at present ⊢
      obtain ⟨v, eq⟩ := d.reverse id present
      have ni : b.index id ≠ i := fun h => ne (h ▸ eq.symm)
      have nt : b.index id ≠ b.count := fun h => moved (h ▸ eq.symm)
      exact ⟨⟨v.1, by have := v.2; omega⟩, by simp [ni, nt, eq]⟩

theorem Dense.removed (d : Dense b) (hi : Valid b.count i) (id : Nat) :
    (erase b i).index id ≠ 0 ↔ b.index id ≠ 0 ∧ id ≠ b.slot i := by
  have last := d.forward b.count ⟨Nat.le_trans hi.1 hi.2, Nat.le_refl _⟩
  by_cases gone : id = b.slot i
  · simp [erase, gone]
  by_cases moved : id = b.slot b.count
  · have positive := hi.1
    have limit := hi.2
    simp only [erase, ite_eq_right gone, ite_eq_left moved]
    rw [moved, last]
    grind
  · simp [erase, gone, moved]

/-- Unseen positions before the next active iteration. After wraparound
    only the interval below the original first position remains. -/
def ahead (first cursor j : Nat) :=
  if cursor < first then cursor ≤ j ∧ j < first else cursor ≤ j ∨ j < first

def room (first cursor last : Nat) :=
  if cursor < first then min first (last + 1) - cursor else first - 1 + (last + 1 - cursor)

def size (last : Nat) (drop : Bool) := if drop then last - 1 else last

def nextPos (first i last : Nat) (drop : Bool) :=
  normal (size last drop) (bump first i last drop)

theorem progress (drop : Bool) (positive : 1 ≤ first) (hi : Valid last i)
    (more : 1 < room first i last) :
    Valid (size last drop) (nextPos first i last drop) ∧
    room first (nextPos first i last drop) (size last drop) + 1 = room first i last := by
  cases drop <;> simp only [Valid, nextPos, normal, size, bump, room, Bool.false_eq_true,
    ite_false, ite_true] at * <;> grind

theorem previous (drop : Bool) (positive : 1 ≤ first) (hi : Valid last i)
    (more : 1 < room first i last) (vj : Valid (size last drop) j)
    (fresh : ahead first (nextPos first i last drop) j) :
    let k := if drop ∧ j = i then last else j
    Valid last k ∧ ahead first i k ∧ k ≠ i := by
  cases drop <;> simp only [Valid, nextPos, normal, size, bump, room, ahead, Bool.false_eq_true,
    ite_false, ite_true, false_and, true_and] at * <;> grind

def move (b : Table) (i : Nat) (drop : Bool) := if drop then erase b i else b

theorem prior_slot (drop : Bool) (positive : 1 ≤ first) (hi : Valid b.count i)
    (more : 1 < room first i b.count) (vj : Valid (move b i drop).count j)
    (fresh : ahead first (nextPos first i b.count drop) j) :
    ∃ k, Valid b.count k ∧ ahead first i k ∧ k ≠ i ∧ b.slot k = (move b i drop).slot j := by
  have count : (move b i drop).count = size b.count drop := by cases drop <;> rfl
  rw [count] at vj
  obtain ⟨v, a, ne⟩ := previous drop positive hi more vj fresh
  refine ⟨_, v, a, ne, ?_⟩
  cases drop
  · rfl
  · have notLast : j ≠ b.count := by
      change Valid (b.count - 1) j at vj
      unfold Valid at *
      omega
    simp [move, erase, notLast, apply_ite b.slot]

variable {expire : Nat → Bool}

structure Correct (b : Table) (expire : Nat → Bool) (fuel first i : Nat) (r : Result) : Prop where
  length : r.visits.length = fuel
  once : r.visits.Nodup
  source : ∀ id ∈ r.visits, ∃ j, Valid b.count j ∧ ahead first i j ∧ b.slot j = id
  dense : Dense r.table
  live : ∀ id, r.table.index id ≠ 0 ↔
    b.index id ≠ 0 ∧ ¬(id ∈ r.visits ∧ expire id = true)
  count : r.table.count + (r.visits.filter expire).length = b.count

theorem scanned (d : Dense b) (positive : 1 ≤ first)
    (active : 0 < fuel → Valid b.count i ∧ fuel ≤ room first i b.count) :
    Correct b expire fuel first i (scan expire first fuel b i) := by
  induction fuel generalizing i b with
  | zero =>
    simp only [scan]
    exact ⟨rfl, List.nodup_nil, by simp, d, by simp, rfl⟩
  | succ fuel ih =>
    obtain ⟨valid, enough⟩ := active (by omega)
    let id := b.slot i
    let drop := expire id
    let next := move b i drop
    let pos := nextPos first i b.count drop
    have sizeNext : next.count = size b.count drop := by
      dsimp [next]
      cases drop <;> rfl
    have dn : Dense next := by
      unfold next move
      split
      · exact d.after valid
      · exact d
    let tail := scan expire first fuel next pos
    have rest : Correct next expire fuel first pos tail := by
      apply ih dn
      intro more
      rw [sizeNext]
      obtain ⟨v, smaller⟩ := progress drop positive valid (by omega)
      exact ⟨v, by unfold pos; omega⟩
    have fromTail (x : Nat) (mem : x ∈ tail.visits) :
        ∃ k, Valid b.count k ∧ ahead first i k ∧ k ≠ i ∧ b.slot k = x := by
      have positiveTail : 0 < fuel := rest.length ▸ List.length_pos_of_mem mem
      obtain ⟨j, v, fresh, eq⟩ := rest.source x mem
      obtain ⟨k, vk, a, ne, e⟩ := prior_slot drop positive valid (by omega) v fresh
      exact ⟨k, vk, a, ne, e.trans eq⟩
    have headFresh : id ∉ tail.visits := by
      intro mem
      obtain ⟨_, v, _, ne, eq⟩ := fromTail id mem
      exact ne (d.unique v valid eq)
    have unfoldStep : scan expire first (fuel+1) b i =
        { tail with visits := id :: tail.visits } := by
      simp only [scan]
      change { (scan expire first fuel next (normal next.count (bump first i b.count drop)))
        with visits := id :: (scan expire first fuel next (normal next.count (bump first i b.count drop))).visits } = _
      rw [sizeNext]
      rfl
    rw [unfoldStep]
    refine ⟨by simp [rest.length], List.nodup_cons.mpr ⟨headFresh, rest.once⟩, ?_, rest.dense, ?_, ?_⟩
    · intro x mem
      rcases List.mem_cons.mp mem with atHead | later
      · exact ⟨i, valid, by unfold ahead; split <;> omega, atHead.symm⟩
      · obtain ⟨k, vk, a, _, eq⟩ := fromTail x later
        exact ⟨k, vk, a, eq⟩
    · intro x
      simp only [rest.live, List.mem_cons]
      by_cases h : expire id = true
      · have step : next.index x ≠ 0 ↔ b.index x ≠ 0 ∧ x ≠ id := by
          simpa [next, move, drop, h] using d.removed valid x
        rw [step]
        grind
      · have step : next = b := by simp [next, move, drop, h]
        rw [step]
        grind
    · have n := rest.count
      rw [sizeNext] at n
      simp only [List.filter_cons]
      unfold size drop at n
      have posCount := valid.1
      have inRange := valid.2
      split <;> split at n <;> grind

theorem tick_ok (d : Dense b) (limit cursor : Nat) :
    let first := normal b.count cursor
    Correct b expire (min 64 (min limit b.count)) first first (tick expire limit cursor b) := by
  apply scanned d
  · unfold normal
    grind
  · intro active
    unfold Valid room normal
    grind

/-- At full budget the visits cover every original live ID, including
    policies moved across the wrap point during this very tick. -/
theorem full_pass (d : Dense b) (limit cursor id : Nat) (bounded : b.count ≤ 64)
    (full : b.count ≤ limit) (live : b.index id ≠ 0) :
    id ∈ (tick expire limit cursor b).visits := by
  let r := tick expire limit cursor b
  have ok := tick_ok (expire := expire) d limit cursor
  have all : r.visits.length = b.count := by rw [ok.length]; omega
  let ids := (List.range b.count).map (fun k => b.slot (k + 1))
  have indexed (j : Nat) (v : Valid b.count j) : b.slot j ∈ ids := by
    refine List.mem_map.mpr ⟨j-1, List.mem_range.mpr ?_, ?_⟩
    · unfold Valid at v; omega
    · have pos := v.1
      rw [Nat.sub_add_cancel pos]
  apply Classical.byContradiction
  intro missing
  have nd : (id :: r.visits).Nodup := List.nodup_cons.mpr ⟨missing, ok.once⟩
  have bound := nd.length_le_of_subset (l₂ := ids) (by
    intro x mem
    rcases List.mem_cons.mp mem with eq | prior
    · obtain ⟨v, e⟩ := d.reverse id live
      rw [eq, ← e]
      exact indexed _ v
    · obtain ⟨j, v, _, e⟩ := ok.source x prior
      rw [← e]
      exact indexed j v)
  simp [ids, all] at bound
  omega

/-! Link index traversal to the reserve and policy records. The expiry
    predicate only reads the selected record, the clock and the controls.
    A rejected index check is outside a successful scan. -/
open CoverExecution CoverExecution.Projection

variable {n : Nat} {c : Config n} {s t : State n} {k : Controls n} {now id : Nat}

def eligible (k : Controls n) (now : Nat) (s : State n) (id : Nat) : Bool :=
  match lookup s id with
  | none => false
  | some x => decide (expirable k now x)

def payoutOf (s : State n) (id : Nat) :=
  ((lookup s id).map fun x => x.terms.payout).getD 0

def Live (s : State n) (id : Nat) := ∃ x, lookup s id = some x ∧ active x = 1

def Indexed (b : Table) (s : State n) :=
  b.count = s.live ∧ ∀ id, b.index id ≠ 0 ↔ Live s id

/-- Expiry is a pure record change. Its authorization and ledger policy
    arguments do not affect it, so use a fixed actor and deny every payment. -/
def visit (c : Config n) (k : Controls n) (now : Nat) (s : State n) (id : Nat) :=
  applyCall c k (fun _ _ => false) s c.vault now (.expire id)

private theorem part (x : Ticket n) (xs : List (Ticket n)) (f : Ticket n → Nat) (h : x ∈ xs) :
    f x ≤ total f xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · have := ih mem; omega

structure Effect (c : Config n) (s t : State n) (selected : List Nat) : Prop where
  sound : Sound c t
  ledger : t.ledger = s.ledger
  reserve : t.reserved + (selected.map (payoutOf s)).sum = s.reserved
  count : t.live + selected.length = s.live
  active : ∀ j, Live t j ↔ Live s j ∧ j ∉ selected

private theorem single (safe : Sound c s) (k : Controls n) (now id : Nat) :
    let t := visit c k now s id
    Effect c s t ([id].filter (eligible k now s)) ∧
      ∀ j, j ≠ id → lookup t j = lookup s j := by
  dsimp only
  by_cases ready : eligible k now s id = true
  · simp only [eligible] at ready
    cases found : lookup s id with
    | none => simp [found] at ready
    | some x =>
      simp only [found, decide_eq_true_eq] at ready
      have loc := located found
      have mem := List.mem_iff_getElem?.mpr ⟨_, loc.2.1⟩
      have budget := part x s.book due mem
      have enough : x.terms.payout ≤ s.reserved := by
        simpa [safe.reserve, due, active, ready.1] using budget
      have positive : 1 ≤ s.live := by
        have := part x s.book active mem
        rw [safe.count] at this
        simpa [active, ready.1] using this
      let u := close s id x false s.ledger
      have ok : execute c k (fun _ _ => false) s c.vault now (.expire id) = some u := by
        simp [execute, found, ready, enough, u]
      have eq : visit c k now s id = u := by simp [visit, applyCall, ok]
      have other (j : Nat) (away : j ≠ id) : lookup u j = lookup s j := by
        by_cases pos : j > 0
        · have diff : id - 1 ≠ j - 1 := by have := loc.1; omega
          simp [u, close, lookup, pos, List.getElem?_set_ne diff]
        · simp [lookup, pos]
      rw [eq, List.filter_cons_of_pos (by simp [eligible, found, ready])]
      refine ⟨⟨(preserves safe ok).sound, rfl, ?_, ?_, ?_⟩, other⟩
      · simp [u, close, payoutOf, found, Nat.sub_add_cancel enough]
      · simp [u, close, Nat.sub_add_cancel positive]
      · intro j
        by_cases self : j = id
        · subst j
          simp [Live, u, close, lookup, loc.1, List.getElem?_set_self loc.2.2, active]
        · simp [Live, other j self, self]
  · have eq : visit c k now s id = s := by
      cases h : lookup s id with
      | none => simp [visit, applyCall, execute, h]
      | some x =>
        simp only [eligible, h, decide_eq_true_eq] at ready
        simp [visit, applyCall, execute, h, ready]
    rw [eq, List.filter_cons_of_neg ready]
    exact ⟨⟨safe, rfl, rfl, rfl, by simp⟩, by simp⟩

theorem sequence (safe : Sound c s) (k : Controls n) (now : Nat) (ids : List Nat)
    (once : ids.Nodup) :
    Effect c s (ids.foldl (visit c k now) s) (ids.filter (eligible k now s)) := by
  induction ids generalizing s with
  | nil => exact ⟨safe, rfl, rfl, rfl, by simp⟩
  | cons j js ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp once
    obtain ⟨head, other⟩ := single safe k now j
    let u := visit c k now s j
    have stable (a : Nat) (mem : a ∈ js) : lookup u a = lookup s a :=
      other a (fun eq => fresh (eq ▸ mem))
    have eq : js.filter (eligible k now u) = js.filter (eligible k now s) :=
      List.filter_congr (fun a mem => by simp only [eligible, stable a mem])
    have data : ((js.filter (eligible k now s)).map (payoutOf u)) =
        (js.filter (eligible k now s)).map (payoutOf s) := by
      apply List.map_congr_left
      intro a mem
      simp only [payoutOf, stable a (List.mem_filter.mp mem).1]
    have tail := ih head.sound nd
    rw [show j :: js = [j] ++ js from rfl, List.filter_append]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨tail.sound, tail.ledger.trans head.ledger, ?_, ?_, ?_⟩
    · have right := tail.reserve
      rw [eq, data] at right
      rw [List.map_append, List.sum_append]
      have left := head.reserve
      omega
    · have right := tail.count
      rw [eq] at right
      rw [List.length_append]
      have left := head.count
      omega
    · intro a
      rw [tail.active, head.active, eq, List.mem_append]
      grind

theorem tick_accounting (safe : Sound c s) (d : Dense b) (same : Indexed b s)
    (k : Controls n) (now limit cursor : Nat) :
    let exp := eligible k now s
    let r := tick exp limit cursor b
    let out := r.visits.foldl (visit c k now) s
    Effect c s out (r.visits.filter exp) ∧ Indexed r.table out := by
  dsimp only
  have ok := tick_ok (expire := eligible k now s) d limit cursor
  have effect := sequence safe k now _ ok.once
  refine ⟨effect, ?_, ?_⟩
  · have a := ok.count
    have b := effect.count
    have := same.1
    omega
  · intro j
    rw [ok.live, effect.active, same.2, List.mem_filter]

end SoraSwap.CoverScan
