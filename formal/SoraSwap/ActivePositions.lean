/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Liquidation

/-!
PerpsEngine's zero-based active-position index, one market at a time.
Slots outside the current count are ignored. The inverse is restricted
to IDs belonging to this market, with -1 for inactive IDs. Assume fresh
positive global IDs, correct market association, representable arithmetic
(including packed keys) and successful atomic storage operations. Liquidation
decisions come from the candidate processor. Only action 3 removes an ID.
-/
namespace SoraSwap.ActivePositions

namespace Projection

def stride : Nat := 1000000000

def packed (market : Int) (slot : Nat) := market * (stride : Int) + slot

structure Table where
  count : Nat
  slot : Nat → Nat
  index : Nat → Int
  cursor : Int

def empty : Table := ⟨0, fun _ => 0, fun _ => -1, 0⟩

def room (slot : Int) := decide (slot ≥ 0 ∧ slot < stride)

def append (b : Table) (id : Nat) : Option Table :=
  let i := b.count
  if room i then
    some { b with
      slot := fun j => if j = i then id else b.slot j
      index := fun x => if x = id then i else b.index x
      count := i + 1 }
  else none

abbrev Slots := Int → Nat

def install (store : Slots) (market : Int) (i id : Nat) : Slots :=
  fun key => if key = packed market i then id else store key

def compact (store : Slots) (market : Int) (slot last : Nat) : Slots :=
  let lastKey := packed market last
  let removedKey := packed market slot
  let shifted := if slot ≠ last then
    fun key => if key = removedKey then store lastKey else store key
  else store
  fun key => if key = lastKey then 0 else shifted key

def adjust (cursor : Int) (slot last : Nat) : Int :=
  if last ≤ 0 then 0
  else if cursor = last ∧ slot ≠ last then slot
  else if cursor ≥ last then 0
  else cursor

def erase (b : Table) (id slot : Nat) : Table :=
  let last := b.count - 1
  let moved := b.slot last
  { count := last
    slot := fun j =>
      if j = last then 0 else if slot ≠ last ∧ j = slot then moved else b.slot j
    index := fun x =>
      if x = id then -1 else if slot ≠ last ∧ x = moved then slot else b.index x
    cursor := adjust b.cursor slot last }

def remove (b : Table) (id : Nat) :=
  let position := b.index id
  if b.count ≤ 0 ∨ position < 0 ∨ position ≥ b.count then
    { b with index := fun x => if x = id then -1 else b.index x }
  else erase b id position.toNat

def normal (cursor : Int) (count : Nat) :=
  if count ≤ 0 then 0
  else if cursor < 0 ∨ cursor ≥ count then 0 else cursor.toNat

def wrap (cursor offset count : Nat) :=
  if count ≤ 0 then 0
  else if cursor + offset ≥ count then cursor + offset - count else cursor + offset

def candidate (b : Table) (offset : Nat) :=
  b.slot (wrap (normal b.cursor b.count) offset b.count)

structure Batch where
  table : Table
  ids : List Nat

def scan (b : Table) (limit : Nat) : Batch :=
  let size := min limit b.count
  let cursor := normal b.cursor b.count
  let ids := (List.range (min 4 size)).map (candidate b)
  let next := if size < b.count then wrap cursor size b.count else 0
  ⟨{ b with cursor := next }, ids⟩

def run (action : Nat → Nat) (b : Table) : List Nat → Table
  | [] => b
  | id :: rest => run action (if action id = 3 then remove b id else b) rest

def pass (action : Nat → Nat) (b : Table) (limit : Nat) :=
  let batch := scan b limit
  run action batch.table batch.ids

def decision (positions : Nat → PerpsFunding.Position) (status queued : Nat → Nat)
    (now mark bps : Nat) (index : Int) (id : Nat) :=
  let p := positions id
  let net := (p.margin : Int) + PerpsFunding.Projection.pnl p mark +
    PerpsFunding.Projection.pending p index
  (Liquidation.Projection.scan (status id) (queued id) now net
    (Liquidation.Projection.maintenance p.size mark bps)).1

end Projection
open Projection

variable {b b' : Table} {i j id x n first limit : Nat} {m m' : Int} {ids : List Nat}

def Live (b : Table) (id : Nat) := b.index id ≠ -1
def Next (b : Table) (id : Nat) :=
  ∃ j, j < b.count ∧ b.cursor = (j : Int) ∧ b.slot j = id

structure Dense (b : Table) : Prop where
  cap : b.count ≤ stride
  positive : ∀ j, j < b.count → 0 < b.slot j
  forward : ∀ j, j < b.count → b.index (b.slot j) = j
  reverse : ∀ x, Live b x → ∃ j, j < b.count ∧ b.slot j = x
  cursor : b.cursor = 0 ∨ (0 ≤ b.cursor ∧ b.cursor < b.count)

theorem init : Dense empty := by
  constructor <;> simp [empty, Live]

theorem packed_eq (hi : i < stride) (hj : j < stride) :
    packed m i = packed m' j ↔ m = m' ∧ i = j := by
  unfold packed
  unfold stride at *
  omega

theorem guard_exact (slot : Int) : room slot ↔ 0 ≤ slot ∧ slot < 1000000000 := by
  simp [room, stride]

theorem full (h : stride ≤ b.count) (id : Nat) : append b id = none := by
  simp [append, room]
  omega

theorem Dense.unique (d : Dense b) (hi : i < b.count) (hj : j < b.count)
    (same : b.slot i = b.slot j) : i = j := by
  have fi := d.forward i hi
  have fj := d.forward j hj
  rw [same] at fi
  omega

theorem Dense.live (d : Dense b) (hi : i < b.count) : Live b (b.slot i) := by
  unfold Live
  rw [d.forward i hi]
  omega

theorem slots_nodup (d : Dense b) : ((List.range b.count).map b.slot).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun memA memB diff same =>
    diff (d.unique (List.mem_range.mp memA) (List.mem_range.mp memB) same)) List.nodup_range

theorem added (d : Dense b) (positive : 0 < id) (fresh : ¬ Live b id)
    (ok : append b id = some b') :
    Dense b' ∧ b.count < stride ∧ b'.count = b.count + 1 ∧
    b'.slot b.count = id ∧ b'.index id = b.count ∧ b'.cursor = b.cursor ∧
    (∀ j, j < b.count → b'.slot j = b.slot j) ∧
    (∀ x, Live b' x ↔ x = id ∨ Live b x) := by
  simp only [append] at ok
  split at ok
  · rename_i guard
    have cap : b.count < stride := by
      have := (of_decide_eq_true guard).2
      omega
    cases ok
    refine ⟨?_, cap, rfl, by simp, by simp, rfl, ?_, ?_⟩
    · constructor
      · exact cap
      · intro j hj
        dsimp only at hj ⊢
        split
        · exact positive
        · exact d.positive j (by omega)
      · intro j hj
        dsimp only at hj ⊢
        by_cases eq : j = b.count
        · simp [eq]
        · have prev : j < b.count := by omega
          have other : b.slot j ≠ id := fun same => fresh (same ▸ d.live prev)
          simp [eq, other, d.forward j prev]
      · intro x active
        by_cases eq : x = id
        · exact ⟨b.count, Nat.lt_succ_self _, by simp [eq]⟩
        · have seen : Live b x := by simpa [Live, eq] using active
          obtain ⟨j, hj, found⟩ := d.reverse _ seen
          exact ⟨j, Nat.lt_succ_of_lt hj, by simp [Nat.ne_of_lt hj, found]⟩
      · have := d.cursor
        dsimp only
        omega
    · exact fun j hj => ite_eq_right (Nat.ne_of_lt hj)
    · intro y
      dsimp only [Live]
      split <;> omega
  · cases ok

/-- Opening briefly initializes the new ID's reverse entry to zero.
    Append overwrites that write. A rejected append has no committed output. -/
theorem opening (b : Table) (id : Nat) :
    append { b with index := fun x => if x = id then 0 else b.index x } id = append b id := by
  have override : (fun x => if x = id then (b.count : Int)
        else if x = id then 0 else b.index x) = (fun x => if x = id then (b.count : Int) else b.index x) := by
    funext x
    split <;> simp_all
  simp only [append, override]

private theorem erase_eq (d : Dense b) (hi : i < b.count) :
    remove b (b.slot i) = erase b (b.slot i) i := by
  have gone : ¬ (b.count ≤ 0 ∨ (i : Int) < 0 ∨ (i : Int) ≥ b.count) := by omega
  simp only [remove, d.forward i hi, ite_eq_right gone, Int.toNat_natCast]

theorem inactive (absent : ¬ Live b id) : remove b id = b := by
  have out : b.index id = -1 := by simpa [Live] using absent
  have same : (fun x => if x = id then (-1 : Int) else b.index x) = b.index := by
    funext x
    split
    · subst x; exact out.symm
    · rfl
  simp [remove, out, same]

private theorem adjusted (d : Dense b) (hi : i < b.count) :
    let last := b.count - 1
    adjust b.cursor i last = 0 ∨
      (0 ≤ adjust b.cursor i last ∧ adjust b.cursor i last < last) := by
  have h := d.cursor
  unfold adjust
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem dense_erase (d : Dense b) (hi : i < b.count) :
    Dense (erase b (b.slot i) i) := by
  have tail : (b.count - 1) < b.count := by omega
  have eqLast : b.slot (b.count - 1) = b.slot i → (b.count - 1) = i := d.unique tail hi
  constructor
  · exact Nat.le_trans (Nat.le_of_lt tail) d.cap
  · intro j hj
    change j < (b.count - 1) at hj
    change 0 < (if j = (b.count - 1) then 0 else if i ≠ (b.count - 1) ∧ j = i then b.slot (b.count - 1) else b.slot j)
    rw [ite_eq_right (Nat.ne_of_lt hj)]
    split
    · exact d.positive (b.count - 1) tail
    · exact d.positive j (Nat.lt_trans hj tail)
  · intro j hj
    change j < (b.count - 1) at hj
    have prev := Nat.lt_trans hj tail
    by_cases same : j = i
    · subst j
      have apart : b.slot (b.count - 1) ≠ b.slot i := fun h => (Nat.ne_of_gt hj) (eqLast h)
      simp [erase, Nat.ne_of_lt hj, apart]
    · have away : b.slot j ≠ b.slot i := fun h => same (d.unique prev hi h)
      have old : b.slot j ≠ b.slot (b.count - 1) := fun h => (Nat.ne_of_lt hj) (d.unique prev tail h)
      simp [erase, Nat.ne_of_lt hj, same, away, old, d.forward _ prev]
  · intro x active
    have ne : x ≠ b.slot i := by
      intro eq
      simp [Live, erase, eq] at active
    by_cases moved : x = b.slot (b.count - 1)
    · have different : i ≠ (b.count - 1) := by
        intro eq
        exact ne (by rw [eq, moved])
      exact ⟨i, by dsimp [erase]; omega, by simp [erase, different, moved]⟩
    · have old : Live b x := by simpa [Live, erase, ne, moved] using active
      obtain ⟨j, hj, found⟩ := d.reverse _ old
      have away : j ≠ i := fun eq => ne (by rw [← eq, found])
      have stay : j ≠ (b.count - 1) := fun eq => moved (by rw [← eq, found])
      have small : j < (b.count - 1) := by omega
      exact ⟨j, small, by simp [erase, stay, away, found]⟩
  · exact adjusted d hi

theorem removed (d : Dense b) (active : Live b id) :
    Dense (remove b id) ∧ (remove b id).count + 1 = b.count ∧
    (remove b id).index id = -1 ∧ (remove b id).slot (b.count - 1) = 0 ∧
    ∀ x, Live (remove b id) x ↔ Live b x ∧ x ≠ id := by
  obtain ⟨i, hi, rfl⟩ := d.reverse id active
  rw [erase_eq d hi]
  refine ⟨dense_erase d hi, Nat.sub_add_cancel (by omega), by simp [erase], by simp [erase], ?_⟩
  intro x
  by_cases same : x = b.slot i
  · simp [same, Live, erase]
  have tail : b.count - 1 < b.count := by omega
  by_cases moved : x = b.slot (b.count - 1)
  · subst x
    have diff : i ≠ b.count - 1 := fun eq => same (by rw [eq])
    simp [Live, erase, diff, same, d.forward _ tail]
  · simp [Live, erase, same, moved]

/-- The reverse map is shared by position ID. Removal of an indexed ID
    leaves any key outside this market unchanged, regardless of its value. -/
theorem index_frame (other : x ≠ id) (away : ∀ j, j < b.count → x ≠ b.slot j) :
    (remove b id).index x = b.index x := by
  unfold remove
  dsimp only
  split
  · simp [other]
  · simp [erase, other, away (b.count - 1) (by omega)]

theorem append_frame (other : x ≠ id) (ok : append b id = some b') :
    b'.index x = b.index x := by
  simp only [append] at ok
  split at ok
  · cases ok
    exact ite_eq_right other
  · cases ok

theorem follows (d : Dense b) (active : Live b id) (keep : x ≠ id) (next : Next b x) :
    Next (remove b id) x := by
  obtain ⟨i, hi, rfl⟩ := d.reverse id active
  obtain ⟨j, hj, current, rfl⟩ := next
  have away : j ≠ i := fun eq => keep (by rw [eq])
  rw [erase_eq d hi]
  by_cases moved : j = b.count - 1
  · have diff : i ≠ b.count - 1 := by omega
    refine ⟨i, ?_, ?_, ?_⟩
    · dsimp [erase]; omega
    · simp [erase, adjust, current, moved, diff, show ¬(b.count - 1 ≤ 0) by omega]
    · simp [erase, diff, moved]
  · have live : j < b.count - 1 := by omega
    exact ⟨j, live, by simp [erase, adjust, current, show (j : Int) ≠ ↑(b.count - 1) by omega, show ¬(b.count - 1 ≤ 0) by omega,
      show ¬ ((j : Int) ≥ ↑(b.count - 1)) by omega], by simp [erase, moved, away]⟩

/-- Without the strict append guard the next slot can alias another market. -/
theorem collision (m : Int) : packed m stride = packed (m + 1) 0 := by
  unfold packed stride
  omega

/-- Real writes to the shared packed table agree at every admissible slot.
    Other markets are unchanged, including slots outside their live prefix. -/
theorem packed_append (store : Slots) (view : ∀ j, j < stride → store (packed m j) = b.slot j)
    (ok : append b id = some b') (hj : j < stride) (m' : Int) :
    install store m b.count id (packed m' j) =
      if m' = m then b'.slot j else store (packed m' j) := by
  simp only [append] at ok
  split at ok
  · rename_i guard
    have cap : b.count < stride := by
      have := (of_decide_eq_true guard).2
      omega
    cases ok
    by_cases same : m' = m
    · simp [install, packed_eq hj cap, same, view j hj]
    · simp [install, packed_eq hj cap, same]
  · cases ok

theorem packed_remove (store : Slots) (view : ∀ j, j < stride → store (packed m j) = b.slot j)
    (d : Dense b) (hi : i < b.count) (hj : j < stride) (m' : Int) :
    compact store m i (b.count - 1) (packed m' j) =
      if m' = m then (remove b (b.slot i)).slot j else store (packed m' j) := by
  have cap := d.cap
  have bound : i < stride := by omega
  have tail : b.count - 1 < stride := by omega
  rw [erase_eq d hi]
  unfold compact
  by_cases same : m' = m
  · subst m'
    by_cases eq : i = b.count - 1 <;>
      simp [eq, packed_eq hj bound, packed_eq hj tail, erase, view j hj, view _ tail]
  · by_cases eq : i = b.count - 1 <;>
      simp [eq, packed_eq hj bound, packed_eq hj tail, same]

theorem normal_lt (cursor : Int) (hn : 0 < n) : normal cursor n < n := by
  unfold normal
  split
  · omega
  · split <;> omega

theorem wrap_lt (hf : first < n) (hi : i < n) : wrap first i n < n := by
  unfold wrap
  split
  · omega
  · split <;> omega

theorem wrap_unique (hi : i < n) (hj : j < n)
    (same : wrap first i n = wrap first j n) : i = j := by
  unfold wrap at same
  split at same
  · omega
  · split at same <;> split at same <;> omega

theorem candidate_unique (d : Dense b) (hi : i < b.count) (hj : j < b.count)
    (same : candidate b i = candidate b j) : i = j := by
  have hf := normal_lt b.cursor (Nat.zero_lt_of_lt hi)
  exact wrap_unique hi hj (d.unique (wrap_lt hf hi) (wrap_lt hf hj) same)

theorem scan_ids (lim : limit ≤ 4) :
    (scan b limit).ids = (List.range (min limit b.count)).map (candidate b) := by
  simp only [scan, Nat.min_eq_right (show min limit b.count ≤ 4 by omega)]

theorem scan_nodup (d : Dense b) (lim : limit ≤ 4) : (scan b limit).ids.Nodup := by
  rw [scan_ids lim]
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun memA memB diff same =>
    diff (candidate_unique d (Nat.lt_of_lt_of_le (List.mem_range.mp memA) (Nat.min_le_right _ _))
      (Nat.lt_of_lt_of_le (List.mem_range.mp memB) (Nat.min_le_right _ _)) same)) List.nodup_range

theorem scan_live (d : Dense b) (lim : limit ≤ 4) (h : id ∈ (scan b limit).ids) :
    Live b id := by
  rw [scan_ids lim] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have h := List.mem_range.mp hj
  exact d.live (wrap_lt (normal_lt _ (by omega)) (by omega))

theorem scan_dense (d : Dense b) (limit : Nat) : Dense (scan b limit).table := by
  refine ⟨d.cap, d.positive, d.forward, d.reverse, ?_⟩
  dsimp only [scan]
  split
  · rename_i lt
    have too := wrap_lt (normal_lt b.cursor (by omega)) lt
    omega
  · exact Or.inl rfl


theorem partial_scan (d : Dense b) (lim : limit ≤ 4) (part : limit < b.count) :
    Next (scan b limit).table (candidate b limit) ∧
    candidate b limit ∉ (scan b limit).ids := by
  have m := Nat.min_eq_left (Nat.le_of_lt part)
  constructor
  · exact ⟨_, wrap_lt (normal_lt b.cursor (Nat.zero_lt_of_lt part)) part,
      by simp [scan, m, part], rfl⟩
  · rw [scan_ids lim, m]
    intro inside
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp inside
    have small := List.mem_range.mp hj
    exact (Nat.ne_of_lt small) (candidate_unique d (Nat.lt_trans small part) part eq)

theorem full_scan (d : Dense b) (lim : limit ≤ 4) (enough : b.count ≤ limit) :
    (scan b limit).table.cursor = 0 ∧
    ∀ id, id ∈ (scan b limit).ids ↔ Live b id := by
  have m := Nat.min_eq_right enough
  refine ⟨by simp [scan, m], fun id => ⟨scan_live d lim, ?_⟩⟩
  intro live
  obtain ⟨j, hj, rfl⟩ := d.reverse _ live
  rw [scan_ids lim, m]
  let start := normal b.cursor b.count
  have hf : start < b.count := normal_lt _ (Nat.zero_lt_of_lt hj)
  let offset := if start ≤ j then j - start else b.count + j - start
  have bound : offset < b.count := by unfold offset; split <;> omega
  have eq : wrap start offset b.count = j := by
    unfold wrap offset
    split
    · omega
    · split <;> split <;> omega
  exact List.mem_map.mpr ⟨offset, List.mem_range.mpr bound, congrArg b.slot eq⟩

/-- Summarize the candidate loop for arbitrary processing decisions on this
    duplicate-free snapshot. Only a liquidation shortens the index. -/
theorem run_correct (d : Dense b) (distinct : ids.Nodup)
    (live : ∀ x, x ∈ ids → Live b x) (action : Nat → Nat) :
    Dense (run action b ids) ∧
    (run action b ids).count + (ids.filter (fun i => action i == 3)).length = b.count ∧
    (∀ x, Live (run action b ids) x ↔ Live b x ∧ (x ∉ ids ∨ action x ≠ 3)) ∧
    (∀ x, x ∉ ids → Next b x → Next (run action b ids) x) := by
  induction ids generalizing b with
  | nil => simp [run, d]
  | cons i rest ih =>
    obtain ⟨missing, nd⟩ := List.nodup_cons.mp distinct
    have head := live i List.mem_cons_self
    have tail : ∀ x, x ∈ rest → Live b x := fun x h => live x (List.mem_cons_of_mem _ h)
    by_cases removeId : action i = 3
    · obtain ⟨den, card, _, _, mem⟩ := removed d head
      have more : ∀ x, x ∈ rest → Live (remove b i) x := by
        intro x h
        refine (mem x).mpr ⟨tail _ h, ?_⟩
        rintro rfl
        exact missing h
      obtain ⟨valid, count, active, next⟩ := ih den nd more
      rw [run, ite_eq_left removeId]
      refine ⟨valid, ?_, ?_, ?_⟩
      · simp only [List.filter_cons, removeId, beq_self_eq_true, ite_true, List.length_cons]
        omega
      · intro x
        rw [active, mem]
        by_cases same : x = i <;> simp [same, removeId]
      · intro x away followsId
        have apart := not_or.mp (mt List.mem_cons.mpr away)
        exact next x apart.2 (follows d head apart.1 followsId)
    · obtain ⟨valid, count, active, next⟩ := ih d nd tail
      rw [run, ite_eq_right removeId]
      refine ⟨valid, ?_, ?_, fun x away => next x (not_or.mp (mt List.mem_cons.mpr away)).2⟩
      · simpa [removeId] using count
      · intro x
        rw [active]
        by_cases same : x = i <;> simp [same, removeId]

theorem pass_correct (d : Dense b) (lim : limit ≤ 4) (action : Nat → Nat) :
    Dense (pass action b limit) ∧
    (pass action b limit).count +
      ((scan b limit).ids.filter (fun i => action i == 3)).length = b.count ∧
    (∀ x, Live (pass action b limit) x ↔ Live b x ∧
      (x ∉ (scan b limit).ids ∨ action x ≠ 3)) ∧
    (∀ x, x ∉ (scan b limit).ids → Next (scan b limit).table x →
      Next (pass action b limit) x) :=
  run_correct (scan_dense d limit) (scan_nodup d lim) (fun _ => scan_live d lim) action

theorem first_candidate (next : Next b id) : candidate b 0 = id := by
  obtain ⟨j, hj, cursor, rfl⟩ := next
  have eq : normal b.cursor b.count = j := by
    unfold normal
    split
    · omega
    · split <;> omega
  unfold candidate
  rw [eq]
  simp [wrap, show ¬ b.count ≤ 0 by omega, Nat.not_le_of_lt hj]

/-- After a partial pass the first lookup of the next pass is exactly the
    next unscanned ID, even if one or more removals moved it to another slot. -/
theorem pass_follows (d : Dense b) (lim : limit ≤ 4) (part : limit < b.count)
    (action : Nat → Nat) :
    candidate (pass action b limit) 0 = candidate b limit := by
  obtain ⟨next, unseen⟩ := partial_scan d lim part
  exact first_candidate ((pass_correct d lim action).2.2.2 _ unseen next)


theorem scan_size (b : Table) (lim : limit ≤ 4) :
    (scan b limit).ids.length = min limit b.count := by
  simp [scan_ids lim]

/-- Lookup by ID stays valid when processing any prefix, even if earlier
    liquidations swapped this candidate into a new slot. -/
theorem candidate_ready (d : Dense b) (lim : limit ≤ 4) (action : Nat → Nat)
    (before after : List Nat) (order : (scan b limit).ids = before ++ id :: after) :
    let atTurn := run action (scan b limit).table before
    ∃ j, j < atTurn.count ∧ atTurn.slot j = id ∧ atTurn.index id = j := by
  have nd := scan_nodup d lim
  rw [order] at nd
  obtain ⟨distinct, _, apart⟩ := List.nodup_append.mp nd
  have fresh : id ∉ before := fun seen => apart id seen id List.mem_cons_self rfl
  have live : ∀ x, x ∈ before ++ id :: after → Live (scan b limit).table x := by
    intro x h
    rw [← order] at h
    exact scan_live (b := b) d lim h
  obtain ⟨valid, _, active, _⟩ := run_correct (scan_dense d limit) distinct
    (fun x h => live x (List.mem_append_left _ h)) action
  have atTurn := (active id).mpr
    ⟨live id (List.mem_append_right _ List.mem_cons_self), Or.inl fresh⟩
  obtain ⟨j, hj, eq⟩ := valid.reverse _ atTurn
  exact ⟨j, hj, eq, by rw [← eq]; exact valid.forward _ hj⟩

/-- Histories of committed appends, removals and bounded candidate batches.
    The size/key invariant follows from empty without an open-interest bound. -/
inductive Reachable : Table → Prop where
  | start : Reachable empty
  | add {b b' : Table} {id : Nat} : Reachable b → 0 < id → ¬ Live b id → append b id = some b' → Reachable b'
  | drop {b : Table} (id : Nat) : Reachable b → Reachable (remove b id)
  | batch {b : Table} {limit : Nat} (act : Nat → Nat) : Reachable b → limit ≤ 4 → Reachable (pass act b limit)

theorem Reachable.dense (r : Reachable b) : Dense b := by
  induction r with
  | start => exact init
  | add _ pos fresh success ih => exact (added ih pos fresh success).1
  | @drop b id _ ih =>
    by_cases present : Live b id
    · exact (removed ih present).1
    · rw [inactive present]
      exact ih
  | batch act _ lim ih => exact (pass_correct ih lim act).1

theorem reachable_bound (r : Reachable b) :
    b.count ≤ stride ∧ ((List.range b.count).map b.slot).Nodup ∧
    (∀ id, Live b id → ∃ j, j < stride ∧ b.index id = j ∧ b.slot j = id) := by
  refine ⟨r.dense.cap, slots_nodup r.dense, ?_⟩
  intro id live
  obtain ⟨j, valid, rfl⟩ := r.dense.reverse _ live
  exact ⟨j, Nat.lt_of_lt_of_le valid r.dense.cap, r.dense.forward _ valid, rfl⟩

/-- At each candidate's turn, use the same position, market and status
    inputs as Liquidation.process. A live ID disappears exactly if selected
    and that processor produces a settlement, independently of the pool
    snapshot, fee rate or choice of native versus manual keeper. -/
theorem pass_liquidated (d : Dense b) (lim : limit ≤ 4)
    (positions : Nat → PerpsFunding.Position) (status queued : Nat → Nat)
    (now mark bps : Nat) (index : Int) (pool : Reserves.Pool) (native : Bool) (fee id : Nat) :
    let act := decision positions status queued now mark bps index
    Live b id ∧ ¬Live (pass act b limit) id ↔
      id ∈ (scan b limit).ids ∧ ∃ t,
        Liquidation.Projection.process pool (positions id) mark index bps (status id)
          (queued id) now native fee = some t := by
  let act := decision positions status queued now mark bps index
  have success : (∃ t, Liquidation.Projection.process pool (positions id) mark index bps
      (status id) (queued id) now native fee = some t) ↔ act id = 3 := by
    simp only [Liquidation.Projection.process, act, decision]
    split <;> simp_all
  dsimp only
  rw [success, (pass_correct d lim act).2.2.1 id]
  constructor
  · rintro ⟨active, gone⟩
    by_cases selected : id ∈ (scan b limit).ids
    · exact ⟨selected, Decidable.byContradiction fun h => gone ⟨active, Or.inr h⟩⟩
    · exact (gone ⟨active, Or.inl selected⟩).elim
  · rintro ⟨selected, done⟩
    exact ⟨scan_live d lim selected, fun h => h.2.elim (· selected) (· done)⟩

end SoraSwap.ActivePositions
