/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
DLMM hook manager, TWAMM slot writes. Natural numbers represent account
and order names with faithful equality. Occupancy records are absent or
written as zero (false) or one (true). All guards unrelated to the slot
projection, role checks, the amount computation and the skip counters are
external inputs. A fill uses the ID at the visited occupied slot. Calls
are atomic, including the escrow or router actions and any later failure.
-/
namespace SoraSwap.TwammSlots

namespace Projection

def capacity : Nat := 64
def slots := List.range' 1 capacity

structure Book where
  count : Nat
  occupied : Nat → Bool
  bySlot : Nat → Option Nat
  slot : Nat → Nat
  owner : Nat → Option Nat
  status : Nat → Nat

def empty : Book := ⟨0, fun _ => false, fun _ => none, fun _ => 0, fun _ => none, fun _ => 0⟩

def lookup (b : Book) (i : Nat) := if b.occupied i then b.bySlot i else none

def vacancy (b : Book) := (slots.find? fun i => !b.occupied i).getD 0

def occupy (b : Book) (i id : Nat) : Book :=
  { b with
    occupied := fun j => if j = i then true else b.occupied j
    bySlot := fun j => if j = i then some id else b.bySlot j
    slot := fun x => if x = id then i else b.slot x
    count := b.count + 1 }

def allocate (b : Book) (id : Nat) : Option (Book × Nat) :=
  if b.count < capacity then
    let i := vacancy b
    if i > 0 then some (occupy b i id, i) else none
  else none

def release (b : Book) (id : Nat) : Option Book :=
  let i := b.slot id
  if 1 ≤ i ∧ i ≤ capacity ∧ b.occupied i ∧ b.count > 0 then
    some { b with
      occupied := fun j => if j = i then false else b.occupied j
      count := b.count - 1 }
  else none

def schedule (b : Book) (id owner : Nat) : Option Book :=
  if b.owner id = none then
    (allocate b id).map fun (next, _) =>
      { next with
        owner := fun x => if x = id then some owner else next.owner x
        status := fun x => if x = id then 1 else next.status x }
  else none

def retire (b : Book) (id code : Nat) :=
  release { b with status := fun x => if x = id then code else b.status x } id

def close (b : Book) (id code : Nat) :=
  if b.status id = 1 then retire b id code else none

inductive Action where
  | place (id owner : Nat)
  | cancel (id caller : Nat)
  | stale (id skips maximum : Nat)
  | fill (i : Nat) (exhausted : Bool)

def step (b : Book) : Action → Option Book
  | .place id owner => schedule b id owner
  | .cancel id caller => if b.owner id = some caller then close b id 4 else none
  | .stale id skips maximum =>
    if b.owner id ≠ none ∧ skips > maximum then close b id 5 else none
  | .fill i exhausted => (lookup b i).bind fun id =>
    if exhausted then retire b id 3 else some b

def commit (b : Book) (a : Action) (success : Bool) :=
  if success then (step b a).getD b else b

def run (b : Book) : List (Action × Bool) → Book
  | [] => b
  | (a, ok) :: rest => run (commit b a ok) rest

end Projection
open Projection

variable {b out : Book} {i j id owner code : Nat}

theorem member : i ∈ slots ↔ 1 ≤ i ∧ i ≤ capacity := by
  simp only [slots, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨n, lt, eq⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨i - 1, by omega, by omega⟩

theorem size : slots.length = capacity := List.length_range'

theorem distinct : slots.Nodup := List.nodup_range'

structure Valid (b : Book) : Prop where
  count : b.count = slots.countP b.occupied
  present : ∀ i, b.occupied i → i ∈ slots ∧ b.bySlot i ≠ none
  index : ∀ i id, lookup b i = some id ↔ b.status id = 1 ∧ b.slot id = i
  known : ∀ id, b.status id = 1 → b.owner id ≠ none

theorem init : Valid empty := by
  constructor <;> simp [empty, lookup]

theorem Valid.bound (v : Valid b) : b.count ≤ capacity := by
  rw [v.count, ← size]
  exact List.countP_le_length

theorem Valid.unique (v : Valid b) (first : lookup b i = some id)
    (second : lookup b j = some id) : i = j :=
  ((v.index ..).mp first).2.symm.trans ((v.index ..).mp second).2

theorem Valid.found (v : Valid b) (found : lookup b i = some id) :
    i ∈ slots ∧ b.occupied i ∧ b.bySlot i = some id ∧
    b.status id = 1 ∧ b.slot id = i ∧ b.owner id ≠ none := by
  obtain ⟨active, slot⟩ := (v.index ..).mp found
  unfold lookup at found
  split at found
  · rename_i busy
    exact ⟨(v.present i busy).1, busy, found, active, slot, v.known _ active⟩
  · cases found

theorem Valid.live (v : Valid b) (active : b.status id = 1) :
    lookup b (b.slot id) = some id := (v.index ..).mpr ⟨active, rfl⟩

theorem Valid.occupied_iff (v : Valid b) (i : Nat) :
    b.occupied i = true ↔ (lookup b i).isSome := by
  cases h : b.occupied i with
  | false => simp [lookup, h]
  | true => simpa [lookup, h, Option.isSome_iff_ne_none] using (v.present i h).2

theorem unique (valid : Valid b) :
    ∀ i j id, lookup b i = some id → lookup b j = some id → i = j :=
  fun _ _ _ => valid.unique

theorem snapshot (v : Valid b) :
    b.count ≤ 64 ∧ b.count = (List.range' 1 64).countP (fun i => (lookup b i).isSome) ∧
    (∀ i j id, lookup b i = some id → lookup b j = some id → i = j) ∧
    (∀ i id, lookup b i = some id ↔ b.status id = 1 ∧ b.slot id = i) := by
  refine ⟨v.bound, ?_, fun _ _ _ => v.unique, v.index⟩
  rw [v.count]
  exact List.countP_congr (fun i _ => v.occupied_iff i)

private theorem count_flip {xs : List Nat} {p q : Nat → Bool} (nd : xs.Nodup)
    (mem : i ∈ xs) (a : p i = false) (z : q i = true)
    (other : ∀ j, j ≠ i → p j = q j) :
    xs.countP q = xs.countP p + 1 := by
  induction xs with
  | nil => cases mem
  | cons j tail ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp nd
    by_cases same : j = i
    · subst j
      have unchanged : tail.countP p = tail.countP q := by
        apply List.countP_congr
        intro k h
        rw [other k (fun eq => fresh (eq ▸ h))]
      simp [a, z, unchanged]
    · have inTail := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      rw [List.countP_cons, List.countP_cons, ih unique inTail, other j same]
      omega

theorem vacancy_first (v : Valid b) (space : b.count < capacity) :
    vacancy b ∈ slots ∧ b.occupied (vacancy b) = false ∧
    ∀ j, j ∈ slots → j < vacancy b → b.occupied j = true := by
  unfold vacancy
  cases h : slots.find? (fun i => !b.occupied i) with
  | none =>
    have all := List.find?_eq_none.mp h
    have full : slots.countP b.occupied = slots.length := by
      exact List.countP_eq_length.mpr (by simpa using all)
    rw [v.count, full, size] at space
    exact (Nat.lt_irrefl _ space).elim
  | some i =>
    refine ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h, ?_⟩
    obtain ⟨_, k, hk, eq, earlier⟩ := List.find?_eq_some_iff_getElem.mp h
    simp [slots] at eq earlier hk
    intro j hj lt
    have bound := member.mp hj
    change j < i at lt
    have used := earlier (j-1) (by omega)
    rwa [show 1 + (j - 1) = j by omega] at used


theorem allocated (v : Valid b) (space : b.count < capacity) (id : Nat) :
    allocate b id = some (occupy b (vacancy b) id, vacancy b) := by
  have pos : 0 < vacancy b := (member.mp (vacancy_first v space).1).1
  simp [allocate, space, pos]

theorem full (h : capacity ≤ b.count) (id : Nat) : allocate b id = none := by
  simp [allocate, Nat.not_lt_of_le h]

def placed (b : Book) (id owner : Nat) : Book :=
  let next := occupy b (vacancy b) id
  { next with
    owner := fun x => if x = id then some owner else next.owner x
    status := fun x => if x = id then 1 else next.status x }

theorem scheduled (v : Valid b) :
    schedule b id owner = some out ↔
      b.owner id = none ∧ b.count < capacity ∧ out = placed b id owner := by
  by_cases fresh : b.owner id = none
  · by_cases room : b.count < capacity
    · simp [schedule, fresh, room, allocated v room, placed, eq_comm]
    · simp [schedule, fresh, room, full (Nat.le_of_not_lt room)]
  · simp [schedule, fresh]

theorem placed_valid (v : Valid b) (fresh : b.owner id = none)
    (space : b.count < capacity) (owner : Nat) : Valid (placed b id owner) := by
  obtain ⟨mem, free, _⟩ := vacancy_first v space
  have inactive : b.status id ≠ 1 := fun active => v.known _ active fresh
  constructor
  · change b.count + 1 = slots.countP (fun j => if j = vacancy b then true else b.occupied j)
    rw [v.count]
    exact (count_flip distinct mem free (by simp) (fun j ne => by simp [ne])).symm
  · intro j busy
    by_cases same : j = vacancy b
    · simp [placed, occupy, same, mem]
    · have old : b.occupied j := by simpa [placed, occupy, same] using busy
      simpa [placed, occupy, same] using v.present _ old
  · intro j x
    by_cases chosen : j = vacancy b
    · subst j
      by_cases who : x = id
      · simp [lookup, placed, occupy, who]
      · have old := v.index (vacancy b) x
        simpa [lookup, placed, occupy, who, Ne.symm who, free] using old
    · have same : lookup (placed b id owner) j = lookup b j := by
        simp [lookup, placed, occupy, chosen]
      rw [same, v.index]
      by_cases who : x = id
      · simp [placed, occupy, who, inactive, Ne.symm chosen]
      · simp [placed, occupy, who]
  · intro x
    by_cases who : x = id
    · simp [placed, occupy, who]
    · simpa [placed, occupy, who] using v.known x

/-- Closing deliberately retains the two direction maps and owner record.
    Only the occupancy bit distinguishes the stale slot before reuse. -/
def retired (b : Book) (id code : Nat) : Book :=
  { b with
    occupied := fun j => if j = b.slot id then false else b.occupied j
    count := b.count - 1
    status := fun x => if x = id then code else b.status x }

theorem released (v : Valid b) (active : b.status id = 1) (code : Nat) :
    retire b id code = some (retired b id code) := by
  obtain ⟨mem, used, _⟩ := v.found (v.live active)
  obtain ⟨lower, upper⟩ := member.mp mem
  have pos : 0 < b.count := by
    rw [v.count]
    exact List.countP_pos_iff.mpr ⟨_, mem, used⟩
  simp [retire, release, retired, used, pos, lower, upper]

theorem retired_valid (v : Valid b) (active : b.status id = 1) (terminal : code ≠ 1) :
    Valid (retired b id code) := by
  obtain ⟨mem, used, _⟩ := v.found (v.live active)
  constructor
  · have total := count_flip (p := (retired b id code).occupied)
      distinct mem (by simp [retired]) used (fun j h => by simp [retired, h])
    change b.count - 1 = slots.countP (retired b id code).occupied
    rw [v.count, total, Nat.add_sub_cancel]
  · intro j busy
    have neq : j ≠ b.slot id := by
      intro eq
      simp [retired, eq] at busy
    exact v.present j (by simpa [retired, neq] using busy)
  · intro j x
    by_cases chosen : j = b.slot id
    · subst j
      by_cases who : x = id
      · simp [retired, lookup, who, terminal]
      · have old := v.index (b.slot id) x
        rw [v.live active] at old
        simpa [retired, lookup, who, Ne.symm who] using old
    · have same : lookup (retired b id code) j = lookup b j := by
        simp [lookup, retired, chosen]
      rw [same, v.index]
      by_cases who : x = id
      · simp [retired, who, Ne.symm chosen]
      · simp [retired, who]
  · intro x
    by_cases who : x = id
    · simp [retired, who, terminal]
    · simpa [retired, who] using v.known x

theorem closed (v : Valid b) :
    close b id code = some out ↔ b.status id = 1 ∧ out = retired b id code := by
  by_cases active : b.status id = 1
  · simp [close, active, released v active, eq_comm]
  · simp [close, active]


theorem cancel_iff (v : Valid b) :
    step b (.cancel id owner) = some out ↔
      b.owner id = some owner ∧ b.status id = 1 ∧ out = retired b id 4 := by
  rw [step]
  split
  · rename_i h
    simp [h, closed v]
  · rename_i h
    simp [h]

theorem stale_iff (v : Valid b) (skips maximum : Nat) :
    step b (.stale id skips maximum) = some out ↔
      b.owner id ≠ none ∧ skips > maximum ∧ b.status id = 1 ∧ out = retired b id 5 := by
  rw [step]
  split
  · rename_i h
    simp [h.1, h.2, closed v]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun good => h ⟨good.1, good.2.1⟩

theorem fill_iff (v : Valid b) (exhausted : Bool) :
    step b (.fill i exhausted) = some out ↔
      ∃ id, lookup b i = some id ∧ out = if exhausted then retired b id 3 else b := by
  simp only [step, Option.bind_eq_some_iff]
  apply exists_congr
  intro x
  by_cases found : lookup b i = some x
  · have active := ((v.index ..).mp found).1
    cases exhausted <;> simp [found, released v active, eq_comm]
  · simp [found]

/-- A successful update preserves owner and slot for every previously
    registered ID. A terminal status persists, including after slot reuse. -/
structure Preserves (b out : Book) : Prop where
  valid : Valid out
  keep : ∀ id, b.owner id ≠ none → out.owner id = b.owner id ∧
    out.slot id = b.slot id ∧ (b.status id ≠ 1 → out.status id = b.status id)

theorem Valid.self (v : Valid b) : Preserves b b :=
  ⟨v, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem Preserves.trans {next : Book} (a : Preserves b out) (z : Preserves out next) :
    Preserves b next := by
  refine ⟨z.valid, ?_⟩
  intro x known
  obtain ⟨owner1, slot1, status1⟩ := a.keep x known
  obtain ⟨owner2, slot2, status2⟩ := z.keep x (by rw [owner1]; exact known)
  refine ⟨owner2.trans owner1, slot2.trans slot1, ?_⟩
  intro terminal
  exact (status2 (by rw [status1 terminal]; exact terminal)).trans (status1 terminal)

theorem retire_preserves (v : Valid b) (active : b.status id = 1) (terminal : code ≠ 1) :
    Preserves b (retired b id code) := by
  refine ⟨retired_valid v active terminal, fun x _ => ⟨rfl, rfl, ?_⟩⟩
  intro done
  have other : x ≠ id := by
    rintro rfl
    exact done active
  simp [retired, other]

theorem step_preserves (v : Valid b) {a : Action} (ok : step b a = some out) : Preserves b out := by
  cases a with
  | place id owner =>
    obtain ⟨fresh, space, rfl⟩ := (scheduled v).mp ok
    refine ⟨placed_valid v fresh space owner, ?_⟩
    intro x known
    have other : x ≠ id := by
      rintro rfl
      exact known fresh
    simp [placed, occupy, other]
  | cancel id caller =>
    obtain ⟨_, active, rfl⟩ := (cancel_iff v).mp ok
    exact retire_preserves v active (by decide)
  | stale id skips maximum =>
    obtain ⟨_, _, active, rfl⟩ := (stale_iff v skips maximum).mp ok
    exact retire_preserves v active (by decide)
  | fill i exhausted =>
    obtain ⟨x, found, rfl⟩ := (fill_iff v exhausted).mp ok
    split
    · exact retire_preserves v ((v.index ..).mp found).1 (by decide)
    · exact v.self

theorem commit_preserves (v : Valid b) (a : Action) (ok : Bool) : Preserves b (commit b a ok) := by
  rw [commit]
  split
  · cases result : step b a with
    | none => exact v.self
    | some next => exact step_preserves v result
  · exact v.self

theorem history (v : Valid b) (xs : List (Action × Bool)) : Preserves b (run b xs) := by
  induction xs generalizing b with
  | nil => exact v.self
  | cons pair rest ih =>
    obtain ⟨a, ok⟩ := pair
    have h := commit_preserves v a ok
    exact h.trans (ih h.valid)

theorem reachable (xs : List (Action × Bool)) : Valid (run empty xs) :=
  (history init xs).valid

/-- In a tick with no interleaved scheduling, any unvisited slot still
    returns the original occupant. This includes rolled-back fills. -/
theorem unvisited (v : Valid b) (other : j ≠ i) (exhausted ok : Bool) :
    lookup (commit b (.fill i exhausted) ok) j = lookup b j := by
  rw [commit]
  split
  · cases h : step b (.fill i exhausted) with
    | none => rfl
    | some next =>
      obtain ⟨x, found, eq⟩ := (fill_iff v exhausted).mp h
      have slot := ((v.index ..).mp found).2
      rw [eq]
      split
      · simp [lookup, retired, slot, other]
      · rfl
  · rfl

theorem batch_lookup (v : Valid b) (xs : List (Action × Bool))
    (away : ∀ p ∈ xs, ∃ i exhausted, p.1 = .fill i exhausted ∧ j ≠ i) :
    lookup (run b xs) j = lookup b j := by
  induction xs generalizing b with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a, ok⟩ := pair
    obtain ⟨slot, exhausted, eq, other⟩ := away (a, ok) List.mem_cons_self
    change a = _ at eq
    subst a
    rw [run, ih (commit_preserves v _ _).valid (fun p h => away p (List.mem_cons_of_mem _ h))]
    exact unvisited v other _ _

theorem released_keys (v : Valid b) (active : b.status id = 1) (code : Nat) :
    let after := retired b id code
    after.count + 1 = b.count ∧ after.bySlot = b.bySlot ∧ after.slot = b.slot ∧
    after.bySlot (after.slot id) = some id ∧ lookup after (after.slot id) = none ∧
    (∀ j, j ≠ b.slot id → lookup after j = lookup b j) := by
  obtain ⟨mem, used, found, _⟩ := v.found (v.live active)
  have pos : 0 < b.count := by
    rw [v.count]
    exact List.countP_pos_iff.mpr ⟨_, mem, used⟩
  refine ⟨Nat.sub_add_cancel pos, rfl, rfl, found, by simp [lookup, retired], ?_⟩
  intro j other
  simp [lookup, retired, other]

theorem no_replay (v : Valid b) (active : b.status id = 1) (terminal : code ≠ 1)
    (xs : List (Action × Bool)) :
    let after := run (retired b id code) xs
    after.slot id = b.slot id ∧ after.owner id = b.owner id ∧ after.status id = code ∧
    (∀ j, lookup after j ≠ some id) ∧
    (∀ owner, step after (.place id owner) = none ∧ step after (.cancel id owner) = none) ∧
    (∀ n k, step after (.stale id n k) = none) := by
  let after := run (retired b id code) xs
  have kept := history (retired_valid v active terminal) xs
  have known := v.known _ active
  obtain ⟨own, slot, state⟩ := kept.keep id known
  have status : (retired b id code).status id = code := by simp [retired]
  have done : after.status id = code :=
    (state (by rw [status]; exact terminal)).trans status
  have reg : after.owner id ≠ none := by rw [show after.owner id = b.owner id from own]; exact known
  refine ⟨slot, own, done, ?_, ?_, ?_⟩
  · intro j found
    exact terminal (done.symm.trans ((kept.valid.index ..).mp found).1)
  · intro owner
    change step after _ = none ∧ step after _ = none
    simp [step, schedule, close, done, terminal, reg]
  · intro n k
    change step after _ = none
    simp [step, close, done, terminal]


/-- Releasing the lowest available slot lets the next order reuse it.
    Both inverse keys now name the same slot. The bare release helper
    would accept that stale key, so the live-status check at the public
    close paths and the occupied forward lookup at fill are essential. -/
theorem reuse (v : Valid b) (active : b.status id = 1) (terminal : code ≠ 1)
    (lower : ∀ j ∈ slots, j < b.slot id → b.occupied j)
    {next : Nat} (fresh : b.owner next = none) (owner : Nat) :
    let old := retired b id code
    let now := placed old next owner
    schedule old next owner = some now ∧ now.slot id = b.slot id ∧
    now.slot next = b.slot id ∧ lookup now (b.slot id) = some next ∧
    (∀ k, close now id k = none) ∧ release now id ≠ none := by
  let old := retired b id code
  have valid : Valid old := retired_valid v active terminal
  obtain ⟨mem, _, _⟩ := v.found (v.live active)
  have smaller : old.count < capacity := by
    have count : old.count + 1 = b.count := (released_keys v active code).1
    have bound := v.bound
    omega
  obtain ⟨inSlots, free, earlier⟩ := vacancy_first valid smaller
  have choice : vacancy old = b.slot id := by
    by_cases lt : vacancy old < b.slot id
    · have used := lower _ inSlots lt
      have ne := Nat.ne_of_lt lt
      have held : old.occupied (vacancy old) := by
        change (if vacancy old = b.slot id then false else b.occupied (vacancy old)) = true
        rw [ite_eq_right ne]
        exact used
      simp [held] at free
    · by_cases gt : b.slot id < vacancy old
      · have used := earlier _ mem gt
        simp [old, retired] at used
      · omega
  have ne : id ≠ next := fun eq => v.known _ active (eq ▸ fresh)
  let now := placed old next owner
  have oldStatus : old.status id = code := by simp [old, retired]
  have retained : now.slot id = b.slot id := by
    change (if id = next then vacancy old else old.slot id) = b.slot id
    exact ite_eq_right ne
  refine ⟨(scheduled valid).mpr ⟨fresh, smaller, rfl⟩, retained, ?_, ?_, ?_, ?_⟩
  · change (if next = next then vacancy old else old.slot next) = b.slot id
    simp [choice]
  · change lookup now _ = some next
    simp [lookup, now, placed, occupy, choice]
  · intro k
    change close now _ _ = none
    simp [close, now, placed, occupy, ne, oldStatus, terminal]
  · have activeNow : now.occupied (b.slot id) := by simp [now, placed, occupy, choice]
    have pos : now.count > 0 := Nat.succ_pos _
    obtain ⟨lo, hi⟩ := member.mp mem
    change release now id ≠ none
    simp [release, retained, lo, hi, activeNow, pos]

/-- The persisted count is exactly the cardinality of live IDs. Filtering
    the forward table by occupancy yields each active order once. -/
theorem active_orders (xs : List (Action × Bool)) :
    let b := run empty xs
    let orders := slots.filterMap (lookup b)
    orders.Nodup ∧ orders.length = b.count ∧ b.count ≤ 64 ∧
      ∀ x, x ∈ orders ↔ b.status x = 1 := by
  have v := reachable xs
  refine ⟨?_, ?_, v.bound, ?_⟩
  · apply List.pairwise_filterMap.mpr
    apply List.Pairwise.imp _ distinct
    intro i j diff x first y second same
    subst y
    exact diff (v.unique first second)
  · exact List.length_filterMap_eq_countP.trans (snapshot v).2.1.symm
  · intro x
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, _, found⟩
      exact ((v.index ..).mp found).1
    · intro live
      have found := v.live live
      exact ⟨_, (v.found found).1, found⟩

theorem rollback (b : Book) (a : Action) (ok : Bool)
    (failed : ok = false ∨ step b a = none) : commit b a ok = b := by
  rcases failed with rfl | reject
  · rfl
  · simp [commit, reject]

end SoraSwap.TwammSlots
