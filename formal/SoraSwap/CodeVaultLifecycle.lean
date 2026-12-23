/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultIndex

/-!
The bounded lifecycle loop of vaults/manager.ko on the single-vault
directory. The host admits the entry, supplies a monotone block height
(Vault.Step.advance) and executes configuration of the external trigger
atomically. This model does not assume that a scheduled tick ever runs.
-/
namespace SoraSwap.CodeVaultLifecycle
open Vault CodeVaultIndex

variable {n m : Nat}

structure Schedule where
  enabled : Bool
  cadence : Nat
  maxItems : Nat
  nextSlot : Nat
  cursor : Nat
  lastSlot : Nat
  lastProcessed : Nat
  deriving DecidableEq

def initial : Schedule := ⟨false, 0, 16, 0, 1, 0, 0⟩

def configure (d : Schedule) (slot : Nat) (cadence maxItems enabled : Int) : Option Schedule :=
  if cadence ≥ 0 ∧ maxItems > 0 ∧ maxItems ≤ 16 ∧ (enabled = 0 ∨ enabled = 1) ∧
      (enabled = 1 → cadence > 0) then
    some { d with
      enabled := decide (enabled = 1), cadence := cadence.toNat,
      maxItems := maxItems.toNat, nextSlot := slot + cadence.toNat }
  else none

theorem configured {d t : Schedule} {slot : Nat} {cadence maxItems enabled : Int}
    (ok : configure d slot cadence maxItems enabled = some t) :
    0 < t.maxItems ∧ t.maxItems ≤ 16 ∧ (t.enabled → 0 < t.cadence) ∧
    t.nextSlot = slot + t.cadence ∧ t.cursor = d.cursor ∧ t.lastSlot = d.lastSlot ∧
    t.lastProcessed = d.lastProcessed := by
  unfold configure at ok
  split at ok
  · cases ok
    simp
    omega
  · contradiction

abbrev Due (slot : Nat) (d : Schedule) : Prop :=
  d.enabled = true ∧ d.nextSlot ≤ slot

def start (next : Nat) (d : Schedule) : Nat :=
  if d.cursor = 0 ∨ next ≤ d.cursor then 1 else d.cursor

/-- One unit of the item budget is spent per position, even for absent or paid rows. -/
def positions (next remaining i : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if remaining = 0 ∨ next ≤ i then []
    else i :: positions next (remaining - 1) (i + 1) fuel

theorem positions_exact (next remaining i fuel : Nat) :
    positions next remaining i fuel =
      List.range' i (min fuel (min remaining (next - i))) := by
  induction fuel generalizing remaining i with
  | zero => simp [positions]
  | succ fuel ih =>
    rw [positions]
    split
    · rw [show min (fuel + 1) (min remaining (next - i)) = 0 by omega]
      rfl
    · rw [show min (fuel + 1) (min remaining (next - i)) =
          min fuel (min (remaining - 1) (next - (i + 1))) + 1 by omega,
        List.range'_succ, ih]

def slots (next : Nat) (d : Schedule) := positions next d.maxItems (start next d) 16

def count (next : Nat) (d : Schedule) :=
  min 16 (min d.maxItems (next - start next d))

theorem slots_exact (next : Nat) (d : Schedule) :
    slots next d = List.range' (start next d) (count next d) :=
  positions_exact _ _ _ _

theorem visited_iff {i next : Nat} {d : Schedule} :
    i ∈ slots next d ↔ start next d ≤ i ∧ i < start next d + count next d := by
  rw [slots_exact, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨i - start next d, by omega, by omega⟩

theorem visits (next : Nat) (d : Schedule) :
    (slots next d).Nodup ∧ (slots next d).length = count next d ∧
    (slots next d).length ≤ 16 ∧ (slots next d).length ≤ d.maxItems ∧
    ∀ i ∈ slots next d, 0 < i ∧ i < next := by
  have pos : 0 < start next d := by unfold start; split <;> omega
  refine ⟨by rw [slots_exact]; exact List.nodup_range' _, by rw [slots_exact, List.length_range'],
    ?_, ?_, ?_⟩
  · rw [slots_exact, List.length_range']; exact Nat.min_le_left _ _
  · rw [slots_exact, List.length_range']; unfold count; omega
  · intro i hi
    have h := visited_iff.mp hi
    unfold count at h
    omega

def names (x : Index m) (d : Schedule) := (slots x.next d).filterMap x.byIndex

/-- The waiting, ready and paid constructors denote source values 1, 3 and 2. -/
def promote (s : State n m) (id : Fin m) : Status :=
  match (s.request id).map Request.due with
  | some due => if s.status id = .waiting ∧ due ≤ s.slot then .ready else s.status id
  | none => s.status id

def mark (s : State n m) (id : Fin m) : State n m :=
  { s with status := fun j => if j = id then promote s id else s.status j }

def scan (s : State n m) : List (Fin m) → State n m
  | [] => s
  | id :: ids => scan (mark s id) ids

variable {c : Config n} {auth : Ledger.Admit n} {s : State n m} {b f : Book n m}
  {d : Schedule} {id : Fin m}

private theorem unchanged (same : promote s id = s.status id) : mark s id = s := by
  have eq : (fun j => if j = id then promote s id else s.status j) = s.status := by
    funext j
    split
    · subst j; exact same
    · rfl
  unfold mark
  rw [eq]

theorem mark_step (c : Config n) (auth : Ledger.Admit n) (s : State n m) (id : Fin m) :
    mark s id = s ∨ Step c auth s (.tick id) (mark s id) := by
  cases h : s.request id with
  | none => exact .inl (unchanged (by simp [promote, h]))
  | some r =>
    by_cases ok : s.status id = .waiting ∧ r.due ≤ s.slot
    · right
      have ready : promote s id = .ready := by simp [promote, h, ok]
      unfold mark
      rw [ready]
      exact .tick _ _ r h ok.1 ok.2
    · exact .inl (unchanged (by simp [promote, h, ok]))

private theorem once (s : State n m) (i j : Fin m) :
    promote (mark s i) j = promote s j := by
  by_cases eq : j = i
  · subst j
    cases h : s.request i with
    | none => simp [promote, mark, h]
    | some r =>
      by_cases mature : s.status i = .waiting ∧ r.due ≤ s.slot <;>
        simp [promote, mark, h, mature]
  · simp [promote, mark, eq]

theorem scan_exact (s : State n m) (ids : List (Fin m)) :
    scan s ids = {s with status := fun j => if j ∈ ids then promote s j else s.status j} := by
  induction ids generalizing s with
  | nil => simp [scan]
  | cons i ids ih =>
    rw [scan, ih]
    simp only [once]
    congr 1
    funext j
    by_cases mem : j ∈ ids <;> simp [mark, mem]
    split <;> subst_vars <;> rfl

theorem scan_run (c : Config n) (auth : Ledger.Admit n) (s : State n m) (ids : List (Fin m)) :
    Run c auth s (scan s ids) := by
  suffices ∀ u, Run c auth s u → Run c auth s (scan u ids) from this s (.refl _)
  induction ids with
  | nil => exact fun _ prior => prior
  | cons i ids ih =>
    intro u prior
    rw [scan]
    apply ih
    rcases mark_step c auth u i with eq | step
    · rw [eq]; exact prior
    · exact .next prior step

private theorem scan_later (c : Config n) (s : State n m) (x : Index m) (ids : List (Fin m))
    (prior : Later c b ⟨s,x⟩) : Later c b ⟨scan s ids,x⟩ := by
  induction ids generalizing s with
  | nil => exact prior
  | cons i ids ih =>
    rw [scan]
    apply ih
    rcases mark_step c (fun _ _ => false) s i with eq | step
    · rw [eq]; exact prior
    · exact prior.next step rfl

def finish (d : Schedule) (slot next processed : Nat) : Schedule :=
  let index := start next d + processed
  {d with
    cursor := if next ≤ index then 1 else index, lastSlot := slot,
    lastProcessed := processed, nextSlot := slot + d.cadence}

def tick (b : Book n m) (d : Schedule) : Book n m × Schedule :=
  if Due b.state.slot d then
    (⟨scan b.state (names b.index d), b.index⟩,
      finish d b.state.slot b.index.next (slots b.index.next d).length)
  else (b,d)

theorem idle (skip : d.enabled = false ∨ b.state.slot < d.nextSlot) : tick b d = (b,d) := by
  have h : ¬ Due b.state.slot d := by
    intro due
    rcases skip with disabled | early
    · exact Bool.false_ne_true (disabled.symm.trans due.1)
    · exact (Nat.not_le_of_lt early) due.2
  simp [tick, h]

theorem tick_run (c : Config n) (auth : Ledger.Admit n) (b : Book n m) (d : Schedule) :
    Run c auth b.state (tick b d).1.state := by
  unfold tick
  split
  · exact scan_run _ _ _ _
  · exact .refl _

theorem later (prior : Later c f b) (d : Schedule) : Later c f (tick b d).1 := by
  unfold tick
  split
  · exact scan_later c b.state b.index _ prior
  · exact prior

/-- Even an empty due scan advances the schedule. Wrapping affects the next call only. -/
theorem timing (due : Due b.state.slot d) :
    let t := (tick b d).2
    let base := start b.index.next d
    let k := count b.index.next d
    t.enabled = d.enabled ∧ t.cadence = d.cadence ∧ t.maxItems = d.maxItems ∧
    t.lastProcessed = k ∧ t.lastSlot = b.state.slot ∧ t.nextSlot = b.state.slot + d.cadence ∧
    t.cursor = (if b.index.next ≤ base + k then 1 else base + k) ∧
    0 < t.cursor ∧ (t.cursor = 1 ∨ t.cursor < b.index.next) := by
  have pos : 0 < start b.index.next d := by unfold start; split <;> omega
  simp [tick, Due, due.1, due.2, finish, (visits b.index.next d).2.1]
  split <;> omega

/-- Ledger, accounting, height, delay, full requests and index are read-only. -/
theorem frame (b : Book n m) (d : Schedule) :
    (tick b d).1 =
      ⟨{b.state with status := (tick b d).1.state.status}, b.index⟩ := by
  unfold tick
  split
  · rw [scan_exact]
  · rfl

theorem balances (b : Book n m) (d : Schedule) :
    (tick b d).1.state.ledger = b.state.ledger ∧
    (tick b d).1.state.pending = b.state.pending ∧ (tick b d).1.state.assets = b.state.assets ∧
    (tick b d).1.state.shares = b.state.shares := by
  rw [frame]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem status (b : Book n m) (d : Schedule) (id : Fin m) :
    (tick b d).1.state.status id =
      if Due b.state.slot d ∧ id ∈ names b.index d then promote b.state id
      else b.state.status id := by
  by_cases due : Due b.state.slot d
  · simp [tick, Due, due.1, due.2, scan_exact]
  · simp [tick, due]

theorem indexed {i : Nat} (ok : Valid b.index b.state)
    (row : b.index.byIndex i = some id) (d : Schedule) :
    id ∈ names b.index d ↔ start b.index.next d ≤ i ∧
      i < start b.index.next d + count b.index.next d := by
  rw [← visited_iff, names, List.mem_filterMap]
  constructor
  · rintro ⟨j, hit, found⟩
    exact (ok.unique j i id found row) ▸ hit
  · exact fun hit => ⟨i, hit, row⟩

private theorem distinct {x : Index m} (ok : Valid x s) (is : List Nat)
    (live : ∀ i ∈ is, 0 < i ∧ i < x.next) (uniq : is.Nodup) :
    (is.filterMap x.byIndex).Nodup ∧ (is.filterMap x.byIndex).length = is.length := by
  induction is with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp uniq
    obtain ⟨id, found⟩ := Option.ne_none_iff_exists'.mp ((ok.dense i).mpr (live i (by simp)))
    obtain ⟨dedup, len⟩ := ih (fun j mem => live j (by simp [mem])) nodup
    simp [found, dedup, len]
    intro j hit row
    exact fresh ((ok.unique j i id row found) ▸ hit)

/-- Every processed position in a valid book names a different request. -/
theorem listed (ok : Valid b.index b.state) (d : Schedule) :
    (names b.index d).Nodup ∧ (names b.index d).length = count b.index.next d := by
  obtain ⟨uniq, len, _, _, live⟩ := visits b.index.next d
  rw [← len]
  exact distinct ok _ live uniq

/-- There can be no more occupied positions than representable request IDs. -/
theorem capacity {x : Index m} (ok : Valid x s) : x.next ≤ m + 1 := by
  have live : ∀ i ∈ List.range' 1 (x.next - 1), 0 < i ∧ i < x.next := by
    intro i hit
    obtain ⟨j, h, rfl⟩ := List.mem_range'.mp hit
    omega
  obtain ⟨uniq, len⟩ := distinct ok _ live (List.nodup_range' _)
  have bound := uniq.length_le_of_subset (l₂ := List.finRange m)
    (fun i _ => List.mem_finRange i)
  rw [len, List.length_range', List.length_finRange] at bound
  omega

/-- An indexed request becomes ready exactly on a due, in-range, mature visit. -/
theorem newly_ready {i : Nat} {r : Request n} (ok : Valid b.index b.state)
    (row : b.index.byIndex i = some id) (found : b.state.request id = some r)
    (waiting : b.state.status id = .waiting) (d : Schedule) :
    (tick b d).1.state.status id = .ready ↔
      Due b.state.slot d ∧ start b.index.next d ≤ i ∧
      i < start b.index.next d + count b.index.next d ∧ r.due ≤ b.state.slot := by
  rw [status]
  simp [promote, found, waiting, indexed ok row d, and_assoc]
  grind

theorem accounted (ok : Valid b.index b.state) (funded : VaultRelease.Valid c b.state)
    (d : Schedule) :
    Valid (tick b d).1.index (tick b d).1.state ∧ VaultRelease.Valid c (tick b d).1.state :=
  (later (Later.refl (c := c) b) d).sound ok funded

/-- Only the scanned positions must match. Their statuses must agree and waiting
    records must have the same due heights. Balances, assets, request amounts,
    owners, and data outside the visited slice are unrestricted. -/
structure SameReads (b f : Book n m) (d : Schedule) : Prop where
  slot : b.state.slot = f.state.slot
  size : b.index.next = f.index.next
  rows : ∀ i ∈ slots b.index.next d, b.index.byIndex i = f.index.byIndex i
  statuses : ∀ id ∈ names b.index d, b.state.status id = f.state.status id
  maturity : ∀ id ∈ names b.index d, b.state.status id = .waiting →
    (b.state.request id).map Request.due = (f.state.request id).map Request.due

theorem SameReads.visited (same : SameReads b f d) (id : Fin m) :
    id ∈ names b.index d ↔ id ∈ names f.index d := by
  simp only [names, List.mem_filterMap, ← same.size]
  constructor
  · rintro ⟨i, hit, row⟩
    exact ⟨i, hit, (same.rows i hit).symm.trans row⟩
  · rintro ⟨i, hit, row⟩
    exact ⟨i, hit, (same.rows i hit).trans row⟩

private theorem SameReads.promoted (same : SameReads b f d) (hit : id ∈ names b.index d) :
    promote b.state id = promote f.state id := by
  unfold promote
  have eq := same.statuses id hit
  rw [← eq]
  by_cases waiting : b.state.status id = .waiting
  · rw [same.maturity id hit waiting, same.slot]
  · cases (b.state.request id).map Request.due <;>
      cases (f.state.request id).map Request.due <;> simp [waiting]

/-- Both visits and the observable schedule and status changes coincide. -/
theorem independent (same : SameReads b f d) :
    (tick b d).2 = (tick f d).2 ∧
    (∀ id ∈ names b.index d, (tick b d).1.state.status id = (tick f d).1.state.status id) ∧
    ∀ id, ((tick b d).1.state.status id ≠ b.state.status id ↔
      (tick f d).1.state.status id ≠ f.state.status id) := by
  have eq (id) (hit : id ∈ names b.index d) :
      (tick b d).1.state.status id = (tick f d).1.state.status id := by
    simp [status, hit, (same.visited id).mp hit, same.slot, same.promoted hit, same.statuses id hit]
  refine ⟨?_, eq, ?_⟩
  · unfold tick
    rw [same.slot, same.size]
    split <;> rfl
  · intro id
    by_cases hit : id ∈ names b.index d
    · rw [eq id hit, same.statuses id hit]
    · simp [status, ← same.visited id, hit]

end SoraSwap.CodeVaultLifecycle
