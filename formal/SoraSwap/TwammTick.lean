/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammCustody
import SoraSwap.TwammSlots

/-!
A successful native TWAMM scan in the hook manager. Occupied slots are
sampled at entry. A final fill can clear only the slot just processed.
Quotes refer to the actual observation at that order, after earlier fills.
-/
namespace SoraSwap.TwammTick

open SoraSwap.Twamm

namespace Projection

structure Book where
  initialized : Bool
  withdrawal : Bool
  enabled : Bool
  last : Nat
  cadence : Nat
  first : Nat
  most : Nat
  live : Nat
  slot : Nat → Option Nat
  order : Nat → Order
  state : Nat → State
  minimum : Nat → Nat
  venue : Bool
  quoted : Nat → Nat

structure Pick where
  slot : Nat
  id : Nat
  deriving DecidableEq

def due (b : Book) := b.last + b.cadence

def ready (b : Book) (now : Nat) :=
  b.initialized && !b.withdrawal && b.enabled && decide (due b ≤ now)

def rotation (first : Nat) :=
  (List.range 64).map fun offset => (first - 1 + offset) % 64 + 1

def sized (b : Book) (id : Nat) :=
  decide (b.minimum id ≤ amount (b.order id) (b.state id))

def alone (b : Book) (id : Nat) := sized b id && (b.state id).suspect

def scan (b : Book) (canVisit : Bool) :
    List Nat → Nat → Nat → Bool → List Pick
  | [], _, _, _ => []
  | _ :: _, 0, _, _ => []
  | _ :: _, _+1, 0, _ => []
  | slot :: rest, cap+1, live+1, fresh =>
    match b.slot slot with
    | none => scan b canVisit rest (cap+1) (live+1) fresh
    | some id =>
      if due b < (b.state id).nextSlot then scan b canVisit rest (cap+1) live fresh
      else if (alone b id && !fresh) || (sized b id && !canVisit) then []
      else if alone b id then [⟨slot, id⟩]
      else ⟨slot, id⟩ :: scan b canVisit rest cap live false

def batch (b : Book) (now : Nat) :=
  if ready b now then
    scan b (decide (due b < now) || b.venue) (rotation b.first) b.most b.live true
  else []

inductive Action where
  | small | mark | miss | swap
  deriving DecidableEq

def action (b : Book) (now id : Nat) :=
  if !sized b id then Action.small
  else if due b < now then Action.mark
  else if b.quoted id < required (b.order id) (b.state id) then Action.miss
  else Action.swap

def skipped (b : Book) (now id : Nat) :=
  let s := b.state id
  { s with
    skips := s.skips + 1
    suspect := match action b now id with
      | .small => s.suspect
      | .mark => true
      | _ => false }

def cursor (b : Book) (now : Nat) :=
  match (batch b now).getLast? with
  | none => b.first
  | some p => p.slot % 64 + 1

def processed (b : Book) (now : Nat) :=
  ((batch b now).filter fun p => decide (action b now p.id = .swap)).length

def report (b : Book) (now previous : Nat) :=
  if ready b now then (now, cursor b now, processed b now)
  else (b.last, b.first, previous)

end Projection

open Projection

variable {b : Book} {now : Nat} {p : Pick}

structure Schedule (b : Book) (canVisit : Bool) (slots : List Nat) (cap live : Nat)
    (fresh : Bool) (xs : List Pick) : Prop where
  ordered : (xs.map Pick.slot).Sublist slots
  quota : xs.length ≤ cap
  count : xs.length ≤ live
  eligible : ∀ p ∈ xs, b.slot p.slot = some p.id ∧ (b.state p.id).nextSlot ≤ due b ∧
    (sized b p.id = true → canVisit = true)
  isolated : ∀ p ∈ xs, alone b p.id = true → fresh = true ∧ xs = [p]

private theorem empty (v : Bool) (slots : List Nat) (cap live : Nat) (fresh : Bool) :
    Schedule b v slots cap live fresh [] :=
  ⟨List.nil_sublist _, Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩

theorem schedule (v : Bool) (slots : List Nat) (cap live : Nat) (fresh : Bool) :
    Schedule b v slots cap live fresh (scan b v slots cap live fresh) := by
  induction slots generalizing cap live fresh with
  | nil => exact empty _ _ _ _ _
  | cons s rest ih =>
    cases cap with
    | zero => exact empty _ _ _ _ _
    | succ c =>
      cases live with
      | zero => exact empty _ _ _ _ _
      | succ n =>
        rw [scan]
        split
        · have h := ih (c+1) (n+1) fresh
          exact ⟨h.ordered.cons _, h.quota, h.count, h.eligible, h.isolated⟩
        rename_i id occupied
        split
        · have h := ih (c+1) n fresh
          exact ⟨h.ordered.cons _, h.quota, Nat.le_succ_of_le h.count, h.eligible, h.isolated⟩
        rename_i dueNow
        split
        · exact empty _ _ _ _ _
        rename_i allowed
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at allowed
        have ok : sized b id = true → v = true := by
          intro big
          cases v
          · exact False.elim (allowed.2 ⟨big, rfl⟩)
          · rfl
        have time := Nat.le_of_not_gt dueNow
        split
        · rename_i solo
          have first : fresh = true := by
            cases fresh
            · exact False.elim (allowed.1 ⟨solo, rfl⟩)
            · rfl
          refine ⟨(List.nil_sublist _).cons_cons _, by simp, by simp, ?_, ?_⟩
          · intro q h
            obtain rfl := List.mem_singleton.mp h
            exact ⟨occupied, time, ok⟩
          · intro q h _
            obtain rfl := List.mem_singleton.mp h
            exact ⟨first, rfl⟩
        rename_i regular
        have h := ih c n false
        refine ⟨h.ordered.cons_cons _, Nat.succ_le_succ h.quota,
          Nat.succ_le_succ h.count, ?_, ?_⟩
        · intro q mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨occupied, time, ok⟩
          · exact h.eligible q later
        · intro q mem solo
          rcases List.mem_cons.mp mem with rfl | later
          · exact False.elim (regular solo)
          · cases (h.isolated q later solo).1

theorem rotation_once (first : Nat) : (rotation first).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
  intro i j hi hj different same
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  change (first - 1 + i) % 64 + 1 = (first - 1 + j) % 64 + 1 at same
  omega

theorem bounded (b : Book) (now : Nat) :
    Schedule b (decide (due b < now) || b.venue) (rotation b.first) b.most b.live true
      (batch b now) := by
  unfold batch
  split
  · exact schedule _ _ _ _ _
  · exact empty _ _ _ _ _

theorem visits_once (b : Book) (now : Nat) :
    ((batch b now).map Pick.slot).Nodup :=
  (bounded b now).ordered.nodup (rotation_once _)

theorem order_once (unique : ∀ i j id, b.slot i = some id → b.slot j = some id → i = j)
    (now : Nat) : ((batch b now).map Pick.id).Nodup := by
  apply List.pairwise_map.mpr
  have d := List.pairwise_map.mp (visits_once b now)
  apply List.Pairwise.imp_of_mem _ d
  intro p q hp hq diff same
  have s := (bounded b now).eligible
  exact diff (unique _ _ _ (s _ hp).1 (same.symm ▸ (s _ hq).1 : b.slot q.slot = some p.id))

theorem time_of_pick (mem : p ∈ batch b now) : due b ≤ now := by
  unfold batch at mem
  split at mem
  · rename_i h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  · cases mem

theorem retry_alone (mem : p ∈ batch b now) (suspect : (b.state p.id).suspect = true)
    (big : b.minimum p.id ≤ amount (b.order p.id) (b.state p.id)) :
    batch b now = [p] :=
  ((bounded b now).isolated p mem (by simp [alone, sized, suspect, big])).2

theorem cursor_range (b : Book) (now : Nat) (lo : 1 ≤ b.first) (hi : b.first ≤ 64) :
    1 ≤ cursor b now ∧ cursor b now ≤ 64 := by
  unfold cursor
  cases (batch b now).getLast? <;> simp only <;> omega

theorem recovery (late : due b < now) :
    processed b now = 0 ∧
    ∀ p ∈ batch b now, (b.state p.id).nextSlot ≤ due b ∧
      (skipped b now p.id).remaining = (b.state p.id).remaining ∧
      (skipped b now p.id).skips = (b.state p.id).skips + 1 ∧
      (sized b p.id = true → (skipped b now p.id).suspect = true) := by
  constructor
  · have noSwap (id : Nat) : action b now id ≠ .swap := by
      cases h : sized b id <;> simp [action, h, late]
    simp [processed, noSwap]
  · intro q h
    exact ⟨((bounded b now).eligible _ h).2.1, rfl, rfl, fun big => by
      simp [skipped, action, big, late]⟩

/-- With the same pre-tick snapshot, recovery handles the same batch as
    an on-time open venue, regardless of the current venue or quotes. -/
theorem replay (late : due b < now) :
    batch b now = batch { b with venue := true } (due b) := by
  have same (slots : List Nat) (cap live : Nat) (fresh : Bool) :
      scan b true slots cap live fresh =
        scan { b with venue := true } true slots cap live fresh := by
    induction slots generalizing cap live fresh with
    | nil => rfl
    | cons slot rest ih =>
      cases cap with
      | zero => rfl
      | succ c =>
        cases live with
        | zero => rfl
        | succ n =>
          rw [scan, scan]
          simp only [due, alone, sized, ih]
          cases b.slot slot <;> rfl
  unfold due at late
  simp [batch, ready, late, Nat.le_of_lt late, same, due]

structure Snapshot (b : Book) where
  slots : TwammSlots.Projection.Book
  valid : TwammSlots.Valid slots
  lookup : b.slot = TwammSlots.Projection.lookup slots
  live : b.live = slots.count
  status : ∀ id, slots.status id = 1 → (b.state id).status = .live
  cadence : 0 < b.cadence

theorem at_most_once (snap : Snapshot b) (now : Nat) :
    ((batch b now).map Pick.id).Nodup ∧
    (batch b now).length ≤ b.most ∧ (batch b now).length ≤ snap.slots.count := by
  have valid := bounded b now
  refine ⟨order_once ?_ now, valid.quota, snap.live ▸ valid.count⟩
  rw [snap.lookup]
  exact TwammSlots.unique snap.valid

theorem picked_live (snap : Snapshot b) (mem : p ∈ batch b now) :
    (b.state p.id).status = .live := by
  have present := ((bounded b now).eligible p mem).1
  rw [snap.lookup] at present
  exact snap.status _ (((TwammSlots.snapshot snap.valid).2.2.2 p.slot p.id).mp present).1

/-- The router and its authenticated trace are supplied only for an actual
    admitted swap. Neither a skipped quote nor a late tick requires a route. -/
inductive Outcome (b : Book) (now id : Nat) : Event → State → Prop where
  | skip (h : action b now id ≠ .swap) :
      Outcome b now id (.skipped (due b) now) (skipped b now id)
  | route (h : action b now id = .swap) (r : Route (b.order id) (b.state id)) :
      Outcome b now id (.routed now (amount (b.order id) (b.state id)) r.output)
        (fill (b.order id) (b.state id) now r)

theorem swap_conditions (mem : p ∈ batch b now) (h : action b now p.id = .swap) :
    now = due b ∧ b.venue = true ∧
    b.minimum p.id ≤ amount (b.order p.id) (b.state p.id) ∧
    required (b.order p.id) (b.state p.id) ≤ b.quoted p.id := by
  have time := time_of_pick mem
  have access := ((bounded b now).eligible _ mem).2.2
  unfold action at h
  split at h
  · cases h
  rename_i big
  have size : sized b p.id = true := by
    cases hs : sized b p.id <;> simp_all
  split at h
  · cases h
  rename_i onTime
  split at h
  · cases h
  rename_i quote
  specialize access size
  exact ⟨by omega, by simpa [onTime] using access, of_decide_eq_true size, by omega⟩

theorem transition {e : Event} {t : State} (snap : Snapshot b) (mem : p ∈ batch b now)
    (out : Outcome b now p.id e t) : Step (b.order p.id) (b.state p.id) e t := by
  have live := picked_live snap mem
  have arrived := ((bounded b now).eligible _ mem).2.1
  have time := time_of_pick mem
  cases out with
  | route h r =>
    obtain ⟨onTime, _, size, price⟩ := swap_conditions mem h
    exact .routed b.last b.cadence now (b.minimum p.id) (b.quoted p.id) r live snap.cadence
      onTime (Nat.le_trans arrived time) size price
  | skip h =>
    have reason : amount (b.order p.id) (b.state p.id) < b.minimum p.id ∨ due b < now ∨
        b.quoted p.id < required (b.order p.id) (b.state p.id) := by
      by_cases small : amount (b.order p.id) (b.state p.id) < b.minimum p.id
      · exact .inl small
      by_cases late : due b < now
      · exact .inr (.inl late)
      unfold action at h
      simp [sized, Nat.le_of_not_gt small, late] at h
      exact .inr (.inr h)
    have s := Step.skipped (o := b.order p.id) (due b) now (b.minimum p.id)
      (b.quoted p.id) live arrived time reason
    by_cases small : amount (b.order p.id) (b.state p.id) < b.minimum p.id
    · simpa [skipped, action, sized, small, Nat.not_le.mpr small] using s
    by_cases late : due b < now
    · simpa [skipped, action, sized, small, Nat.le_of_not_gt small, late] using s
    have miss := (reason.resolve_left small).resolve_left late
    simpa [skipped, action, sized, small, Nat.le_of_not_gt small, late, miss] using s

variable {n : Nat} {v : TwammCustody.Venue n}
  {start before after : Ledger.State n} {book finalBook : TwammCustody.Book v}

/-- Apply the observed routes and skips in scan order to the shared custody
    account. Each participant has its original row at its turn. All other
    rows, including older unpaid claims, are carried forward. -/
inductive Execute (b : Book) (now : Nat) (v : TwammCustody.Venue n) :
    List Pick → TwammCustody.Book v → Ledger.State n →
    TwammCustody.Book v → Ledger.State n → Prop where
  | done {rows l} : Execute b now v [] rows l rows l
  | next {pick : Pick} {rest left right s e t l mid finalRows finalLedger auth}
      (ticket : TwammCustody.Ticket v)
      (order : b.order pick.id = ticket.order) (state : b.state pick.id = s)
      (out : Outcome b now pick.id e t)
      (admitted : Ledger.run auth l (TwammCustody.movements ticket e) = some mid)
      (later : Execute b now v rest (left ++ (ticket, t) :: right) mid finalRows finalLedger) :
      Execute b now v (pick :: rest) (left ++ (ticket, s) :: right) l finalRows finalLedger

theorem history {xs : List Pick} (snap : Snapshot b)
    (selected : ∀ p ∈ xs, p ∈ batch b now)
    (prior : TwammCustody.History v start book before)
    (steps : Execute b now v xs book before finalBook after) :
    TwammCustody.History v start finalBook after := by
  induction steps with
  | done => exact prior
  | next ticket order state out admitted _ ih =>
    have h := transition snap (selected _ List.mem_cons_self) out
    rw [order, state] at h
    exact ih (fun _ m => selected _ (List.mem_cons_of_mem _ m)) (.update prior h admitted)

theorem custody (snap : Snapshot b) (prior : TwammCustody.History v start book before)
    (steps : Execute b now v (batch b now) book before finalBook after) (a : Ledger.Asset) :
    after.balance a v.custody = start.balance a v.custody + TwammCustody.owed a finalBook ∧
    after.supply a = start.supply a :=
  TwammCustody.custody (history snap (fun _ h => h) prior steps) a

/-- A late tick leaves the entire ledger unchanged even if many orders are
    marked or below the current minimum slice. -/
theorem recovery_ledger {xs : List Pick} (late : due b < now)
    (steps : Execute b now v xs book before finalBook after) : after = before := by
  induction steps with
  | done => rfl
  | @next pick _ _ _ _ _ _ _ _ _ _ _ ticket _ _ out admitted _ ih =>
    cases out with
    | skip =>
      simp [TwammCustody.movements, Ledger.run] at admitted
      exact ih.trans admitted.symm
    | route h =>
      cases hs : sized b pick.id <;> simp [action, hs, late] at h

theorem no_same_slot_replay (positive : 0 < b.cadence) (ok : ready b now = true)
    (previous : Nat) :
    let fresh := { b with last := (report b now previous).1 }
    ready fresh now = false ∧ batch fresh now = [] := by
  have early : ¬now + b.cadence ≤ now := by omega
  simp only [report, ok, ite_true]
  simp [batch, ready, due, early]

theorem count_bound (b : Book) (now : Nat) :
    processed b now ≤ (batch b now).length ∧ (batch b now).length ≤ b.live :=
  ⟨List.length_filter_le _ _, (bounded b now).count⟩

/-- The contract reads occupancy during the scan. Even if every earlier
    handled order freed its slot, this lookup agrees with the initial book.
    A skipped order can be represented by a non-exhausting fill here. -/
theorem before_pick (snap : Snapshot b) (earlier later : List Pick)
    (plan : batch b now = earlier ++ p :: later) (exhausted : Nat → Bool) :
    let updates := earlier.map fun q =>
      (TwammSlots.Projection.Action.fill q.slot (exhausted q.id), true)
    TwammSlots.Projection.lookup (TwammSlots.Projection.run snap.slots updates) p.slot =
      some p.id := by
  have nd := visits_once b now
  rw [plan, List.map_append, List.map_cons] at nd
  have apart := (List.nodup_append.mp nd).2.2
  have mem : p ∈ batch b now := by simp [plan]
  have stored := ((bounded b now).eligible p mem).1
  rw [snap.lookup] at stored
  refine Eq.trans (TwammSlots.batch_lookup snap.valid _ ?_) stored
  intro pair h
  obtain ⟨q, prior, rfl⟩ := List.mem_map.mp h
  refine ⟨q.slot, exhausted q.id, rfl, ?_⟩
  intro eq
  exact apart q.slot (List.mem_map_of_mem prior) p.slot List.mem_cons_self eq.symm

end SoraSwap.TwammTick
