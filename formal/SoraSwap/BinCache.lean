/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BinIndex
import SoraSwap.BinPrice
import SoraSwap.SwapExecution
import SoraSwap.RangeGovernor

/-!
Projection of the pool price cache and the two ordered links. In each
orientation, an absent link reads as 200001. The forward link at -200001
represents FirstIndexedBin when the count is positive and 200001 when
empty. Its reflected counterpart is a ghost head for the reverse order.
-/
namespace SoraSwap.BinCache

open BinIndex

structure Pool where
  step : Int
  active : Int
  fallback : Nat
  home : Int
  cache : Int → Option Nat
  count : Nat
  next : Int → Int
  back : Int → Int

namespace Projection

def start (s : Pool) := (s.cache s.active).getD s.fallback

def init (id step : Int) : Option Pool := do
  let p ← BinPrice.price id step
  return ⟨step, id, p, id, fun _ => none, 0, fun _ => last, fun _ => last⟩

/-- Clear the new key's old anchor, link both neighbors, then repair an
unregistered active cursor in the gap. This also updates the virtual head. -/
def splice (links : Int → Int) (anchor : Bool) (a p y q x : Int) :=
  let cleared := if x = y then last else links x
  let left := if x = p then y else cleared
  let linked := if x = y ∧ q ≤ 200000 then q else left
  if anchor ∧ x = a ∧ a < y ∧ y < linked then y else linked

/-- The last free slot is held for the initial key while it is unindexed. -/
def held (s : Pool) (y : Int) := if y = s.home ∨ (s.cache s.home).isSome then 0 else 1

def ensure (s : Pool) (y : Int) : Option Pool := do
  if (s.cache y).isSome then return s
  if s.count + held s y ≥ 64 then none else
    let price ← BinPrice.price y s.step
    let (p,q) := scan s.next y 64 first
    let cache := fun x => if x = y then some price else s.cache x
    let anchor := (cache s.active).isNone
    return { s with
      cache := cache
      count := s.count + 1
      next := splice s.next anchor s.active p y q
      back := splice s.back anchor (-s.active) (-q) (-y) (-p) }

/-- A removed endpoint is stored as an absent link. Preserve the two
anchors of an active key, and redirect any dormant cursor pointing to y. -/
def bypass (links : Int → Int) (anchor : Bool) (a p y q x : Int) :=
  let linked := if x = p then q else links x
  if y = a then linked
  else if x = y then last
  else if anchor ∧ x = a ∧ linked = y then q else linked

def retire (s : Pool) (y : Int) : Option Pool := do
  let p := -s.back (-y)
  let q := s.next y
  if p ≥ y ∨ q ≤ y ∨ s.count = 0 then none else
    let price ← s.cache y
    let anchor := (s.cache s.active).isNone
    return { s with
      fallback := if y = s.active then price else s.fallback
      cache := fun x => if x = y then none else s.cache x
      count := s.count - 1
      next := bypass s.next anchor s.active p y q
      back := bypass s.back anchor (-s.active) (-q) (-y) (-p) }

end Projection

open Projection

structure Sound (s : Pool) (ids : List Int) : Prop where
  links : Index ids s.active s.next s.back
  size : s.count = ids.length
  members : ∀ x, (s.cache x).isSome = true ↔ x ∈ ids
  prices : ∀ x p, s.cache x = some p → BinPrice.price x s.step = some p
  reference : BinPrice.price s.active s.step = some (start s)
  positive : 0 < s.fallback
  room : s.home ∈ ids ∨ ids.length < 64

variable {s t : Pool} {ids : List Int} {a p y q : Int} {v : Nat}

private theorem domain (h : BinPrice.price y a = some v) : InRange y := by
  have valid := ((BinPrice.success_iff ..).mp h).1
  unfold BinPrice.valid at valid
  unfold InRange first last
  omega

theorem initialized (ok : init y a = some s) : Sound s [] := by
  unfold init at ok
  obtain ⟨_, price, rest⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj rest
  have bounded := domain price
  refine ⟨⟨empty bounded, empty ?_⟩, rfl, by simp, by simp, price, (BinPrice.range price).1,
    .inr (by decide)⟩
  change InRange (-y)
  unfold InRange first last at *
  omega

theorem impact_price (h : Sound s ids) :
    0 < start s ∧ BinPrice.minimum ≤ start s ∧ start s ≤ BinPrice.cap :=
  ⟨(BinPrice.range h.reference).1, (BinPrice.range h.reference).2.1,
    (BinPrice.range h.reference).2.2.1⟩

private theorem dormant (h : Sound s ids) (x : Int) :
    (s.cache x).isNone = true ↔ x ∉ ids := by
  rw [← h.members]
  cases s.cache x <;> simp

private theorem splice_eq {f : Int → Int} {anchor : Bool} (slot : Slot ids y (p,q))
    (ok : anchor = true ↔ a ∉ y :: ids) (hi : q ≤ last) :
    splice f anchor a p y q = insertStep ids a f p y q := by
  have lt : p < y := slot.2.2.1
  unfold last at hi
  funext x
  simp only [splice, insertStep, ok, List.mem_cons, last]
  grind

private theorem bypass_eq {f : Int → Int} {anchor : Bool}
    (ok : anchor = true ↔ a ∉ ids) (lt : p < y) :
    bypass f anchor a p y (f y) = retireStep ids a f p y := by
  funext x
  simp only [bypass, retireStep, ok]
  grind

private theorem high {f : Int → Int} (h : Valid ids a f) (slot : Slot ids y (p,q)) :
    q ≤ last := by
  rcases slot.2.1.2.1 with stop | live
  · exact Int.le_of_eq stop
  · exact Int.le_of_lt (h.bounded q live).2

/-- A repeat is inert, including at capacity. A fresh successful deposit
extends the exact registry and leaves the impact reference unchanged. -/
theorem inserted (h : Sound s ids) (ok : ensure s y = some t) :
    Sound t (if y ∈ ids then ids else y :: ids) ∧ start t = start s ∧
      (t.cache y).isSome = true ∧ t.active = s.active ∧ t.step = s.step := by
  by_cases live : y ∈ ids
  · have existsKey := (h.members y).mpr live
    simp [ensure, existsKey] at ok
    subst t
    exact ⟨by simpa [live] using h, rfl, existsKey, rfl, rfl⟩
  have miss : (s.cache y).isSome = false := Bool.eq_false_iff.mpr (mt (h.members y).mp live)
  simp only [ensure, miss, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · contradiction
  rename_i room
  obtain ⟨val, price, next⟩ := Option.bind_eq_some_iff.mp ok
  generalize slot : scan s.next y 64 first = pair at next
  obtain ⟨p,q⟩ := pair
  cases Option.some.inj next
  rw [ite_eq_right live]
  have yIn := domain price
  have valid := h.links
  have space : ids.length < 64 := by rw [← h.size]; omega
  have whereAt := finds_slot valid.next yIn live
  rw [slot] at whereAt
  have anchor : (if s.active = y then some val else s.cache s.active).isNone = true ↔
      s.active ∉ y :: ids := by
    by_cases same : s.active = y
    · simp [same]
    · simp [same, dormant h]
  have reverse : (if s.active = y then some val else s.cache s.active).isNone = true ↔
      -s.active ∉ -y :: reflect ids := by simpa using anchor
  have before : BinPrice.price s.active s.step = some (start s) := h.reference
  have same : (if s.active = y then some val else s.cache s.active).getD s.fallback =
      start s := by
    split
    · rename_i e
      rw [e, price] at before
      exact Option.some.inj before
    · rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, h.positive, ?_⟩, same, ?_, rfl, rfl⟩
  · dsimp only
    rw [splice_eq whereAt anchor (high valid.next whereAt),
        splice_eq (reverse_slot whereAt) reverse (high valid.previous (reverse_slot whereAt))]
    exact insert_both valid space yIn live slot
  · simp [h.size]
  · intro x
    by_cases eq : x = y <;> simp [eq, h.members]
  · intro x r
    dsimp only
    split
    · rintro a
      grind
    · exact h.prices x r
  · exact before.trans (congrArg some same.symm)
  · by_cases own : y = s.home
    · exact .inl (by simp [own])
    · by_cases known : s.home ∈ ids
      · exact .inl (.tail _ known)
      · refine .inr ?_
        have reserve : held s y = 1 := by simp [held, own, h.members, known]
        rw [reserve, h.size] at room
        simpa using Nat.lt_of_not_ge room
  · simp

/-- Retiring the active key preserves its cached price as the fallback.
No key remains registered solely because it is the active cursor. -/
theorem removed (h : Sound s ids) (ok : retire s y = some t) :
    Sound t (ids.erase y) ∧ start t = start s ∧ t.cache y = none ∧
      t.count + 1 = s.count ∧ t.active = s.active ∧ t.step = s.step := by
  unfold retire at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i guard
  obtain ⟨val, price, rest⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj rest
  have live := (h.members y).mp (by simp [price])
  have forward := dormant h s.active
  have reverse : (s.cache s.active).isNone = true ↔ -s.active ∉ reflect ids := by
    simpa using forward
  have left : -s.back (-y) < y := by omega
  have right : -s.next y < -y := by omega
  obtain ⟨post, count⟩ := retire_both h.links live
  have unchanged : (if s.active = y then none else s.cache s.active).getD
      (if y = s.active then val else s.fallback) = start s := by
    by_cases hit : s.active = y
    · simp [start, hit, price]
    · simp [start, hit, Ne.symm hit]
  refine ⟨⟨?_, ?_, ?_, ?_, h.reference.trans (congrArg some unchanged.symm), ?_, ?_⟩,
    unchanged, ?_, ?_, rfl, rfl⟩
  · dsimp only
    rw [Int.neg_neg, bypass_eq forward left, bypass_eq reverse right]
    exact post
  · dsimp only; have := h.size; omega
  · intro x
    rw [h.links.next.unique.mem_erase_iff]
    by_cases same : x = y <;> simp [same, h.members]
  · intro x r
    dsimp only
    split
    · simp
    · exact h.prices x r
  · dsimp only
    split
    · exact (BinPrice.range (h.prices y val price)).1
    · exact h.positive
  · have size := h.links.next.cap
    have pos := List.length_pos_of_mem live
    exact .inr (by rw [List.length_erase_of_mem live]; omega)
  · simp
  · dsimp only; omega

/-- A trade ending at a registered bin or a permitted governor movement
can reanchor the price computation without rewriting the price cache. -/
theorem moved (h : Sound s ids) (live : (s.cache y).isSome) :
    Sound {s with active := y} ids := by
  have mem := (h.members y).mp live
  refine ⟨⟨move_cursor h.links.next mem, move_cursor h.links.previous (reflected.mpr mem)⟩,
    h.size, h.members, h.prices, ?_, h.positive, h.room⟩
  obtain ⟨value, eq⟩ := Option.isSome_iff_exists.mp live
  simpa [start, eq] using h.prices y value eq

inductive Change : Pool → Pool → Prop where
  | add {s t : Pool} (y : Int) (ok : ensure s y = some t) : Change s t
  | remove {s t : Pool} (y : Int) (ok : retire s y = some t) : Change s t
  | move {s : Pool} (y : Int) (live : (s.cache y).isSome) : Change s {s with active := y}
  | unchanged {s : Pool} : Change s s

inductive History (id step : Int) : Pool → Prop where
  | firstPool {s : Pool} (ok : init id step = some s) : History id step s
  | more {s t : Pool} (prior : History id step s) (change : Change s t) : History id step t

theorem reachable (history : History y a s) :
    s.step = a ∧ ∃ keys, Sound s keys := by
  induction history with
  | firstPool ok =>
    refine ⟨?_, [], initialized ok⟩
    unfold init at ok
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    rfl
  | more _ change ih =>
    obtain ⟨stable, keys, h⟩ := ih
    cases change with
    | add _ ok =>
      have step := inserted h ok
      exact ⟨step.2.2.2.2.trans stable, _, step.1⟩
    | remove _ ok =>
      have step := removed h ok
      exact ⟨step.2.2.2.2.2.trans stable, _, step.1⟩
    | move _ live => exact ⟨stable, keys, moved h live⟩
    | unchanged => exact ⟨stable, keys, h⟩

theorem reference_after (history : History y a s) :
    BinPrice.price s.active a = some (start s) ∧ 0 < start s ∧ s.count ≤ 64 := by
  obtain ⟨stable, _, h⟩ := reachable history
  rw [← stable, h.size]
  exact ⟨h.reference, (impact_price h).1, h.links.next.cap⟩

theorem can_index (h : Sound s ids) (k : Int) :
    (ensure s k).isSome = true ↔ k ∈ ids ∨
      (ids.length + (if k = s.home ∨ s.home ∈ ids then 0 else 1) < 64 ∧
        (BinPrice.price k s.step).isSome = true) := by
  by_cases live : k ∈ ids
  · simp [ensure, (h.members k).mpr live, live]
  have absent : (s.cache k).isSome = false := Bool.eq_false_iff.mpr (mt (h.members k).mp live)
  have same : held s k = if k = s.home ∨ s.home ∈ ids then 0 else 1 := by
    simp only [held, h.members]
  cases test : BinPrice.price k s.step <;>
    by_cases space : s.count + held s k ≥ 64 <;>
      simp [ensure, absent, live, space, test, ← h.size, ← same] <;> omega

/-- No sequence of deposits, exits and trades can take the initial key's
slot. The launchpad deposit into that key always finds room in the index. -/
theorem initial_ready (history : History y a s) : (ensure s y).isSome = true := by
  have fixed : s.home = y ∧ (BinPrice.price y a).isSome = true := by
    induction history with
    | firstPool ok =>
      unfold init at ok
      obtain ⟨_, price, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      exact ⟨rfl, by simp [price]⟩
    | more _ change ih =>
      refine ⟨Eq.trans ?_ ih.1, ih.2⟩
      cases change with
      | add x ok =>
        unfold ensure at ok
        split at ok
        · cases Option.some.inj ok; rfl
        · split at ok
          · contradiction
          · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ok
            cases Option.some.inj eq; rfl
      | remove x ok =>
        unfold retire at ok
        dsimp only at ok
        split at ok
        · contradiction
        · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ok
          cases Option.some.inj eq; rfl
      | move => rfl
      | unchanged => rfl
  obtain ⟨stable, keys, h⟩ := reachable history
  apply (can_index h y).mpr
  rw [stable]
  rcases h.room with known | space
  · exact .inl (fixed.1 ▸ known)
  · exact .inr ⟨by simpa [fixed.1] using space, fixed.2⟩

theorem can_retire (h : Sound s ids) (k : Int) :
    (retire s k).isSome = true ↔ k ∈ ids := by
  by_cases live : k ∈ ids
  · have right := (h.links.next.links k (.inr (.inl live))).1
    have left := (h.links.previous.links (-k) (.inr (.inl (reflected.mpr live)))).1
    have size := h.size
    have pos := List.length_pos_of_mem live
    obtain ⟨val, present⟩ := Option.isSome_iff_exists.mp ((h.members k).mpr live)
    have guard : ¬(-s.back (-k) ≥ k ∨ s.next k ≤ k ∨ s.count = 0) := by omega
    simp [retire, guard, present, live]
  · have absent : s.cache k = none := by
      cases eq : s.cache k with
      | none => rfl
      | some v => exact False.elim (live ((h.members k).mp (by simp [eq])))
    simp only [retire, absent]
    split <;> simp [live]

/-- The swap proof uses increasing coordinates in both directions. -/
def orient (descending : Bool) (k : Int) := if descending then -k else k

def keysFor (descending : Bool) (keys : List Int) :=
  if descending then reflect keys else keys

structure View (s : Pool) (keys : List Int) (p : SwapExecution.Pool) : Prop where
  ids : p.ids = keysFor p.cfg.baseInput keys
  cursor : p.active = orient p.cfg.baseInput s.active
  direction : p.step = if p.cfg.baseInput then s.back else s.next
  fallback : p.initial = s.fallback
  snapshot : ∀ k price, s.cache k = some price →
    (p.read (orient p.cfg.baseInput k)).price = price

private theorem matches_key (d : Bool) (keys : List Int) (k : Int) :
    orient d k ∈ keysFor d keys ↔ k ∈ keys := by
  cases d <;> simp [orient, keysFor]

variable {pool : SwapExecution.Pool} {amount minOut used paid : Nat} {full : Bool}

theorem swap_start (h : Sound s ids) (view : View s ids pool) :
    pool.start = start s ∧ BinPrice.price s.active s.step = some pool.start := by
  suffices result : pool.start = start s from ⟨result, result.symm ▸ h.reference⟩
  simp only [SwapExecution.Pool.start, view.cursor, view.ids, matches_key, ← h.members]
  cases old : s.cache s.active with
  | none => simp [start, old, view.fallback]
  | some value => simp [start, old, view.snapshot _ _ old]

/-- Each fill overwrites last_traded in the original coordinate system. -/
def lastTraded (p : SwapExecution.Pool) (amount : Nat) :=
  ((SwapExecution.posted p amount).map SwapExecution.Write.key).foldl
    (fun _ k => orient p.cfg.baseInput k) (orient p.cfg.baseInput p.active)

theorem after_swap (h : Sound s ids) (view : View s ids pool)
    (ok : SwapExecution.execute pool amount minOut full = some (used, paid)) :
    let k := lastTraded pool amount
    (s.cache k).isSome = true ∧ Change s {s with active := k} ∧
      Sound {s with active := k} ids := by
  have directed : Valid pool.ids pool.active pool.step := by
    rw [view.ids, view.cursor, view.direction]
    cases pool.cfg.baseInput
    · exact h.links.next
    · exact h.links.previous
  have report := SwapExecution.execution directed ok
  obtain ⟨k, tail, _⟩ := report.cursor
  obtain ⟨pre, lastKey⟩ := List.getLast?_eq_some_iff.mp tail
  have member : k ∈ (SwapExecution.posted pool amount).map SwapExecution.Write.key := by
    rw [lastKey]; simp
  rw [report.records, List.map_map] at member
  obtain ⟨f, inPlan, rfl⟩ := List.mem_map.mp member
  have live := (report.updates f inPlan).1
  rw [view.ids] at live
  have present : (s.cache (orient pool.cfg.baseInput f.key)).isSome = true := by
    apply (h.members _).mpr
    cases direction : pool.cfg.baseInput <;>
      simp [direction, keysFor, orient, reflect] at live ⊢ <;> grind
  simp only [lastTraded, lastKey, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact ⟨present, .move _ present, moved h present⟩

theorem after_governor (h : Sound s ids) {r : RangeGovernor.State}
    (valid : RangeGovernor.Sound r) (keys : r.book.keys = ids) (cursor : r.active = s.active)
    (c : RangeGovernor.Config) (now : Nat) :
    Change s {s with active := (RangeGovernor.Projection.run c now r).active} := by
  by_cases ready : RangeGovernor.Due c now r
  · have active := (RangeGovernor.due_result valid ready).2.2.2.2.1
    rw [active]
    split
    · rename_i move
      have live := ((RangeGovernor.allowed_iff valid _).mp (Bool.and_eq_true_iff.mp move).2).1
      rw [keys] at live
      exact .move _ ((h.members _).mpr live)
    · rw [cursor]; exact .unchanged
  · rw [RangeGovernor.idle ready, cursor]; exact .unchanged

end SoraSwap.BinCache
