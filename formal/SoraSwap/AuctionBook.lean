/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionClose

/-!
Active epoch from configure_epoch through submit_order and cancel_order.
Positions are offsets from the fixed EpochFirstOrderIndexById. The next
index is first + rows.length. The stack is in pop order with dead entries
above EpochFreeSlotCount omitted. The name map retains cancelled records
even when their slots have been reused.
-/
namespace SoraSwap.AuctionBook
open Ledger AuctionSettlement AuctionSettlement.Projection
open AuctionClose AuctionClose.Projection

namespace Projection

structure Config where
  epoch : Nat
  first : Nat
  start : Nat
  deadline : Nat
  cap : Nat
  grid : Grid
  reserved : Nat → Bool

structure Row (n : Nat) where
  id : Nat
  owner : Fin n
  slot : Slot

structure Book (n : Nat) where
  rows : List (Row n)
  lookup : Nat → Option (Row n × Nat)
  free : List Nat
  active : Nat

variable {n : Nat}

def configure (c : Config) (owner caller : Fin n) (paused : Bool)
    (previous status now : Nat) : Option (Book n) :=
  if owner = caller ∧ paused = false ∧ status ≠ 1 ∧ previous < c.epoch ∧
      c.start < c.deadline ∧ 0 < c.grid.lower ∧ c.grid.lower ≤ c.grid.upper ∧
      0 < c.grid.spacing ∧ (c.grid.upper - c.grid.lower) % c.grid.spacing = 0 ∧
      count c.grid ≤ 64 ∧ 0 < c.cap ∧ c.cap ≤ 64 ∧ now ≤ c.start then
    some ⟨[], fun _ => none, [], 0⟩
  else none

def slots (b : Book n) := b.rows.map Row.slot

def nextIndex (c : Config) (b : Book n) := c.first + b.rows.length

def write (b : Book n) (i : Nat) (o : Row n) (rows : List (Row n))
    (stack : List Nat) (active : Nat) : Book n :=
  ⟨rows, fun id => if id = o.id then some (o,i) else b.lookup id, stack, active⟩

def insert (b : Book n) (o : Row n) :=
  match b.free with
  | [] => write b b.rows.length o (b.rows ++ [o]) [] (b.active + 1)
  | i :: stack => write b i o (b.rows.set i o) stack (b.active + 1)

def cancelled (o : Row n) : Row n := { o with slot := {o.slot with status := 2} }

def release (b : Book n) (i : Nat) (o : Row n) :=
  write b i (cancelled o) (b.rows.set i (cancelled o)) (i :: b.free) (b.active - 1)

def move (p : Pool n) (g : Grid) (auth : Admit n) (s : State n)
    (src dst : Fin n) (o : Slot) :=
  let asset := if o.bid then p.quote else p.base
  let scale := if o.bid then g.quoteScale else g.baseScale
  if 0 < o.amount then
    if src ≠ dst then step auth s ⟨asset, .transfer src dst (o.amount * unit scale)⟩ else none
  else some s

def submit (p : Pool n) (c : Config) (auth : Admit n) (s : State n) (b : Book n)
    (caller : Fin n) (paused : Bool) (now id side amount limit : Nat) : Option (Book n × State n) :=
  if paused = false ∧ (side = 1 ∨ side = 2) ∧ 0 < amount ∧ 0 < limit ∧
      c.grid.lower ≤ limit ∧ limit ≤ c.grid.upper ∧ (limit - c.grid.lower) % c.grid.spacing = 0 ∧
      c.reserved id = false ∧ (b.lookup id).isNone ∧ b.active < c.cap ∧
      c.start ≤ now ∧ now < c.deadline then
    let o : Row n := ⟨id, caller, ⟨side == 1, amount, limit, 1⟩⟩
    (move p c.grid auth s caller p.vault o.slot).map fun t => (insert b o,t)
  else none

def cancel (p : Pool n) (c : Config) (auth : Admit n) (s : State n) (b : Book n)
    (caller : Fin n) (now id : Nat) : Option (Book n × State n) := do
  let (o,i) ← b.lookup id
  if o.owner = caller ∧ o.slot.status = 1 ∧ now < c.deadline then
    (move p c.grid auth s p.vault caller o.slot).map fun t => (release b i o,t)
  else none

end Projection

open Projection

variable {n : Nat} {c : Config} {p : Pool n} {b b' : Book n} {o old : Row n} {i j : Nat}
  {auth : Admit n} {origin s t : State n} {caller owner : Fin n}
  {paused : Bool} {now id side amount limit previous status : Nat}

def Vacant (rows : List (Row n)) (i : Nat) :=
  ∃ o, rows[i]? = some o ∧ o.slot.status = 2

structure Layout (b : Book n) : Prop where
  forward : ∀ i o, b.rows[i]? = some o →
    b.lookup o.id = some (o,i) ∧ 0 < o.slot.amount ∧ (o.slot.status = 1 ∨ o.slot.status = 2)
  reverse : ∀ id o i, b.lookup id = some (o,i) →
    o.id = id ∧ (o.slot.status = 2 ∨ (o.slot.status = 1 ∧ b.rows[i]? = some o))
  distinct : b.free.Nodup
  vacancies : ∀ i, i ∈ b.free ↔ Vacant b.rows i

theorem unique (ok : Layout b) (left : b.rows[i]? = some o) (right : b.rows[j]? = some old)
    (same : o.id = old.id) : i = j := by
  have h := (ok.forward i o left).1
  rw [same, (ok.forward j old right).1] at h
  exact congrArg Prod.snd (Option.some.inj h).symm


private theorem replace (ok : Layout b) (positive : 0 < o.slot.amount)
    (state : o.slot.status = 1 ∨ o.slot.status = 2)
    (owned : b.lookup o.id = none ∨ ∃ a, b.lookup o.id = some (a,i))
    (safe : ∀ a, b.rows[i]? = some a → a.slot.status = 2 ∨ a.id = o.id)
    {rows : List (Row n)} {stack : List Nat} {active : Nat}
    (new : rows[i]? = some o) (other : ∀ j, i ≠ j → rows[j]? = b.rows[j]?)
    (distinct : stack.Nodup) (head : i ∈ stack ↔ o.slot.status = 2)
    (tail : ∀ j, i ≠ j → (j ∈ stack ↔ j ∈ b.free)) :
    Layout (write b i o rows stack active) := by
  constructor
  · intro j a found
    change rows[j]? = some a at found
    by_cases same : i = j
    · subst j
      rw [new] at found
      cases found
      exact ⟨by simp [write], positive, state⟩
    rw [other j same] at found
    obtain ⟨lookup, valid⟩ := ok.forward j a found
    have diff : a.id ≠ o.id := by
      intro eq
      rw [eq] at lookup
      rcases owned with empty | ⟨prior, previous⟩
      · rw [empty] at lookup
        contradiction
      · rw [previous] at lookup
        exact same (congrArg Prod.snd (Option.some.inj lookup))
    exact ⟨by simpa [write, diff], valid⟩
  · intro id a j found
    simp only [write] at found ⊢
    split at found
    · rename_i eq
      cases found
      exact ⟨eq.symm, state.symm.imp_right (fun live => ⟨live, new⟩)⟩
    · rename_i diff
      obtain ⟨key, h | ⟨live, atJ⟩⟩ := ok.reverse id a j found
      · exact ⟨key, .inl h⟩
      have ne : i ≠ j := by
        rintro rfl
        rcases safe a atJ with dead | eq
        · omega
        exact diff (key.symm.trans eq)
      exact ⟨key, .inr ⟨live, (other j ne).trans atJ⟩⟩
  · exact distinct
  · intro j
    change j ∈ stack ↔ Vacant rows j
    by_cases same : i = j
    · subst j
      simpa [Vacant, new] using head
    rw [tail j same, ok.vacancies, Vacant, Vacant, other j same]

private theorem append_other (rows : List (Row n)) (o : Row n) (j : Nat) (ne : rows.length ≠ j) :
    (rows ++ [o])[j]? = rows[j]? := by
  by_cases small : j < rows.length
  · exact List.getElem?_append_left small
  rw [List.getElem?_eq_none_iff.mpr (show (rows ++ [o]).length ≤ j from by simp; omega),
    List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt small)]

theorem inserted (ok : Layout b) (fresh : b.lookup o.id = none)
    (positive : 0 < o.slot.amount) (live : o.slot.status = 1) : Layout (insert b o) := by
  unfold Projection.insert
  cases stack : b.free with
  | nil =>
    apply replace ok positive (.inl live) (.inl fresh)
    · simp
    · simp
    · exact append_other _ _
    · simp
    · simp [live]
    · simp [stack]
  | cons i rest =>
    have h := ok.distinct
    rw [stack, List.nodup_cons] at h
    obtain ⟨a, atI, dead⟩ := (ok.vacancies i).mp (by simp [stack])
    apply replace ok positive (.inl live) (.inl fresh)
    · intro x found
      rw [atI] at found
      cases found
      exact .inl dead
    · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp atI).choose
    · exact fun _ diff => List.getElem?_set_ne diff
    · exact h.2
    · simp [live, h.1]
    · intro j diff
      simp [stack, Ne.symm diff]

theorem released (ok : Layout b) (atI : b.lookup id = some (o,i))
    (live : o.slot.status = 1) : Layout (release b i o) := by
  obtain ⟨key, dead | ⟨_, found⟩⟩ := ok.reverse id o i atI
  · omega
  have h := ok.forward i o found
  have outside : i ∉ b.free := by simp [ok.vacancies, Vacant, found, live]
  apply replace (o := cancelled o) ok h.2.1 (.inr rfl) (.inr ⟨o, h.1⟩)
  · intro x xAt
    rw [found] at xAt
    cases xAt
    exact .inr rfl
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).choose
  · exact fun _ diff => List.getElem?_set_ne diff
  · exact List.nodup_cons.mpr ⟨outside, ok.distinct⟩
  · simp [cancelled]
  · intro j diff
    simp [Ne.symm diff]


private theorem parts (xs : List (Row n)) (atI : xs[i]? = some old) (o : Row n) :
    ∃ l r, xs = l ++ old :: r ∧ xs.set i o = l ++ o :: r := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atI
  have split := (List.take_append_drop i xs).symm
  rw [List.drop_eq_getElem_cons lt, eq] at split
  refine ⟨_, _, split, ?_⟩
  have h : (xs.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  conv => lhs; arg 1; rw [split]
  rw [List.set_append_right _ _ (Nat.le_of_eq h), h, Nat.sub_self, List.set_cons_zero]

private theorem add (l r : List (Row n)) (o : Row n) :
    liveCount ((l ++ o :: r).map Row.slot) =
        liveCount ((l ++ r).map Row.slot) + (if o.slot.status = 1 then 1 else 0) ∧
    locked ((l ++ o :: r).map Row.slot) =
        plus (deposit o.slot) (locked ((l ++ r).map Row.slot)) := by
  constructor
  · by_cases live : o.slot.status = 1 <;>
      simp [liveCount, List.countP_append, live] <;> omega
  · induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.map_cons, locked, ih, plus]
      simp only [Nat.add_left_comm]

structure Counts (c : Config) (b : Book n) : Prop where
  count : b.active = liveCount (slots b)
  span : b.active + b.free.length = b.rows.length
  bound : b.rows.length ≤ c.cap

private theorem increase (ok : Layout b) (counts : Counts c b)
    (room : b.active < c.cap) (live : o.slot.status = 1) :
    Counts c (insert b o) ∧
    locked (slots (insert b o)) = plus (deposit o.slot) (locked (slots b)) := by
  obtain ⟨count, span, bound⟩ := counts
  unfold Projection.insert
  unfold slots at count
  cases stack : b.free with
  | nil =>
    rw [stack, List.length_nil, Nat.add_zero] at span
    obtain ⟨more, lockedEq⟩ := add b.rows [] o
    simp only [List.append_nil, live, ite_true] at more lockedEq
    exact ⟨⟨by simpa [slots, write, count] using more.symm,
      by simp [write, span], by simp [write]; omega⟩, lockedEq⟩
  | cons i rest =>
    rw [stack, List.length_cons] at span
    obtain ⟨a, atI, dead⟩ := (ok.vacancies i).mp (by simp [stack])
    obtain ⟨l, r, start, change⟩ := parts b.rows atI o
    obtain ⟨more, paid⟩ := add l r o
    obtain ⟨less, none⟩ := add l r a
    simp [live] at more
    simp [dead, deposit, plus] at less none
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · change b.active + 1 = liveCount ((b.rows.set i o).map Row.slot)
      rw [count, change, start]
      simpa [less] using more.symm
    · simp only [write, List.length_set]
      omega
    · simpa only [write, List.length_set]
    · change locked ((b.rows.set i o).map Row.slot) = plus _ (locked (b.rows.map Row.slot))
      rw [change, start, paid]
      simp [none]

private theorem decrease (ok : Layout b) (counts : Counts c b)
    (atI : b.lookup id = some (o,i)) (live : o.slot.status = 1) :
    Counts c (release b i o) ∧
    locked (slots b) = plus (deposit o.slot) (locked (slots (release b i o))) := by
  obtain ⟨_, dead | ⟨_, found⟩⟩ := ok.reverse id o i atI
  · omega
  obtain ⟨count, span, bound⟩ := counts
  obtain ⟨l, r, start, change⟩ := parts b.rows found (cancelled o)
  obtain ⟨more, paid⟩ := add l r o
  obtain ⟨less, none⟩ := add l r (cancelled o)
  simp only [live, ite_true] at more
  simp [cancelled, deposit, plus] at less none
  rw [slots, start, more] at count
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [release, write, slots, change, count, Nat.add_sub_cancel]
    simpa [cancelled] using less.symm
  · simp only [release, write, List.length_cons, List.length_set]
    omega
  · simpa only [release, write, List.length_set]
  · simp only [slots, release, write]
    rw [change, start, paid]
    simp [cancelled, none]


theorem moved {g : Grid} {src dst : Fin n} {a : Slot} (positive : 0 < a.amount)
    (live : a.status = 1) (ok : move p g auth s src dst a = some t) :
    src ≠ dst ∧
    t.balance p.base src + (deposit a).1 * unit g.baseScale = s.balance p.base src ∧
    t.balance p.quote src + (deposit a).2 * unit g.quoteScale = s.balance p.quote src ∧
    t.balance p.base dst = s.balance p.base dst + (deposit a).1 * unit g.baseScale ∧
    t.balance p.quote dst = s.balance p.quote dst + (deposit a).2 * unit g.quoteScale := by
  simp only [move, ite_eq_left positive] at ok
  split at ok
  · rename_i diff
    refine ⟨diff, ?_⟩
    cases bid : a.bid with
    | true =>
      simp only [bid, ite_true] at ok
      have frameB := (frame ok p.base p.distinct).2.2
      have fromQ := ((exact_step ok).2.1 src).2
      have toQ := ((exact_step ok).2.1 dst).2
      simpa [deposit, bid, live, frameB, debit, credit, diff, Ne.symm diff] using And.intro fromQ toQ
    | false =>
      simp only [bid, Bool.false_eq_true, ite_false] at ok
      have frameQ := (frame ok p.quote (Ne.symm p.distinct)).2.2
      have fromB := ((exact_step ok).2.1 src).2
      have toB := ((exact_step ok).2.1 dst).2
      simpa [deposit, bid, live, frameQ, debit, credit, diff, Ne.symm diff] using And.intro fromB toB
  · contradiction

structure Safe (p : Pool n) (c : Config) (origin : State n) (b : Book n) (s : State n) : Prop where
  grid : legal c.grid
  cap : c.cap ≤ 64
  layout : Layout b
  counts : Counts c b
  balances : held p (blank c.grid 0) (origin.balance p.base p.vault)
    (origin.balance p.quote p.vault) s (locked (slots b))

theorem opened (ok : configure c owner caller paused previous status now = some b) :
    Safe p c origin b origin := by
  unfold configure at ok
  split at ok
  · rename_i h
    obtain ⟨_, _, _, _, _, low, high, step, aligned, size, _, cap, _⟩ := h
    cases ok
    refine ⟨⟨low, high, step, aligned, size⟩, cap, ?_, ?_, ?_⟩
    · constructor <;> simp [Vacant]
    · exact ⟨rfl, rfl, Nat.zero_le _⟩
    · simp [held, slots, locked]
  · contradiction

theorem submitted (prev : Safe p c origin b s)
    (ok : submit p c auth s b caller paused now id side amount limit = some (b',t)) :
    Safe p c origin b' t ∧ b'.lookup id =
      some (⟨id, caller, ⟨side == 1, amount, limit, 1⟩⟩, b.free.headD b.rows.length) := by
  unfold submit at ok
  split at ok
  · rename_i h
    obtain ⟨_, _, positive, _, _, _, _, _, absent, room, _, _⟩ := h
    let a : Row n := ⟨id, caller, ⟨side == 1, amount, limit, 1⟩⟩
    obtain ⟨t', accepted, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    have valid := inserted (o := a) prev.layout (Option.isNone_iff_eq_none.mp absent) positive rfl
    obtain ⟨counts, add⟩ := increase (o := a) prev.layout prev.counts room rfl
    obtain ⟨_, _, _, base, quote⟩ := moved positive rfl accepted
    refine ⟨⟨prev.grid, prev.cap, valid, counts, ?_⟩, ?_⟩
    · have balances := prev.balances
      simp only [held, blank] at balances ⊢
      rw [add, base, quote, balances.1, balances.2]
      simp only [a, plus, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, true_and]
    · cases clear : b.free <;> simp [Projection.insert, clear, write]
  · contradiction

private theorem debit_eq {fund left extra debit before after scale : Nat}
    (eq : fund = debit + left) (start : before = extra + fund * scale)
    (payment : after + debit * scale = before) : after = extra + left * scale := by
  rw [eq, Nat.add_mul] at start
  omega

theorem refunded (prev : Safe p c origin b s)
    (ok : cancel p c auth s b caller now id = some (b',t)) :
    Safe p c origin b' t ∧ ∃ o i, b.lookup id = some (o,i) ∧ o.owner = caller ∧
      o.slot.status = 1 ∧ b'.lookup id = some (cancelled o,i) := by
  unfold cancel at ok
  cases lookup : b.lookup id with
  | none => simp [lookup] at ok
  | some pair =>
    obtain ⟨a,i⟩ := pair
    simp only [lookup, bind, Option.bind] at ok
    split at ok
    · rename_i h
      obtain ⟨own, live, _⟩ := h
      obtain ⟨t', accepted, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      have valid := released prev.layout lookup live
      obtain ⟨counts, sub⟩ := decrease prev.layout prev.counts lookup live
      obtain ⟨key, dead | ⟨_, found⟩⟩ := prev.layout.reverse id a i lookup
      · omega
      have positive := (prev.layout.forward i a found).2.1
      obtain ⟨_, base, quote, _, _⟩ := moved positive live accepted
      refine ⟨⟨prev.grid, prev.cap, valid, counts, ?_⟩, a, i, rfl, own, live, ?_⟩
      · exact ⟨debit_eq (congrArg Prod.fst sub) prev.balances.1 base,
          debit_eq (congrArg Prod.snd sub) prev.balances.2 quote⟩
      · simp [release, write, cancelled, key]
    · contradiction


/-- Committed operations in a single active epoch. Rejected calls are atomic no-ops. -/
inductive Reachable (p : Pool n) (c : Config) (origin : State n) : Book n → State n → Prop
  | openEpoch {b : Book n} {owner caller : Fin n} {paused : Bool} {previous status now : Nat} :
      configure c owner caller paused previous status now = some b → Reachable p c origin b origin
  | place {b b' : Book n} {s t : State n} {auth : Admit n} {caller : Fin n}
      {paused : Bool} {now id side amount limit : Nat} :
      Reachable p c origin b s →
      submit p c auth s b caller paused now id side amount limit = some (b',t) →
      Reachable p c origin b' t
  | revoke {b b' : Book n} {s t : State n} {auth : Admit n} {caller : Fin n} {now id : Nat} :
      Reachable p c origin b s →
      cancel p c auth s b caller now id = some (b',t) → Reachable p c origin b' t

theorem safe (trace : Reachable p c origin b s) : Safe p c origin b s := by
  induction trace with
  | openEpoch ok => exact opened ok
  | place _ ok ih => exact (submitted ih ok).1
  | revoke _ ok ih => exact (refunded ih ok).1

theorem ready (trace : Reachable p c origin b s) : Ready (slots b) := by
  have h := safe trace
  refine ⟨by simpa [slots] using Nat.le_trans h.counts.bound h.cap, ?_⟩
  intro a m
  obtain ⟨x, member, rfl⟩ := List.mem_map.mp m
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
  exact (h.layout.forward i x found).2

theorem empty (trace : Reachable p c origin b s) :
    b.active = 0 ↔ (slots b).any (fun a => a.status == 1) = false := by
  rw [(safe trace).counts.count]
  simp [liveCount, List.countP_eq_zero]

theorem bounded (trace : Reachable p c origin b s) :
    nextIndex c b = c.first + (b.active + b.free.length) ∧
    nextIndex c b ≤ c.first + c.cap ∧ nextIndex c b ≤ c.first + 64 := by
  have h := safe trace
  rw [nextIndex, h.counts.span]
  exact ⟨rfl, Nat.add_le_add_left h.counts.bound _,
    Nat.add_le_add_left (Nat.le_trans h.counts.bound h.cap) _⟩

/-- Decompose the live lookup into the precise pre-settlement prefix within
    the 64-slot window. No earlier row has the selected ID. -/
theorem locate (trace : Reachable p c origin b s) (atI : b.lookup id = some (o,i))
    (live : o.slot.status = 1) :
    i < 64 ∧ o.id = id ∧ ∃ l r, b.rows = l ++ o :: r ∧ l.length = i ∧
      (∀ x ∈ l, x.id ≠ id) ∧ slots b = l.map Row.slot ++ o.slot :: r.map Row.slot := by
  have h := safe trace
  obtain ⟨key, dead | ⟨_, found⟩⟩ := h.layout.reverse id o i atI
  · omega
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp found
  have split := (List.take_append_drop i b.rows).symm
  rw [List.drop_eq_getElem_cons lt, eq] at split
  have size : (b.rows.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  refine ⟨Nat.lt_of_lt_of_le lt (Nat.le_trans h.counts.bound h.cap), key, _, _, split, size, ?_, ?_⟩
  · intro x hit same
    obtain ⟨j, xAt⟩ := List.mem_iff_getElem?.mp hit
    have early := (List.getElem?_eq_some_iff.mp xAt).choose
    have orig : b.rows[j]? = some x := by
      conv => lhs; arg 1; rw [split]
      rw [List.getElem?_append_left early, xAt]
    have diff := unique h.layout found orig (key.trans same.symm)
    omega
  · unfold slots
    conv => lhs; arg 2; rw [split]
    simp

variable {native disable : Bool} {e : Epoch} {time k : Nat} {ys : List Slot}

theorem funded (trace : Reachable p c origin b s)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (e,time),disable⟩) :
    held p e (origin.balance p.base p.vault) (origin.balance p.quote p.vault) s (locked (slots b)) := by
  have h := safe trace
  rw [(writes.mp closed).2.2.1]
  rcases (optimal (xs := slots b) h.grid).2.2 with ⟨zero, _⟩ | ⟨_, _, win, _⟩
  · rw [zero]; exact h.balances
  · rw [win]; exact h.balances

theorem settled (trace : Reachable p c origin b s)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (e,time),disable⟩)
    (payments : History p e s (slots b) t ys k) :
    held p e (origin.balance p.base p.vault) (origin.balance p.quote p.vault) t (pending e [] ys) ∧
    liveCount ys + k = b.active ∧ ys.length ≤ 64 := by
  rw [(safe trace).counts.count]
  exact reserves (safe trace).grid (ready trace) closed (funded trace closed) payments

theorem finished (trace : Reachable p c origin b s)
    (closed : close c.grid (slots b) native 1 c.deadline now = some ⟨some (e,time),disable⟩)
    (payments : History p e s (slots b) t ys b.active) :
    t.balance p.base p.vault = origin.balance p.base p.vault ∧
    t.balance p.quote p.vault = origin.balance p.quote p.vault ∧ ∀ a ∈ ys, a.status ≠ 1 := by
  rw [(safe trace).counts.count] at payments
  exact complete (safe trace).grid (ready trace) closed (funded trace closed) payments

end SoraSwap.AuctionBook
