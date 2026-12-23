/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger
import SoraSwap.Reserves

/-!
One initialized PolicyManager. Amounts and prices use 10⁻²⁸ units. Assume
authenticated role checks, accurate storage reads, valid owner-configured
controls at each call, stable asset precision and representable arithmetic.
One expiry models either direct expiry or one selected lifecycle item.
Assume a consistent live index, correct selection and atomic execution,
with no unrelated spending of the attributed reserve. No oracle truth,
signature verification or automation progress is assumed in the accounting.
-/
namespace SoraSwap.CoverExecution
open Ledger
variable {n : Nat}

structure Config (n : Nat) where
  owner : Fin n
  vault : Fin n
  asset : Asset
  tick : Nat

structure Controls (n : Nat) where
  oracle : Fin n
  stale : Nat
  withdrawalOnly : Bool
  safeMode : Bool
  backlog : Nat
  cap : Nat
  configured : Bool
  rate : Nat
  minTerm : Nat
  maxTerm : Nat
  minDuration : Nat
  minCount : Nat
  minPayout : Nat
  width : Nat

structure Terms where
  lower : Int
  upper : Int
  payout : Nat
  term : Nat
  duration : Nat
  required : Nat
  notional : Nat
  premium : Nat

structure Observation where
  price : Int
  slot : Nat
  flags : Int
  attestation : Int

structure Progress where
  armed : Bool
  start : Nat
  elapsed : Nat
  count : Nat
  last : Int
  price : Int
  attestation : Int

structure Ticket (n : Nat) where
  owner : Fin n
  terms : Terms
  opened : Nat
  status : Nat
  track : Progress
  ready : Nat
  paid : Nat

structure State (n : Nat) where
  ledger : Ledger.State n
  book : List (Ticket n)
  reserved : Nat
  live : Nat
  premiums : Nat
  settled : Nat

inductive Call (n : Nat)
  | fund (q : Nat)
  | withdraw (recipient : Fin n) (q : Nat)
  | buy (terms : Terms)
  | observe (id : Nat) (o : Observation)
  | claim (id : Nat) (push : Bool)
  | expire (id : Nat)

namespace Projection

def initial (l : Ledger.State n) : State n := ⟨l, [], 0, 0, 0, 0⟩

def nextId (s : State n) := s.book.length + 1

def lookup (s : State n) (id : Nat) :=
  if id > 0 then s.book[id - 1]? else none

def cash (c : Config n) (s : State n) := s.ledger.balance c.asset c.vault

def move (c : Config n) (auth : Admit n) (s : State n) (src dst : Fin n) (q : Nat) :=
  if src ≠ dst then step auth s.ledger ⟨c.asset, .transfer src dst q⟩ else none

def issue (actor : Fin n) (now : Nat) (a : Terms) : Ticket n :=
  ⟨actor, a, now, 1, ⟨false, 0, 0, 0, -1, 0, 0⟩, 0, 0⟩

abbrev eligible (c : Config n) (k : Controls n) (a : Terms) :=
  k.withdrawalOnly = false ∧ k.safeMode = false ∧ k.backlog ≤ k.cap ∧
  k.configured = true ∧ k.stale ≥ 1 ∧ a.lower ≥ 0 ∧ a.upper > a.lower ∧
  (a.upper - a.lower) * 10000 ≥ a.upper * k.width ∧ a.payout ≥ k.minPayout ∧
  a.payout / c.tick * c.tick = a.payout ∧ a.notional > 0 ∧
  a.term ≥ k.minTerm ∧ a.term ≤ k.maxTerm ∧ a.duration ≥ k.minDuration ∧
  a.duration ≤ a.term ∧ a.required ≥ k.minCount ∧ a.required ≤ 64

abbrev accepted (k : Controls n) (actor : Fin n) (now : Nat) (x : Ticket n) (o : Observation) :=
  k.oracle = actor ∧ x.status = 1 ∧ o.price ≥ 0 ∧ o.flags = 0 ∧ o.attestation > 0 ∧
  now ≥ o.slot ∧ now - o.slot ≤ k.stale ∧ o.slot > x.opened ∧ (o.slot : Int) > x.track.last

abbrev breached (x : Ticket n) (o : Observation) :=
  o.price < x.terms.lower ∨ o.price > x.terms.upper

abbrev continuing (k : Controls n) (x : Ticket n) (o : Observation) :=
  x.track.count > 0 ∧ (o.slot : Int) - x.track.last ≤ k.stale

def advance (k : Controls n) (x : Ticket n) (o : Observation) : Progress :=
  let p : Progress := ⟨x.track.armed, 0, 0, 0, o.slot, o.price, o.attestation⟩
  if breached x o then
    if continuing k x o then
      { p with
        start := x.track.start, count := x.track.count + 1,
        elapsed := x.track.elapsed + ((o.slot : Int) - x.track.last).toNat }
    else if x.track.armed ∧ o.slot ≤ x.opened + x.terms.term then
      { p with start := o.slot, count := 1 }
    else p
  else { p with armed := true }

abbrev mature (k : Controls n) (x : Ticket n) (o : Observation) :=
  breached x o ∧ continuing k x o ∧
    (advance k x o).elapsed ≥ x.terms.duration ∧ (advance k x o).count ≥ x.terms.required

def record (k : Controls n) (now : Nat) (x : Ticket n) (o : Observation) :=
  if mature k x o then { x with status := 2, ready := now, track := advance k x o }
  else { x with track := advance k x o }

abbrev expirable (k : Controls n) (now : Nat) (x : Ticket n) :=
  x.status = 1 ∧ now > x.opened + x.terms.term + k.stale ∧
    (x.track.count = 0 ∨ (now : Int) > x.track.last + 2 * (k.stale : Int))

abbrev authorized (c : Config n) (s : State n) (actor : Fin n) (now : Nat) (x : Ticket n) (push : Bool) :=
  if push then now ≥ x.ready + 7200 else x.owner = actor ∧ cash c s ≥ x.terms.payout

def close (s : State n) (id : Nat) (x : Ticket n) (paid : Bool) (out : Ledger.State n) : State n :=
  let q := x.terms.payout
  let y := if paid then { x with status := 3, paid := q } else { x with status := 4 }
  { s with
    ledger := out, book := s.book.set (id - 1) y, reserved := s.reserved - q,
    live := s.live - 1, settled := if paid then s.settled + q else s.settled }

def execute (c : Config n) (k : Controls n) (auth : Admit n) (s : State n)
    (actor : Fin n) (now : Nat) : Call n → Option (State n)
  | .fund q =>
    if q > 0 then
      (move c auth s actor c.vault q).map fun out => { s with ledger := out }
    else none
  | .withdraw dst q =>
    if c.owner = actor ∧ q > 0 ∧ cash c s ≥ s.reserved + q then
      (move c auth s c.vault dst q).map fun out => { s with ledger := out }
    else none
  | .buy a =>
    if eligible c k a ∧ a.premium * 10000 ≥ a.payout * k.rate ∧ s.live < 64 ∧
        cash c s ≥ s.reserved ∧ cash c s + a.premium ≥ s.reserved + a.payout then
      (move c auth s actor c.vault a.premium).map fun out =>
        { s with
          ledger := out, book := s.book ++ [issue actor now a], live := s.live + 1,
          reserved := s.reserved + a.payout, premiums := s.premiums + a.premium }
    else none
  | .observe id o => (lookup s id).bind fun x =>
    if accepted k actor now x o then
      some { s with book := s.book.set (id - 1) (record k now x o) }
    else none
  | .claim id push => (lookup s id).bind fun x =>
    if authorized c s actor now x push ∧ x.status = 2 ∧ x.paid = 0 ∧
        x.terms.payout > 0 ∧ s.reserved ≥ x.terms.payout then
      (move c auth s c.vault x.owner x.terms.payout).map fun out => close s id x true out
    else none
  | .expire id => (lookup s id).bind fun x =>
    if expirable k now x ∧ s.reserved ≥ x.terms.payout then
      some (close s id x false s.ledger)
    else none

def applyCall (c : Config n) (k : Controls n) (auth : Admit n) (s : State n)
    (actor : Fin n) (now : Nat) (call : Call n) :=
  (execute c k auth s actor now call).getD s

end Projection

open Projection
variable {c : Config n} {s t : State n} {auth : Admit n} {k : Controls n}
  {id q now : Nat} {actor dst : Fin n} {a : Terms} {o : Observation} {push : Bool}
  {x : Ticket n} {call : Call n} {l : Ledger.State n}

structure Payment (c : Config n) (s : State n) (src dst : Fin n) (q : Nat)
    (out : Ledger.State n) : Prop where
  distinct : src ≠ dst
  backed : Backed s.ledger → Backed out
  supply : out.supply = s.ledger.supply
  debit : out.balance c.asset src + q = s.ledger.balance c.asset src
  credit : out.balance c.asset dst = s.ledger.balance c.asset dst + q
  other : ∀ i, i ≠ src → i ≠ dst → out.balance c.asset i = s.ledger.balance c.asset i
  frame : ∀ coin, coin ≠ c.asset → out.balance coin = s.ledger.balance coin

theorem payment (ok : move c auth s actor dst q = some l) : Payment c s actor dst q l := by
  unfold move at ok
  split at ok
  · rename_i distinct
    have precise := (exact_step ok).2.1
    refine ⟨distinct, Ledger.preserves ok, ?_, ?_, ?_, ?_, fun coin away => (frame ok coin away).2.2⟩
    · funext coin
      by_cases same : coin = c.asset
      · simpa [same, issued, destroyed] using (exact_step ok).2.2
      · exact (frame ok coin same).2.1
    · simpa [debit, credit, distinct] using (precise actor).2
    · simpa [debit, credit, Ne.symm distinct] using (precise dst).2
    · intro i ha hb
      simpa [debit, credit, ha, hb] using (precise i).2
  · contradiction

theorem funded (ok : execute c k auth s actor now (.fund q) = some t) :
    0 < q ∧ ∃ out, move c auth s actor c.vault q = some out ∧ t = { s with ledger := out } := by
  rw [execute] at ok
  split at ok
  · rename_i positive
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨positive, out, moved, rfl⟩
  · contradiction

theorem withdrawal (ok : execute c k auth s actor now (.withdraw dst q) = some t) :
    c.owner = actor ∧ 0 < q ∧ s.reserved + q ≤ cash c s ∧
    ∃ out, move c auth s c.vault dst q = some out ∧ t = { s with ledger := out } := by
  rw [execute] at ok
  split at ok
  · rename_i guard
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨guard.1, guard.2.1, guard.2.2, out, moved, rfl⟩
  · contradiction

theorem registration (ok : execute c k auth s actor now (.buy a) = some t) :
    eligible c k a ∧ Pricing.up (a.payout * k.rate) 10000 ≤ a.premium ∧ c.tick ∣ a.payout ∧
    s.live < 64 ∧ s.reserved ≤ cash c s ∧ s.reserved + a.payout ≤ cash c s + a.premium ∧
    lookup s (nextId s) = none ∧ lookup t (nextId s) = some (issue actor now a) ∧
    ∃ out, move c auth s actor c.vault a.premium = some out ∧
      t = { s with
        ledger := out, book := s.book ++ [issue actor now a], live := s.live + 1,
        reserved := s.reserved + a.payout, premiums := s.premiums + a.premium } := by
  rw [execute] at ok
  split at ok
  · rename_i guard
    obtain ⟨terms, price, limit, before, after⟩ := guard
    have rounded := terms.2.2.2.2.2.2.2.2.2.1
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨terms, (Reserves.Cover.premium_floor _ _ _).mp price,
      ⟨a.payout / c.tick, rounded.symm.trans (Nat.mul_comm _ _)⟩, limit, before, after,
      by simp [lookup, nextId], by simp [lookup, nextId], out, moved, rfl⟩
  · contradiction

theorem observation (ok : execute c k auth s actor now (.observe id o) = some t) :
    ∃ x, lookup s id = some x ∧ accepted k actor now x o ∧
      t = { s with book := s.book.set (id - 1) (record k now x o) } := by
  obtain ⟨x, found, result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i guard
    exact ⟨x, found, guard, (Option.some.inj result).symm⟩
  · contradiction

theorem claim (ok : execute c k auth s actor now (.claim id push) = some t) :
    ∃ x, lookup s id = some x ∧ authorized c s actor now x push ∧ x.status = 2 ∧
      x.paid = 0 ∧ 0 < x.terms.payout ∧ x.terms.payout ≤ s.reserved ∧
      ∃ out, move c auth s c.vault x.owner x.terms.payout = some out ∧
        t = close s id x true out := by
  obtain ⟨x, found, result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i guard
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp result
    exact ⟨x, found, guard.1, guard.2.1, guard.2.2.1, guard.2.2.2.1, guard.2.2.2.2, out, moved, rfl⟩
  · contradiction

theorem expiry (ok : execute c k auth s actor now (.expire id) = some t) :
    ∃ x, lookup s id = some x ∧ expirable k now x ∧ x.terms.payout ≤ s.reserved ∧
      t = close s id x false s.ledger := by
  obtain ⟨x, found, result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i guard
    exact ⟨x, found, guard.1, guard.2, (Option.some.inj result).symm⟩
  · contradiction

theorem rollback (fail : execute c k auth s actor now call = none) :
    applyCall c k auth s actor now call = s := by simp [applyCall, fail]

theorem located (found : lookup s id = some x) :
    0 < id ∧ s.book[id - 1]? = some x ∧ id - 1 < s.book.length := by
  unfold lookup at found
  split at found
  · rename_i positive
    exact ⟨positive, found, (List.getElem?_eq_some_iff.mp found).choose⟩
  · contradiction

private theorem replaced (found : lookup s id = some x) (y : Ticket n) :
    lookup { s with book := s.book.set (id - 1) y } id = some y := by
  have h := located found
  simp [lookup, h.1, List.getElem?_set_self h.2.2]

/-- An observation authorizes a claim exactly on a qualifying continuation.
    An accepted slot cannot be used again on this record. -/
theorem observed (ok : execute c k auth s actor now (.observe id o) = some t) :
    ∃ x y, lookup s id = some x ∧ lookup t id = some y ∧ accepted k actor now x o ∧
      y.track.last = o.slot ∧ (y.status = 2 ↔ mature k x o) ∧
      (y.status = 2 → y.ready = now) ∧ t.ledger = s.ledger := by
  obtain ⟨a, found, guard, rfl⟩ := observation ok
  refine ⟨a, record k now a o, found, replaced found _, guard, ?_, ?_, ?_, rfl⟩
  · have h : (advance k a o).last = o.slot := by
      unfold advance
      dsimp only
      repeat' first | rfl | split
    unfold record
    split <;> exact h
  · unfold record
    split
    · rename_i yes
      exact iff_of_true rfl yes
    · rename_i no
      exact iff_of_false (by simp [guard.2.1]) no
  · unfold record
    split <;> simp [guard.2.1]

theorem slot_replay (ok : execute c k auth s actor now (.observe id o) = some t)
    (later : Nat) (next : Observation) (old : next.slot ≤ o.slot) :
    execute c k auth t actor later (.observe id next) = none := by
  obtain ⟨_, y, _, found, _, last, _⟩ := observed ok
  have blocked : ¬accepted k actor later y next := by
    intro again
    have := again.2.2.2.2.2.2.2.2
    omega
  simp [execute, found, blocked]

/-- Both routes pay exactly the reserved payout to the buyer. Anyone else
    pushing a mature claim receives no payment. -/
theorem payout (ok : execute c k auth s actor now (.claim id push) = some t) :
    ∃ x, lookup s id = some x ∧ x.status = 2 ∧ x.paid = 0 ∧
      (push = false → x.owner = actor) ∧ (push = true → x.ready + 7200 ≤ now) ∧
      0 < x.terms.payout ∧ lookup t id = some { x with status := 3, paid := x.terms.payout } ∧
      t.reserved + x.terms.payout = s.reserved ∧ t.settled = s.settled + x.terms.payout ∧
      Payment c s c.vault x.owner x.terms.payout t.ledger := by
  obtain ⟨a, found, route, ready, fresh, positive, reserve, out, paid, rfl⟩ := claim ok
  refine ⟨a, found, ready, fresh, ?_, ?_, positive, ?_, Nat.sub_add_cancel reserve, rfl, payment paid⟩
  · intro eq
    subst push
    exact route.1
  · intro eq
    subst push
    exact route
  · exact replaced found _

def active (x : Ticket n) := if x.status = 1 ∨ x.status = 2 then 1 else 0
def due (x : Ticket n) := active x * x.terms.payout
def premium (x : Ticket n) := x.terms.premium
def total (f : Ticket n → Nat) (xs : List (Ticket n)) := (xs.map f).sum

private theorem total_set (xs : List (Ticket n)) (i : Nat) (f : Ticket n → Nat)
    (y : Ticket n) (found : xs[i]? = some x) :
    total f (xs.set i y) + f x = total f xs + f y := by
  induction xs generalizing i with
  | nil => simp at found
  | cons a tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst a
      simp [total]
      omega
    | succ j =>
      have h := ih j (by simpa using found)
      simp [total] at h ⊢
      omega

structure Sound (c : Config n) (s : State n) : Prop where
  backed : Backed s.ledger
  custody : s.reserved ≤ cash c s
  limit : s.live ≤ 64
  count : total active s.book = s.live
  reserve : total due s.book = s.reserved
  collected : total premium s.book = s.premiums
  paid : total Ticket.paid s.book = s.settled

theorem initialized (c : Config n) (backed : Backed l) : Sound c (initial l) :=
  ⟨backed, Nat.zero_le _, by change 0 ≤ 64; decide, rfl, rfl, rfl, rfl⟩

def Closed (s t : State n) := ∀ i x, lookup s i = some x → 3 ≤ x.status → lookup t i = some x

structure Preserved (c : Config n) (s t : State n) : Prop where
  sound : Sound c t
  supply : t.ledger.supply = s.ledger.supply
  stable : Closed s t

private theorem closed_set {y : Ticket n} (found : lookup s id = some x) (live : x.status < 3)
    (same : t.book = s.book.set (id - 1) y) : Closed s t := by
  intro i prior seen done
  have h := located seen
  have diff : id - 1 ≠ i - 1 := by
    intro eq
    have e := (located found).2.1
    rw [eq, h.2.1] at e
    cases e
    omega
  simp only [lookup, same, ite_eq_left h.1, List.getElem?_set_ne diff, h.2.1]

private theorem finish (safe : Sound c s) (found : lookup s id = some x)
    (paid : Bool) (status : x.status = if paid then 2 else 1)
    (fresh : paid = true → x.paid = 0) (reserve : x.terms.payout ≤ s.reserved)
    (backed : Backed l) (supply : l.supply = s.ledger.supply)
    (balance : l.balance c.asset c.vault + (if paid then x.terms.payout else 0) = cash c s) :
    Preserved c s (close s id x paid l) := by
  let y := if paid then { x with status := 3, paid := x.terms.payout } else { x with status := 4 }
  have change := fun f => total_set s.book (id - 1) f y (located found).2.1
  have count := change active
  have dueSum := change due
  have premiums := change premium
  have settlement := change Ticket.paid
  rw [safe.count] at count
  rw [safe.reserve] at dueSum
  rw [safe.collected] at premiums
  rw [safe.paid] at settlement
  have valid : x.status < 3 := by rw [status]; split <;> decide
  have cap := safe.limit
  have held := Reserves.Cover.discharge ⟨cash c s, s.reserved⟩ safe.custody x.terms.payout reserve paid
  refine ⟨⟨backed, ?_, Nat.le_trans (Nat.sub_le _ _) cap, ?_, ?_, ?_, ?_⟩,
    supply, closed_set (y := y) found valid rfl⟩
  · exact Nat.le_trans held.1 (Nat.le_of_eq (Nat.add_right_cancel (held.2.2.trans balance.symm)))
  · change total active (s.book.set (id - 1) y) = s.live - 1
    cases paid <;> simp [y, active, status] at count ⊢ <;> omega
  · change total due (s.book.set (id - 1) y) = s.reserved - x.terms.payout
    cases paid <;> simp [y, due, active, status] at dueSum ⊢ <;> omega
  · change total premium (s.book.set (id - 1) y) = s.premiums
    cases paid <;> simp [y, premium] at premiums ⊢ <;> omega
  · change total Ticket.paid (s.book.set (id - 1) y) = if paid then s.settled + x.terms.payout else s.settled
    cases paid
    · simpa [y] using settlement
    · simpa [y, fresh rfl] using settlement

theorem preserves (safe : Sound c s) (ok : execute c k auth s actor now call = some t) :
    Preserved c s t := by
  cases call with
  | fund q =>
    obtain ⟨_, out, moved, rfl⟩ := funded ok
    have pay := payment moved
    refine ⟨⟨pay.backed safe.backed, ?_, safe.limit, safe.count, safe.reserve, safe.collected, safe.paid⟩,
      pay.supply, fun _ _ seen _ => seen⟩
    exact Nat.le_trans safe.custody (Nat.le_trans (Nat.le_add_right _ q) (Nat.le_of_eq pay.credit.symm))
  | withdraw dst q =>
    obtain ⟨_, _, room, out, moved, rfl⟩ := withdrawal ok
    have pay := payment moved
    refine ⟨⟨pay.backed safe.backed, ?_, safe.limit, safe.count, safe.reserve, safe.collected, safe.paid⟩,
      pay.supply, fun _ _ seen _ => seen⟩
    exact Nat.le_of_add_le_add_right (Nat.le_trans room (Nat.le_of_eq pay.debit.symm))
  | buy terms =>
    obtain ⟨_, _, _, limit, _, room, _, _, out, moved, rfl⟩ := registration ok
    have pay := payment moved
    refine ⟨⟨pay.backed safe.backed, Nat.le_trans room (Nat.le_of_eq pay.credit.symm), limit, ?_, ?_, ?_, ?_⟩,
      pay.supply, ?_⟩
    · simpa [total, issue, active] using safe.count
    · simp [total, issue, due, active, show (s.book.map due).sum = s.reserved from safe.reserve]
    · simp [total, issue, premium, show (s.book.map premium).sum = s.premiums from safe.collected]
    · simpa [total, issue] using safe.paid
    · intro i x seen _
      have h := located seen
      simp only [lookup, ite_eq_left h.1, List.getElem?_append_left h.2.2, h.2.1]
  | observe id o =>
    obtain ⟨a, seen, guard, rfl⟩ := observation ok
    have status := guard.2.1
    have change (f : Ticket n → Nat) (same : f (record k now a o) = f a) :
        total f (s.book.set (id - 1) (record k now a o)) = total f s.book := by
      have h := total_set s.book (id - 1) f (record k now a o) (located seen).2.1
      rw [same] at h
      exact Nat.add_right_cancel h
    refine ⟨⟨safe.backed, safe.custody, safe.limit, (change active ?_).trans safe.count,
        (change due ?_).trans safe.reserve, (change premium ?_).trans safe.collected,
        (change Ticket.paid ?_).trans safe.paid⟩, rfl,
      closed_set (y := record k now a o) seen (by omega) rfl⟩
    all_goals unfold record; split <;> simp [active, due, premium, status]
  | claim id push =>
    obtain ⟨a, seen, _, status, fresh, _, reserve, out, moved, rfl⟩ := claim ok
    have pay := payment moved
    exact finish safe seen true status (fun _ => fresh) reserve (pay.backed safe.backed) pay.supply pay.debit
  | expire id =>
    obtain ⟨a, seen, timed, reserve, rfl⟩ := expiry ok
    exact finish safe seen false timed.1 (by simp) reserve safe.backed rfl rfl

/-- Any number of attempts, allowing controls, caller, ledger admission and
    time to change between calls. Failures leave both ledger and book intact. -/
inductive History (c : Config n) (s : State n) : State n → Prop where
  | start : History c s s
  | next {t : State n} (prior : History c s t) (k : Controls n) (auth : Admit n)
      (actor : Fin n) (now : Nat) (call : Call n) :
      History c s (applyCall c k auth t actor now call)

theorem accounting (safe : Sound c s) (calls : History c s t) : Preserved c s t := by
  induction calls with
  | start => exact ⟨safe, rfl, fun _ _ seen _ => seen⟩
  | @next t _ cfg policy who slot action ih =>
    unfold applyCall
    cases h : execute c cfg policy t who slot action with
    | none => exact ih
    | some out =>
      have step := preserves ih.sound h
      exact ⟨step.sound, step.supply.trans ih.supply,
        fun i a seen done => step.stable i a (ih.stable i a seen done) done⟩

theorem no_replay {u : State n} (safe : Sound c s)
    (ok : execute c k auth s actor now (.claim id push) = some t) (later : History c t u)
    (cfg : Controls n) (policy : Admit n) (who : Fin n) (slot : Nat) (route : Bool) :
    execute c cfg policy u who slot (.claim id route) = none := by
  obtain ⟨_, _, _, _, _, _, _, recorded, _⟩ := payout ok
  have closed := (accounting (preserves safe ok).sound later).stable id _ recorded (Nat.le_refl 3)
  simp [execute, closed]

private theorem before_edit {i : Nat} {y : Ticket n} (seen : lookup t id = some x)
    (book : t.book = s.book.set (i - 1) y) (pos : 0 < i) :
    lookup s id = some x ∨ (i = id ∧ y = x) := by
  obtain ⟨positive, found, _⟩ := located seen
  rw [book, List.getElem?_set] at found
  split at found
  · split at found
    · exact .inr ⟨by omega, Option.some.inj found⟩
    · contradiction
  · exact .inl (by simp [lookup, positive, found])

private theorem before_live (ok : execute c k auth s actor now call = some t)
    (seen : lookup t id = some x) (ready : x.status < 3) :
    lookup s id = some x ∨
    (∃ a, call = .buy a ∧ id = nextId s ∧ x = issue actor now a) ∨
    ∃ prior o, call = .observe id o ∧ lookup s id = some prior ∧ accepted k actor now prior o ∧
      x = record k now prior o := by
  cases call with
  | fund =>
    obtain ⟨_, _, _, rfl⟩ := funded ok
    exact .inl seen
  | withdraw =>
    obtain ⟨_, _, _, _, _, rfl⟩ := withdrawal ok
    exact .inl seen
  | buy a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := registration ok
    obtain ⟨pos, found, len⟩ := located seen
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    by_cases earlier : id - 1 < s.book.length
    · rw [List.getElem?_append_left earlier] at found
      exact .inl (by simp [lookup, pos, found])
    · have last : id - 1 = s.book.length := by omega
      simp [last] at found
      exact .inr (.inl ⟨a, rfl, by unfold nextId; omega, found.symm⟩)
  | observe i o =>
    obtain ⟨prior, known, guard, rfl⟩ := observation ok
    rcases before_edit (s := s) (i := i) seen rfl (located known).1 with prev | ⟨rfl, rfl⟩
    · exact .inl prev
    · exact .inr (.inr ⟨prior, o, rfl, known, guard, rfl⟩)
  | claim i push =>
    obtain ⟨prior, known, _, _, _, _, _, _, _, rfl⟩ := claim ok
    rcases before_edit (s := s) (i := i) (y := { prior with status := 3, paid := prior.terms.payout })
       seen rfl (located known).1 with prev | ⟨_, rfl⟩
    · exact .inl prev
    · simp at ready
  | expire i =>
    obtain ⟨prior, known, _, _, rfl⟩ := expiry ok
    rcases before_edit (s := s) (i := i) (y := { prior with status := 4 })
        seen rfl (located known).1 with prev | ⟨_, rfl⟩
    · exact .inl prev
    · simp at ready

/-- Every reachable claimable record comes from an accepted continuation
    by the configured oracle. It keeps that observation's block height even
    if unrelated operations or failed attempts intervene. -/
theorem ready_origin (calls : History c (initial l) t) (seen : lookup t id = some x)
    (ready : x.status = 2) :
    ∃ prior after k policy slot o a,
      History c (initial l) prior ∧ lookup prior id = some a ∧
      execute c k policy prior k.oracle slot (.observe id o) = some after ∧
      accepted k k.oracle slot a o ∧ mature k a o ∧ x = record k slot a o ∧
      x.ready = slot ∧ History c after t := by
  induction calls with
  | start => simp [lookup, initial] at seen
  | @next t prev cfg auth actor now call ih =>
    by_cases old : lookup t id = some x
    · obtain ⟨u, v, k, policy, slot, obs, a, first, known, ran, guard, met, same, height, tail⟩ := ih old
      exact ⟨u, v, k, policy, slot, obs, a, first, known, ran, guard, met, same, height,
        .next tail cfg auth actor now call⟩
    · unfold applyCall at seen ⊢
      cases h : execute c cfg auth t actor now call with
      | none => simp [h, old] at seen
      | some out =>
        rw [h] at seen
        rcases (before_live h seen (by omega)).resolve_left old with ⟨_, _, _, rfl⟩ | ⟨a, o, rfl, known, guard, rfl⟩
        · simp [issue] at ready
        have met : mature cfg a o := by
          unfold record at ready
          split at ready
          · assumption
          · simp [guard.2.1] at ready
        have oracle := guard.1
        subst actor
        exact ⟨t, out, cfg, auth, now, o, a, prev, known, h, guard, met, rfl,
          by rw [record, ite_eq_left met], .start⟩

/-- The individual policy's trace omits rejected calls and other IDs. It
    starts with a purchase, then accepts only oracle records under the
    controls at that observation. Product terms remain the sale's terms. -/
inductive Reports (c : Config n) (id : Nat) : Ticket n → Prop where
  | sale {k : Controls n} {auth : Admit n} {s t : State n} {actor : Fin n} {now : Nat} {a : Terms}
      (ok : execute c k auth s actor now (.buy a) = some t) (fresh : id = nextId s) :
      Reports c id (issue actor now a)
  | append {k : Controls n} {auth : Admit n} {s t : State n} {now : Nat} {o : Observation} {x : Ticket n}
      (prior : Reports c id x) (seen : lookup s id = some x)
      (ok : execute c k auth s k.oracle now (.observe id o) = some t)
      (guard : accepted k k.oracle now x o) : Reports c id (record k now x o)

theorem reports (calls : History c (initial l) t) (seen : lookup t id = some x)
    (live : x.status < 3) : Reports c id x := by
  induction calls generalizing x with
  | start => simp [initial, lookup] at seen
  | @next t prev cfg auth actor now call ih =>
    unfold applyCall at seen
    cases h : execute c cfg auth t actor now call with
    | none =>
      rw [h] at seen
      exact ih seen live
    | some out =>
      rw [h] at seen
      rcases before_live h seen live with old | ⟨_, rfl, fresh, rfl⟩ | ⟨a, o, rfl, known, guard, rfl⟩
      · exact ih old live
      · exact .sale h fresh
      · have oracle := guard.1
        subst actor
        exact .append (ih known (by rw [guard.2.1]; decide)) known h guard

def Timing (opened term : Nat) (p : Progress) :=
  p.count > 0 → p.armed = true ∧ opened < p.start ∧ p.start ≤ opened + term ∧
    p.last = (p.start : Int) + p.elapsed

theorem Reports.timing (past : Reports c id x) : Timing x.opened x.terms.term x.track := by
  induction past with
  | sale => simp [issue, Timing]
  | @append cfg policy before after slot obs prior _ _ _ guard ih =>
    have newer := guard.2.2.2.2.2.2.2.2
    have post := guard.2.2.2.2.2.2.2.1
    suffices h : Timing prior.opened prior.terms.term (advance cfg prior obs) by
      unfold record
      split <;> exact h
    unfold advance
    dsimp only
    split
    · split
      · rename_i keep
        obtain ⟨armed, started, bound, exactTime⟩ := ih keep.1
        refine fun _ => ⟨armed, started, bound, ?_⟩
        dsimp only
        omega
      · split
        · rename_i start
          exact fun _ => ⟨start.1, post, start.2, by simp⟩
        · simp [Timing]
    · simp [Timing]

theorem Reports.sale_terms (past : Reports c id x) :
    ∃ s t k policy, execute c k policy s x.owner x.opened (.buy x.terms) = some t ∧ id = nextId s := by
  induction past with
  | sale ok fresh => exact ⟨_, _, _, _, ok, fresh⟩
  | append _ _ _ _ ih => unfold record; split <;> exact ih

/-- A breach needs an earlier, accepted in-range observation. Resetting
    the breach preserves the armed flag, but clears the prior count. -/
theorem Reports.arming (past : Reports c id x) (armed : x.track.armed = true) :
    ∃ s t k policy slot o a, lookup s id = some a ∧ a.terms = x.terms ∧ a.opened = x.opened ∧
      execute c k policy s k.oracle slot (.observe id o) = some t ∧
      accepted k k.oracle slot a o ∧ ¬breached a o ∧ (o.slot : Int) ≤ x.track.last ∧
      (x.track.count > 0 → o.slot < x.track.start) := by
  induction past with
  | sale => simp [issue] at armed
  | @append cfg policy before after slot obs prior _ known ran guard ih =>
    have newer := guard.2.2.2.2.2.2.2.2
    let p := advance cfg prior obs
    have eq : (record cfg slot prior obs).track = p := by unfold record; split <;> rfl
    rw [eq] at armed ⊢
    have terms : (record cfg slot prior obs).terms = prior.terms := by unfold record; split <;> rfl
    have time : (record cfg slot prior obs).opened = prior.opened := by unfold record; split <;> rfl
    rw [terms, time]
    by_cases outside : breached prior obs
    · have earlier : prior.track.armed = true := by
        unfold p advance at armed
        rw [ite_eq_left outside] at armed
        split at armed
        · exact armed
        · split at armed <;> exact armed
      obtain ⟨u, v, k, auth, now, o, a, found, same, start, ok, valid, inside, last, first⟩ := ih earlier
      refine ⟨u, v, k, auth, now, o, a, found, same, start, ok, valid, inside, ?_⟩
      unfold p advance
      dsimp only
      rw [ite_eq_left outside]
      split
      · rename_i keep
        exact ⟨by dsimp only; omega, fun _ => first keep.1⟩
      · split <;> dsimp only <;> omega
    · refine ⟨before, after, cfg, policy, slot, obs, prior, known, rfl, rfl, ran, guard, outside, ?_⟩
      unfold p advance
      dsimp only
      rw [ite_eq_right outside]
      simp

/-- Both claim routes require a reachable, qualifying oracle continuation.
    The payout is measured against the original contract terms. Each report
    uses that call's oracle and stale window. -/
theorem payout_origin (calls : History c (initial l) s)
    (ok : execute c k auth s actor now (.claim id push) = some t) :
    ∃ x prior after cfg policy o a,
      lookup s id = some x ∧ Reports c id x ∧
      History c (initial l) prior ∧ lookup prior id = some a ∧
      execute c cfg policy prior cfg.oracle x.ready (.observe id o) = some after ∧
      History c after s ∧ accepted cfg cfg.oracle x.ready a o ∧ mature cfg a o ∧
      x.track.armed = true ∧ x.opened < x.track.start ∧ x.track.start ≤ x.opened + x.terms.term ∧
      x.track.count ≥ x.terms.required ∧ x.track.elapsed ≥ x.terms.duration ∧
      x.track.last = (x.track.start : Int) + x.track.elapsed ∧
      Payment c s c.vault x.owner x.terms.payout t.ledger := by
  obtain ⟨x, seen, ready, _, _, _, _, _, _, _, pay⟩ := payout ok
  have past := reports calls seen (by omega)
  obtain ⟨u, v, cfg, policy, slot, obs, a, before, known, ran, guard, met, same, height, later⟩ :=
    ready_origin calls seen ready
  refine ⟨x, u, v, cfg, policy, obs, a, seen, past, before, known, height.symm ▸ ran, later,
    height.symm ▸ guard, met, ?_⟩
  rw [record, ite_eq_left met] at same
  subst x
  have positive : (advance cfg a obs).count > 0 := by
    unfold advance
    dsimp only
    rw [ite_eq_left met.1, ite_eq_left met.2.1]
    simp
  obtain ⟨armed, post, inTerm, duration⟩ := past.timing positive
  exact ⟨armed, post, inTerm, met.2.2.2, met.2.2.1, duration, pay⟩

end SoraSwap.CoverExecution
