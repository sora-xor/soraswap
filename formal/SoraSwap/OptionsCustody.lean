/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRefunds

/-!
The cash and liability projection of OptionsFactory. Use arbitrary finite series,
position keys and ledger accounts. Assume faithful lookup and fresh position
keys, authenticated permissions, a stable settlement asset, exact representable
arithmetic and atomic ledger admission. Successful outer checks (including
pricing, utilisation, oracle, expiry and exercise rights) determine the inputs.
The cash bounds hold for every desired payout and every such choice of input.
-/
namespace SoraSwap.OptionsCustody
open Ledger
variable {n m p : Nat}

namespace Projection

structure Config (n : Nat) where
  factory : Fin n
  owner : Fin n
  asset : Asset

structure Seat (n : Nat) where
  writer : Option (Fin n)
  free : Nat
  notional : Nat
  deriving DecidableEq

structure Ticket (n m : Nat) where
  buyer : Fin n
  series : Fin m
  notional : Nat
  locked : Nat
  premium : Nat
  paid : Nat
  closed : Bool
  deriving DecidableEq

structure Book (n m p : Nat) where
  seats : Fin m → Seat n
  positions : Fin p → Option (Ticket n m)
  reserved : Nat
  free : Nat
  premiums : Nat
  settled : Nat

structure Factory (n m p : Nat) where
  ledger : Ledger.State n
  book : Book n m p

def empty (l : Ledger.State n) (m p : Nat) : Factory n m p :=
  ⟨l, ⟨fun _ => ⟨none, 0, 0⟩, fun _ => none, 0, 0, 0, 0⟩⟩

inductive Call {n : Nat} (m p : Nat) where
  | fund (series : Fin m) (amount : Nat)
  | withdraw (series : Fin m) (amount : Nat)
  | refund (series : Fin m) (sync : Bool)
  | buy (series : Fin m) (key : Fin p) (notional premium lock : Nat)
  | close (key : Fin p) (desired : Nat)
  | surplus (recipient : Fin n) (amount : Nat)

structure Leg (n m p : Nat) where
  incoming : Bool
  account : Fin n
  amount : Nat
  next : Book n m p

def idle (x : Seat n) :=
  if x.notional > 0 ∨ x.free > 0 then x else { x with writer := none }

def put {α : Type} (f : Fin m → α) (i : Fin m) (value : α) :=
  fun j => if j = i then value else f j

def prepare (c : Config n) (s : Factory n m p) (who : Fin n) : Call (n := n) m p → Option (Leg n m p)
  | .fund i q =>
    let b := s.book
    let x := b.seats i
    if 0 < q ∧ x.writer.getD who = who then
      let y := { x with writer := some who, free := x.free + q }
      some ⟨true, who, q, { b with seats := put b.seats i y, free := b.free + q }⟩
    else none
  | .withdraw i q =>
    let b := s.book
    let x := b.seats i
    if 0 < q ∧ x.writer.getD c.factory = who ∧ q ≤ x.free ∧ q ≤ b.free then
      let y := idle { x with free := x.free - q }
      some ⟨false, who, q, { b with seats := put b.seats i y, free := b.free - q }⟩
    else none
  | .refund i sync =>
    let b := s.book
    let x := b.seats i
    if (sync → who = c.owner) ∧ x.notional = 0 ∧ x.free ≤ b.free ∧ (0 < x.free → x.writer.isSome) then
      let y := { x with writer := none, free := 0 }
      some ⟨false, x.writer.getD c.factory, x.free,
        { b with seats := put b.seats i y, free := b.free - x.free }⟩
    else none
  | .buy i key q premium lock =>
    let b := s.book
    let x := b.seats i
    if b.positions key = none ∧ 0 < q ∧ 0 < premium ∧ q ≤ lock ∧ lock ≤ x.free ∧ lock ≤ b.free ∧
        b.reserved + lock + (b.free - lock) ≤ s.ledger.balance c.asset c.factory then
      let pos : Ticket n m := ⟨who, i, q, lock, premium, 0, false⟩
      let y := { x with notional := x.notional + q, free := x.free - lock + premium }
      some ⟨true, who, premium, { b with
        seats := put b.seats i y, positions := put b.positions key (some pos)
        reserved := b.reserved + lock, free := b.free - lock + premium, premiums := b.premiums + premium }⟩
    else none
  | .close key desired =>
    let b := s.book
    (b.positions key).bind fun pos =>
      let x := b.seats pos.series
      if pos.closed = false ∧ pos.locked ≤ b.reserved ∧ pos.notional ≤ x.notional then
        let payout := min desired pos.locked
        let released := pos.locked - payout
        let done := { pos with locked := 0, paid := payout, closed := true }
        let y := idle { x with free := x.free + released, notional := x.notional - pos.notional }
        some ⟨false, pos.buyer, payout, { b with
          seats := put b.seats pos.series y, positions := put b.positions key (some done)
          reserved := b.reserved - pos.locked, free := b.free + released, settled := b.settled + payout }⟩
      else none
  | .surplus dst q =>
    if who = c.owner ∧ 0 < q ∧ s.book.reserved + s.book.free + q ≤ s.ledger.balance c.asset c.factory
    then some ⟨false, dst, q, s.book⟩ else none

def pay (c : Config n) (auth : Admit n) (l : Ledger.State n) (leg : Leg n m p) :=
  if leg.amount = 0 then some l
  else if leg.account = c.factory then none
  else if leg.incoming then step auth l ⟨c.asset, .transfer leg.account c.factory leg.amount⟩
  else step auth l ⟨c.asset, .transfer c.factory leg.account leg.amount⟩

def execute (c : Config n) (auth : Admit n) (s : Factory n m p) (who : Fin n)
    (input : Call (n := n) m p) : Option (Factory n m p) :=
  (prepare c s who input).bind fun leg => (pay c auth s.ledger leg).map fun l => ⟨l, leg.next⟩

def applyCall (c : Config n) (auth : Admit n) (s : Factory n m p) (who : Fin n)
    (input : Call (n := n) m p) := (execute c auth s who input).getD s

end Projection
open Projection

variable {c : Config n} {s t : Factory n m p} {who : Fin n} {input : Call (n := n) m p}
  {auth : Admit n} {leg : Leg n m p} {l out : Ledger.State n} {i : Fin m} {key : Fin p}

def total (f : Fin m → Nat) := ((List.finRange m).map f).sum

def value (metric : Ticket n m → Nat) (pos : Option (Ticket n m)) :=
  (pos.map metric).getD 0

def openAt (i : Fin m) (x : Ticket n m) :=
  if x.series = i ∧ x.closed = false then x.notional else 0

structure Exact (b : Book n m p) : Prop where
  free : total (fun i => (b.seats i).free) = b.free
  reserved : total (fun k => value Ticket.locked (b.positions k)) = b.reserved
  premiums : total (fun k => value Ticket.premium (b.positions k)) = b.premiums
  settled : total (fun k => value Ticket.paid (b.positions k)) = b.settled
  openSum : ∀ i, total (fun k => value (openAt i) (b.positions k)) = (b.seats i).notional
  positive : ∀ k x, b.positions k = some x → 0 < x.notional
  unpaid : ∀ k x, b.positions k = some x → x.closed = false → x.paid = 0
  writer : ∀ i, 0 < (b.seats i).free ∨ 0 < (b.seats i).notional → (b.seats i).writer.isSome

structure Sound (c : Config n) (s : Factory n m p) : Prop where
  exact : Exact s.book
  ledger : Backed s.ledger
  backing : s.book.reserved + s.book.free ≤ s.ledger.balance c.asset c.factory

theorem started (c : Config n) (m p : Nat) (backed : Backed l) : Sound c (empty l m p) := by
  have zero {r : Nat} (xs : List (Fin r)) : (xs.map (fun _ => 0 : Fin r → Nat)).sum = 0 := by
    induction xs <;> simp_all
  refine ⟨?_, backed, Nat.zero_le _⟩
  constructor <;> simp [empty, total, zero, value]

theorem delta {α : Type} (f : Fin m → α) (i : Fin m) (x : α) (v : α → Nat) :
    total (fun j => v (put f i x j)) + v (f i) = total (fun j => v (f j)) + v x := by
  have h := Ledger.sum_change (fun j => v (put f i x j)) (fun j => v (f j)) i
     (by intro j away; simp [put, away]) _ (List.nodup_finRange m) (List.mem_finRange i)
  simpa [total, put] using h

theorem unpack (ok : execute c auth s who input = some t) :
    ∃ u, prepare c s who input = some u ∧ pay c auth s.ledger u = some t.ledger ∧ t.book = u.next := by
  obtain ⟨u, ready, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v, moved, rfl⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨u, ready, moved, rfl⟩

def Seated (x : Seat n) := 0 < x.free ∨ 0 < x.notional → x.writer.isSome = true

theorem idle_fields (x : Seat n) :
    (idle x).free = x.free ∧ (idle x).notional = x.notional ∧ (Seated x → Seated (idle x)) := by
  unfold idle Seated
  split <;> simp_all

private theorem updateSeat {b : Book n m p} (e : Exact b) (y : Seat n) (next : Nat)
    (free : next + (b.seats i).free = b.free + y.free)
    (same : y.notional = (b.seats i).notional) (seat : Seated y) :
    Exact { b with seats := put b.seats i y, free := next } := by
  refine ⟨?_, e.reserved, e.premiums, e.settled, ?_, e.positive, e.unpaid, ?_⟩
  · have sum := delta b.seats i y Seat.free
    rw [e.free] at sum
    exact Nat.add_right_cancel (sum.trans free.symm)
  · intro j
    rw [e.openSum]
    by_cases eq : j = i <;> simp [put, eq, same]
  · intro j h
    by_cases eq : j = i
    · simpa [put, eq] using seat (by simpa [put, eq] using h)
    · simpa [put, eq] using e.writer j (by simpa [put, eq] using h)

private theorem updateTicket {b : Book n m p} (e : Exact b)
    (y : Seat n) (x : Ticket n m) (locked free premiums paid : Nat)
    (seat : Seated y)
    (positive : 0 < x.notional)
    (cleared : x.closed = false → x.paid = 0)
    (cash : free + (b.seats i).free = b.free + y.free)
    (sum : ∀ (v : Ticket n m → Nat) old new,
      (v = Ticket.locked ∧ old = b.reserved ∧ new = locked) ∨
      (v = Ticket.premium ∧ old = b.premiums ∧ new = premiums) ∨
      (v = Ticket.paid ∧ old = b.settled ∧ new = paid) ∨
      (∃ j, v = openAt j ∧ old = (b.seats j).notional ∧ new = (put b.seats i y j).notional) →
      new + value v (b.positions key) = old + v x) :
    Exact ⟨put b.seats i y, put b.positions key (some x), locked, free, premiums, paid⟩ := by
  have proof (v : Ticket n m → Nat) (old new : Nat)
      (prior : total (fun k => value v (b.positions k)) = old)
      (balance : new + value v (b.positions key) = old + v x) :
      total (fun k => value v (put b.positions key (some x) k)) = new := by
    have eq := delta b.positions key (some x) (value v)
    rw [prior] at eq
    exact Nat.add_right_cancel (eq.trans balance.symm)
  refine ⟨?_, proof _ _ _ e.reserved (sum _ _ _ (.inl ⟨rfl,rfl,rfl⟩)),
    proof _ _ _ e.premiums (sum _ _ _ (.inr (.inl ⟨rfl,rfl,rfl⟩))),
    proof _ _ _ e.settled (sum _ _ _ (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))),
    fun j => proof _ _ _ (e.openSum j) (sum _ _ _ (.inr (.inr (.inr ⟨j,rfl,rfl,rfl⟩)))), ?_, ?_, ?_⟩
  · have eq := delta b.seats i y Seat.free
    rw [e.free] at eq
    exact Nat.add_right_cancel (eq.trans cash.symm)
  · intro j pos found
    by_cases eq : j = key
    · simp [put, eq] at found
      subst pos; exact positive
    · exact e.positive j pos (by simpa [put, eq] using found)
  · intro j pos found active
    by_cases eq : j = key
    · simp [put, eq] at found
      subst pos; exact cleared active
    · exact e.unpaid j pos (by simpa [put, eq] using found) active
  · intro j h
    by_cases eq : j = i
    · simpa [put, eq] using seat (by simpa [put, eq] using h)
    · simpa [put, eq] using e.writer j (by simpa [put, eq] using h)

theorem exact_book (e : Exact s.book) (h : prepare c s who input = some leg) : Exact leg.next := by
  cases input with
  | fund i q =>
    simp only [prepare] at h
    split at h
    · cases h
      apply updateSeat e
      · dsimp; omega
      · rfl
      · exact fun _ => rfl
    · contradiction
  | withdraw i q =>
    simp only [prepare] at h
    split at h
    · rename_i ok
      cases h
      apply updateSeat e
      · rw [(idle_fields _).1]; dsimp; omega
      · exact (idle_fields _).2.1
      · apply (idle_fields _).2.2
        intro pos
        apply e.writer i
        dsimp at pos; omega
    · contradiction
  | refund i sync =>
    simp only [prepare] at h
    split at h
    · rename_i ok
      cases h
      apply updateSeat e
      · dsimp; omega
      · rfl
      · simp [Seated, ok.2.1]
    · contradiction
  | surplus =>
    simp only [prepare] at h
    split at h
    · cases h; exact e
    · contradiction
  | buy i key q premium lock =>
    simp only [prepare] at h
    split at h
    · rename_i ok
      cases h
      apply updateTicket e
      · exact fun _ => e.writer i (.inl (by omega))
      · exact ok.2.1
      · exact fun _ => rfl
      · dsimp; omega
      · intro v old new choices
        rcases choices with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨j,rfl,rfl,rfl⟩
        all_goals simp [value, ok.1, openAt, put]
        by_cases same : j = i <;> simp [same, Ne.symm] <;> grind
    · contradiction
  | close key desired =>
    rw [prepare] at h
    obtain ⟨pos, seen, rest⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at rest
    split at rest
    · rename_i ok
      cases rest
      have positive := e.positive _ _ seen
      apply updateTicket e
      · apply (idle_fields _).2.2
        intro pos'
        apply e.writer pos.series
        dsimp at pos'; omega
      · exact positive
      · simp
      · rw [(idle_fields _).1]; dsimp; omega
      · intro v old new choices
        have zero := e.unpaid _ _ seen ok.1
        rcases choices with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨j,rfl,rfl,rfl⟩
        · simp [value, seen]; omega
        · simp [value, seen]
        · simp [value, seen, zero]
        · by_cases same : j = pos.series
          · subst j
            simp [value, seen, put, openAt, ok.1, (idle_fields _).2.1]
            omega
          · simp [value, seen, put, openAt, ok.1, same, Ne.symm same]
    · contradiction

structure Flow (c : Config n) (l out : Ledger.State n) (leg : Leg n m p) : Prop where
  backed : Backed out
  supply : out.supply = l.supply
  cash : out.balance c.asset c.factory + (if leg.incoming then 0 else leg.amount) =
    l.balance c.asset c.factory + (if leg.incoming then leg.amount else 0)
  account : out.balance c.asset leg.account + (if leg.incoming then leg.amount else 0) =
    l.balance c.asset leg.account + (if leg.incoming then 0 else leg.amount)
  away : ∀ a j, a ≠ c.asset ∨ (j ≠ leg.account ∧ j ≠ c.factory) → out.balance a j = l.balance a j

theorem transfer (safe : Backed l) (ok : pay c auth l leg = some out) :
    Flow c l out leg := by
  unfold pay at ok
  split at ok
  · rename_i zero
    cases ok
    exact ⟨safe, rfl, by simp [zero], by simp [zero], by simp⟩
  · split at ok
    · contradiction
    · rename_i apart
      split at ok
      · rename_i incoming
        obtain ⟨src,dst,frame,supply⟩ := AssetRefunds.exact_payment
          (p := ⟨leg.account,c.factory,c.asset,leg.amount⟩) (auth := auth) apart ok
        exact ⟨Ledger.preserves ok safe, supply, by simpa [incoming] using dst,
          by simpa [incoming] using src, frame⟩
      · rename_i outgoing
        obtain ⟨src,dst,frame,supply⟩ := AssetRefunds.exact_payment
          (p := ⟨c.factory,leg.account,c.asset,leg.amount⟩) (auth := auth) (Ne.symm apart) ok
        refine ⟨Ledger.preserves ok safe, supply, by simpa [outgoing] using src,
          by simpa [outgoing] using dst, ?_⟩
        intro a j h
        exact frame a j (h.imp_right And.symm)

def excess (c : Config n) (s : Factory n m p) :=
  s.ledger.balance c.asset c.factory - (s.book.free + s.book.reserved)

def withdrawn : Call (n := n) m p → Nat
  | .surplus _ q => q
  | _ => 0

def Terminal (a b : Book n m p) :=
  ∀ key x, a.positions key = some x → x.closed = true → b.positions key = some x

theorem terminal (h : prepare c s who input = some leg) : Terminal s.book leg.next := by
  intro j x old done
  cases input with
  | fund | withdraw | refund | surplus =>
    all_goals simp only [prepare] at h; split at h <;> cases h; exact old
  | buy _ key =>
    simp only [prepare] at h
    split at h
    · rename_i present
      cases h
      have away : j ≠ key := by intro eq; subst j; simp [present.1] at old
      simp [put, away, old]
    · contradiction
  | close key =>
    rw [prepare] at h
    obtain ⟨pos, seen, rest⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at rest
    split at rest
    · rename_i openPos
      cases rest
      have away : j ≠ key := by
        intro eq; subst j
        have := Option.some.inj (old.symm.trans seen)
        subst x; simp [openPos.1] at done
      simp [put, away, old]
    · contradiction

theorem budget (safe : Sound c s) (h : prepare c s who input = some leg)
    (moved : Flow c s.ledger out leg) :
    leg.next.reserved + leg.next.free ≤ out.balance c.asset c.factory ∧
    excess c ⟨out, leg.next⟩ + withdrawn input = excess c s := by
  have balance := moved.cash
  have enough := safe.backing
  unfold excess
  cases input with
  | fund | withdraw | refund | surplus | buy =>
    all_goals
      simp only [prepare] at h
      split at h
      · cases h
        simp only [withdrawn, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at balance ⊢
        omega
      · contradiction
  | close =>
    rw [prepare] at h
    obtain ⟨pos, _, rest⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at rest
    split at rest
    · cases rest
      simp [withdrawn] at balance ⊢
      omega
    · contradiction

theorem preserves (safe : Sound c s) (ok : execute c auth s who input = some t) :
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Terminal s.book t.book ∧
    excess c t + withdrawn input = excess c s := by
  obtain ⟨u, terms, paid, book⟩ := unpack ok
  have moved := transfer safe.ledger paid
  obtain ⟨backing, surplus⟩ := budget safe terms moved
  refine ⟨⟨book.symm ▸ exact_book safe.exact terms, moved.backed, by rw [book]; exact backing⟩,
    moved.supply, book.symm ▸ terminal terms, ?_⟩
  simpa only [excess, book] using surplus

inductive History (c : Config n) (s : Factory n m p) : Factory n m p → Nat → Prop where
  | start : History c s s 0
  | rejected {u : Factory n m p} {q : Nat} (prior : History c s u q) (a : Admit n)
      (actor : Fin n) (call : Call (n := n) m p) (deny : execute c a u actor call = none) :
      History c s (applyCall c a u actor call) q
  | accepted {u v : Factory n m p} {q : Nat} (prior : History c s u q) (a : Admit n)
      (actor : Fin n) (call : Call (n := n) m p) (ok : execute c a u actor call = some v) :
      History c s v (q + withdrawn call)

theorem accounting {q : Nat} (start : Sound c s) (calls : History c s t q) :
    Sound c t ∧ t.ledger.supply = s.ledger.supply ∧ Terminal s.book t.book ∧
    excess c t + q = excess c s := by
  induction calls with
  | start => exact ⟨start, rfl, fun _ _ eq _ => eq, rfl⟩
  | rejected _ _ _ _ deny ih => simpa only [applyCall, deny, Option.getD_none] using ih
  | accepted _ _ _ _ ok ih =>
    obtain ⟨safe, supply, stable, delta⟩ := preserves ih.1 ok
    exact ⟨safe, supply.trans ih.2.1, fun k x seen done =>
      stable k x (ih.2.2.1 k x seen done) done, by have := ih.2.2.2; omega⟩

theorem payout {desired : Nat} (ok : execute c auth s who (.close key desired) = some t) :
    ∃ pos, s.book.positions key = some pos ∧ pos.closed = false ∧
      let q := min desired pos.locked
      t.book.positions key = some { pos with locked := 0, paid := q, closed := true } ∧
      (t.book.seats pos.series).free + q = (s.book.seats pos.series).free + pos.locked ∧
      t.book.reserved + pos.locked = s.book.reserved ∧
      t.book.settled = s.book.settled + q ∧
      (if q = 0 then t.ledger = s.ledger else
        pos.buyer ≠ c.factory ∧
        step auth s.ledger ⟨c.asset, .transfer c.factory pos.buyer q⟩ = some t.ledger) := by
  obtain ⟨leg, terms, paid, book⟩ := unpack ok
  rw [prepare] at terms
  obtain ⟨pos, seen, rest⟩ := Option.bind_eq_some_iff.mp terms
  dsimp only at rest
  split at rest
  · rename_i cond
    cases rest
    refine ⟨pos, seen, cond.1, ?_⟩
    rw [book]
    dsimp only
    refine ⟨by simp [put], ?_, Nat.sub_add_cancel cond.2.1, rfl, ?_⟩
    · simp [put, (idle_fields _).1]
      omega
    · simp only [pay, Bool.false_eq_true, ite_false] at paid
      split
      · split at paid
        · exact (Option.some.inj paid).symm
        · contradiction
      · split at paid
        · contradiction
        · split at paid
          · contradiction
          · exact ⟨by assumption, paid⟩
  · contradiction

theorem no_replay {desired q : Nat} {u : Factory n m p} (safe : Sound c s)
    (ok : execute c auth s who (.close key desired) = some t)
    (later : History c t u q) (actor : Fin n) (a : Admit n) (amount : Nat) :
    execute c a u actor (.close key amount) = none := by
  obtain ⟨pos, _, _, closed, _⟩ := payout ok
  have remains := (accounting (preserves safe ok).1 later).2.2.1 key _ closed rfl
  simp [execute, prepare, remains]

theorem purchased {q premium lock : Nat}
    (ok : execute c auth s who (.buy i key q premium lock) = some t) :
    s.book.positions key = none ∧ 0 < q ∧ q ≤ lock ∧ 0 < premium ∧ who ≠ c.factory ∧
    t.book.positions key = some ⟨who,i,q,lock,premium,0,false⟩ ∧
    (t.book.seats i).free + lock = (s.book.seats i).free + premium ∧
    t.book.reserved = s.book.reserved + lock ∧
    step auth s.ledger ⟨c.asset, .transfer who c.factory premium⟩ = some t.ledger := by
  obtain ⟨leg, terms, paid, book⟩ := unpack ok
  simp only [prepare] at terms
  split at terms
  · rename_i cond
    cases terms
    rw [book]
    simp only [pay, Nat.ne_of_gt cond.2.2.1, ite_false, ite_true] at paid
    split at paid
    · contradiction
    · refine ⟨cond.1, cond.2.1, cond.2.2.2.1, cond.2.2.1, by assumption,
        by simp [put], ?_, rfl, paid⟩
      simp [put]; omega
  · contradiction

theorem refund {sync : Bool} (ok : execute c auth s who (.refund i sync) = some t)
    (positive : 0 < (s.book.seats i).free) :
    ∃ w, (s.book.seats i).writer = some w ∧ (sync → who = c.owner) ∧
      (s.book.seats i).notional = 0 ∧ (t.book.seats i).writer = none ∧
      (t.book.seats i).free = 0 ∧ w ≠ c.factory ∧
      step auth s.ledger ⟨c.asset, .transfer c.factory w (s.book.seats i).free⟩ = some t.ledger := by
  obtain ⟨leg, terms, paid, book⟩ := unpack ok
  simp only [prepare] at terms
  split at terms
  · rename_i cond
    cases terms
    obtain ⟨writer, h⟩ := Option.isSome_iff_exists.mp (cond.2.2.2 positive)
    simp [pay, h, Nat.ne_of_gt positive] at paid
    rw [book]
    exact ⟨writer, h, cond.1, cond.2.1, by simp [put], by simp [put], paid.1, paid.2⟩
  · contradiction

theorem withdrawal {amount : Nat} (ok : execute c auth s who (.withdraw i amount) = some t) :
    (s.book.seats i).writer = some who ∧ who ≠ c.factory ∧
    (t.book.seats i).free + amount = (s.book.seats i).free ∧
    t.book.reserved = s.book.reserved ∧
    step auth s.ledger ⟨c.asset, .transfer c.factory who amount⟩ = some t.ledger := by
  obtain ⟨leg, terms, paid, book⟩ := unpack ok
  simp only [prepare] at terms
  split at terms
  · rename_i cond
    cases terms
    simp [pay, Nat.ne_of_gt cond.1] at paid
    rw [book]
    refine ⟨?_, paid.1, ?_, rfl, paid.2⟩
    · have writer := cond.2.1
      have apart := paid.1
      cases h : (s.book.seats i).writer <;> simp [h] at writer <;> grind
    · simp [put, (idle_fields _).1, Nat.sub_add_cancel cond.2.2.1]
  · contradiction

theorem rollback (deny : execute c auth s who input = none) :
    applyCall c auth s who input = s := by simp [applyCall, deny]

theorem funded {q : Nat} (ok : execute c auth s who (.fund i q) = some t) :
    (s.book.seats i).writer.getD who = who ∧ (t.book.seats i).writer = some who ∧
    (t.book.seats i).free = (s.book.seats i).free + q ∧ 0 < q ∧ who ≠ c.factory ∧
    step auth s.ledger ⟨c.asset, .transfer who c.factory q⟩ = some t.ledger := by
  obtain ⟨leg, terms, paid, book⟩ := unpack ok
  simp only [prepare] at terms
  split at terms
  · rename_i cond
    cases terms
    simp [pay, Nat.ne_of_gt cond.1] at paid
    rw [book]
    exact ⟨cond.2, by simp [put], by simp [put], cond.1, paid⟩
  · contradiction

theorem surplus {dst : Fin n} {q : Nat} (ok : execute c auth s who (.surplus dst q) = some t) :
    who = c.owner ∧ dst ≠ c.factory ∧ 0 < q ∧ q ≤ excess c s ∧ t.book = s.book ∧
    step auth s.ledger ⟨c.asset, .transfer c.factory dst q⟩ = some t.ledger := by
  obtain ⟨leg, terms, paid, book⟩ := unpack ok
  simp only [prepare] at terms
  split at terms
  · rename_i cond
    cases terms
    simp [pay, Nat.ne_of_gt cond.2.1] at paid
    exact ⟨cond.1, paid.1, cond.2.1, by unfold excess; omega, book, paid.2⟩
  · contradiction

private theorem sameWriter {x : Seat n} (openSeat : 0 < (idle x).notional) :
    (idle x).writer = x.writer := by
  unfold idle at *
  split <;> grind

/-- The party entitled to future releases cannot be replaced during a
    transition that leaves a positive open notional on the same series. -/
theorem continuing_writer {writer : Fin n}
    (prior : (s.book.seats i).writer = some writer) (ok : execute c auth s who input = some t)
    (active : 0 < (t.book.seats i).notional) : (t.book.seats i).writer = some writer := by
  obtain ⟨leg, terms, _, book⟩ := unpack ok
  rw [book] at active ⊢
  cases input with
  | fund j =>
    simp only [prepare] at terms
    split at terms
    · rename_i cond
      cases terms
      by_cases same : i = j
      · subst j
        simp [prior] at cond
        simp [put, cond.2]
      · simp [put, same, prior]
    · contradiction
  | withdraw j =>
    simp only [prepare] at terms
    split at terms
    · cases terms
      by_cases same : i = j
      · subst j
        simp only [put, ite_true] at active ⊢
        rw [sameWriter active]; exact prior
      · simp [put, same, prior]
    · contradiction
  | refund j =>
    simp only [prepare] at terms
    split at terms
    · rename_i cond
      cases terms
      by_cases same : i = j
      · simp [put, same, cond.2.1] at active
      · simp [put, same, prior]
    · contradiction
  | buy j =>
    simp only [prepare] at terms
    split at terms
    · cases terms
      by_cases same : i = j <;> simp_all [put]
    · contradiction
  | close =>
    rw [prepare] at terms
    obtain ⟨pos, _, rest⟩ := Option.bind_eq_some_iff.mp terms
    dsimp only at rest
    split at rest
    · cases rest
      by_cases same : i = pos.series
      · subst i
        simp only [put, ite_true] at active ⊢
        rw [sameWriter active]; exact prior
      · simp [put, same, prior]
    · contradiction
  | surplus =>
    simp only [prepare] at terms
    split at terms
    · cases terms; exact prior
    · contradiction

end SoraSwap.OptionsCustody
