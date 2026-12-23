/- SPDX-License-Identifier: Apache-2.0 -/

/-!
Custody of a contract whose ledger reads are out of date.

The node applies the ledger instructions of a transaction after its root call
returns. Nested calls share the contract's storage, but every balance they read
is the balance from before the transaction. `seen` is that balance and `held` is
what custody really has after the payments queued so far. One transaction is any
list of calls that share one `seen` and one slot. A later transaction of the same
slot reads the balance that the earlier one left.

Assume that nobody else spends from custody, that slots never decrease and that
amounts are representable. Funds may reach custody outside the contract.
-/
namespace SoraSwap.StaleBalance

namespace Cover

structure Book where
  held : Nat
  recorded : Nat
  reserved : Nat
  paid : Int

/-- `gift` is a transfer that the contract does not see. -/
inductive Call
  | gift (q : Nat)
  | fund (q : Nat)
  | buy (premium payout : Nat)
  | claim (payout : Nat)
  | expire (payout : Nat)
  | withdraw (q : Nat)

namespace Projection

def adopted (seen : Nat) (slot : Int) (b : Book) : Nat :=
  if b.paid ≠ slot ∧ seen > b.recorded then seen else b.recorded

def step (seen : Nat) (slot : Int) (b : Book) : Call → Option Book
  | .gift q => some { b with held := b.held + q }
  | .fund q => some { b with held := b.held + q, recorded := b.recorded + q }
  | .buy premium payout =>
    if b.recorded + premium ≥ b.reserved + payout ∧ seen + premium ≥ b.reserved + payout then
      some { b with
        held := b.held + premium, recorded := b.recorded + premium, reserved := b.reserved + payout }
    else none
  | .claim payout =>
    if b.recorded ≥ payout ∧ b.reserved ≥ payout then
      some ⟨b.held - payout, b.recorded - payout, b.reserved - payout, slot⟩
    else none
  | .expire payout =>
    if b.reserved ≥ payout then some { b with reserved := b.reserved - payout } else none
  | .withdraw q =>
    if adopted seen slot b ≥ b.reserved + q ∧ seen ≥ b.reserved + q then
      some ⟨b.held - q, adopted seen slot b - q, b.reserved, slot⟩
    else none

end Projection

open Projection

variable {b t : Book} {seen : Nat} {slot : Int} {call : Call} {calls before after : List Call}

/-- What each call takes out of custody. -/
def Call.out : Call → Nat
  | .claim q | .withdraw q => q
  | _ => 0

structure Safe (b : Book) : Prop where
  reserve : b.reserved ≤ b.recorded
  custody : b.recorded ≤ b.held

/-- While custody has paid nothing in the slot, it still holds what a call reads. -/
def Fresh (seen : Nat) (slot : Int) (b : Book) : Prop := b.paid ≠ slot → seen ≤ b.held

theorem step_safe (safe : Safe b) (fresh : Fresh seen slot b) (ok : step seen slot b call = some t) :
    Safe t ∧ Fresh seen slot t ∧ call.out ≤ b.held := by
  obtain ⟨h1,h2⟩ := safe
  cases call with
  | gift q =>
    simp only [step, Option.some.injEq] at ok
    subst ok
    exact ⟨⟨h1, by simp only; omega⟩, fun p => by have := fresh p; simp only; omega, Nat.zero_le _⟩
  | fund q =>
    simp only [step, Option.some.injEq] at ok
    subst ok
    exact ⟨⟨by simp only; omega, by simp only; omega⟩,
      fun p => by have := fresh p; simp only; omega, Nat.zero_le _⟩
  | buy premium payout =>
    simp only [step] at ok
    split at ok
    · rename_i room
      cases ok
      exact ⟨⟨by simp only; omega, by simp only; omega⟩,
        fun p => by have := fresh p; simp only; omega, Nat.zero_le _⟩
    · contradiction
  | claim payout =>
    simp only [step] at ok
    split at ok
    · rename_i room
      cases ok
      exact ⟨⟨by simp only; omega, by simp only; omega⟩, fun p => absurd rfl p,
        by simp only [Call.out]; omega⟩
    · contradiction
  | expire payout =>
    simp only [step] at ok
    split at ok
    · cases ok
      exact ⟨⟨by simp only; omega, h2⟩, fresh, Nat.zero_le _⟩
    · contradiction
  | withdraw q =>
    simp only [step] at ok
    split at ok
    · rename_i room
      have cover : adopted seen slot b ≤ b.held := by
        unfold adopted
        split
        · rename_i new
          exact fresh new.1
        · exact h2
      cases ok
      exact ⟨⟨by simp only; omega, by simp only; omega⟩, fun p => absurd rfl p,
        by simp only [Call.out]; omega⟩
    · contradiction

/-- The calls of one transaction. If one is refused, the whole transaction is undone. -/
def transaction (slot : Int) (b : Book) (calls : List Call) : Option Book :=
  calls.foldlM (step b.held slot) b

private theorem run_safe (calls : List Call) (safe : Safe b) (fresh : Fresh seen slot b)
    (ok : calls.foldlM (step seen slot) b = some t) : Safe t ∧ Fresh seen slot t := by
  induction calls generalizing b with
  | nil => cases ok; exact ⟨safe,fresh⟩
  | cons call rest ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨m,first,later⟩ := ok
    obtain ⟨s,f,_⟩ := step_safe safe fresh first
    exact ih s f later

/-- However many calls one transaction makes, custody still holds the recorded
    reserve afterwards, and the record covers every live policy's payout. -/
theorem transaction_safe (safe : Safe b) (ok : transaction slot b calls = some t) : Safe t :=
  (run_safe calls safe (fun _ => Nat.le_refl _) ok).1

/-- Every payment of the transaction is covered by what custody holds when it is
    applied, so the node never has to refuse a queued payment. -/
theorem payment_covered (safe : Safe b)
    (ok : transaction slot b (before ++ call :: after) = some t) :
    ∃ m, transaction slot b before = some m ∧ call.out ≤ m.held := by
  simp only [transaction, List.foldlM_append, List.foldlM_cons, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at ok
  obtain ⟨m,first,u,mid,_⟩ := ok
  obtain ⟨s,f⟩ := run_safe before safe (fun _ => Nat.le_refl _) first
  exact ⟨m,first,(step_safe s f mid).2.2⟩

/-- Any sequence of transactions, each in any slot. Refused ones change nothing. -/
inductive History (b : Book) : Book → Prop where
  | start : History b b
  | next {t : Book} (prior : History b t) (slot : Int) (calls : List Call) :
      History b ((transaction slot t calls).getD t)

theorem history_safe (safe : Safe b) (past : History b t) : Safe t := by
  induction past with
  | start => exact safe
  | @next u _ slot calls ih =>
    cases h : transaction slot u calls with
    | none => exact ih
    | some v => exact transaction_safe ih h

/-- The rule before this change compared only the balance that the call read. -/
def oldWithdraw (seen : Nat) (b : Book) (q : Nat) : Option Book :=
  if seen ≥ b.reserved + q then some { b with held := b.held - q } else none

/-- Two withdrawals in one transaction then took the reserve of a live policy. -/
theorem old_rule_unsafe :
    ∃ b t u, Safe b ∧ oldWithdraw b.held b 50 = some t ∧ oldWithdraw b.held t 50 = some u ∧
      u.held < u.reserved :=
  ⟨⟨100,100,50,-1⟩, ⟨50,100,50,-1⟩, ⟨0,100,50,-1⟩, ⟨by decide, by decide⟩, rfl, rfl, by decide⟩

end Cover

namespace Options

/-- `owed` is the reserved collateral and the writers' balances together. -/
structure Book where
  held : Nat
  owed : Nat
  paid : Int

/-- `pay` covers every payment that custody owes: payouts, refunds and writer
    withdrawals. -/
inductive Call
  | gift (q : Nat)
  | fund (q : Nat)
  | pay (q : Nat)
  | withdraw (q : Nat)

namespace Projection

def step (seen : Nat) (slot : Int) (b : Book) : Call → Option Book
  | .gift q => some { b with held := b.held + q }
  | .fund q => some { b with held := b.held + q, owed := b.owed + q }
  | .pay q => if b.owed ≥ q then some ⟨b.held - q, b.owed - q, slot⟩ else none
  | .withdraw q =>
    if b.paid ≠ slot ∧ seen ≥ b.owed + q then some ⟨b.held - q, b.owed, slot⟩ else none

end Projection

open Projection

variable {b t : Book} {seen : Nat} {slot : Int} {call : Call} {calls before after : List Call}

def Call.out : Call → Nat
  | .pay q | .withdraw q => q
  | _ => 0

def Safe (b : Book) : Prop := b.owed ≤ b.held

def Fresh (seen : Nat) (slot : Int) (b : Book) : Prop := b.paid ≠ slot → seen ≤ b.held

theorem step_safe (safe : Safe b) (fresh : Fresh seen slot b) (ok : step seen slot b call = some t) :
    Safe t ∧ Fresh seen slot t ∧ call.out ≤ b.held := by
  unfold Safe at safe ⊢
  cases call with
  | gift q =>
    simp only [step, Option.some.injEq] at ok
    subst ok
    exact ⟨by simp only; omega, fun p => by have := fresh p; simp only; omega, Nat.zero_le _⟩
  | fund q =>
    simp only [step, Option.some.injEq] at ok
    subst ok
    exact ⟨by simp only; omega, fun p => by have := fresh p; simp only; omega, Nat.zero_le _⟩
  | pay q =>
    simp only [step] at ok
    split at ok
    · cases ok
      exact ⟨by simp only; omega, fun p => absurd rfl p, by simp only [Call.out]; omega⟩
    · contradiction
  | withdraw q =>
    simp only [step] at ok
    split at ok
    · rename_i room
      have := fresh room.1
      cases ok
      exact ⟨by simp only; omega, fun p => absurd rfl p, by simp only [Call.out]; omega⟩
    · contradiction

def transaction (slot : Int) (b : Book) (calls : List Call) : Option Book :=
  calls.foldlM (step b.held slot) b

private theorem run_safe (calls : List Call) (safe : Safe b) (fresh : Fresh seen slot b)
    (ok : calls.foldlM (step seen slot) b = some t) : Safe t ∧ Fresh seen slot t := by
  induction calls generalizing b with
  | nil => cases ok; exact ⟨safe,fresh⟩
  | cons call rest ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨m,first,later⟩ := ok
    obtain ⟨s,f,_⟩ := step_safe safe fresh first
    exact ih s f later

/-- Custody still holds everything it owes after any number of calls. -/
theorem transaction_safe (safe : Safe b) (ok : transaction slot b calls = some t) : Safe t :=
  (run_safe calls safe (fun _ => Nat.le_refl _) ok).1

theorem payment_covered (safe : Safe b)
    (ok : transaction slot b (before ++ call :: after) = some t) :
    ∃ m, transaction slot b before = some m ∧ call.out ≤ m.held := by
  simp only [transaction, List.foldlM_append, List.foldlM_cons, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at ok
  obtain ⟨m,first,u,mid,_⟩ := ok
  obtain ⟨s,f⟩ := run_safe before safe (fun _ => Nat.le_refl _) first
  exact ⟨m,first,(step_safe s f mid).2.2⟩

inductive History (b : Book) : Book → Prop where
  | start : History b b
  | next {t : Book} (prior : History b t) (slot : Int) (calls : List Call) :
      History b ((transaction slot t calls).getD t)

theorem history_safe (safe : Safe b) (past : History b t) : Safe t := by
  induction past with
  | start => exact safe
  | @next u _ slot calls ih =>
    cases h : transaction slot u calls with
    | none => exact ih
    | some v => exact transaction_safe ih h

def oldWithdraw (seen : Nat) (b : Book) (q : Nat) : Option Book :=
  if seen ≥ b.owed + q then some { b with held := b.held - q } else none

/-- One surplus could be taken twice, the second time from the writers. -/
theorem old_rule_unsafe :
    ∃ b t u, Safe b ∧ oldWithdraw b.held b 7 = some t ∧ oldWithdraw b.held t 7 = some u ∧
      u.held < u.owed :=
  ⟨⟨1007,1000,-1⟩, ⟨1000,1000,-1⟩, ⟨993,1000,-1⟩, by simp [Safe], rfl, rfl, by decide⟩

end Options

end SoraSwap.StaleBalance
