/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Markets

/-!
One issued RWA market. Use quantities and NAV per share in units of
10⁻²⁸. A tick is the smallest representable NAV amount. The record map
projects globally distinct redemption IDs for this market. Assume valid
storage lookups, authenticated calls and representable arithmetic.
-/
namespace SoraSwap.Redemption
open Ledger
variable {n m : Nat}

structure Config (n : Nat) where
  controller : Fin n
  custody : Fin n
  share : Asset
  nav : Asset
  tick : Nat

structure Ticket (n : Nat) where
  owner : Fin n
  shares : Nat
  price : Nat
  payout : Nat
  deadline : Nat
  status : Nat

structure State (n m : Nat) where
  ledger : Ledger.State n
  price : Nat
  total : Nat
  reserved : Nat
  status : Nat
  window : Nat
  ticket : Fin m → Option (Ticket n)

inductive Action (m : Nat)
  | report (price total status : Nat)
  | window (slots : Nat)
  | request (id : Fin m) (shares floor : Nat)
  | settle (id : Fin m)
  | cancel (id : Fin m)

namespace Projection

def initial (l : Ledger.State n) (price total : Nat) : State n m :=
  ⟨l, price, total, 0, 1, 7200, fun _ => none⟩

def put (s : State n m) (id : Fin m) (r : Ticket n) :=
  fun j => if j = id then some r else s.ticket j

def quote (c : Config n) (shares price : Nat) :=
  Pricing.down (shares * price) (10 ^ 28) c.tick

def execute (c : Config n) (auth : Admit n) (s : State n m) (actor : Fin n) (slot : Nat) :
    Action m → Option (State n m)
  | .report price total status =>
    if actor = c.controller ∧ price > 0 ∧ 1 ≤ status ∧ status ≤ 3 ∧ total ≥ s.reserved then
      some { s with price, total, status }
    else none
  | .window slots =>
    if actor = c.controller ∧ 1 ≤ slots ∧ slots ≤ 1000000 then
      some { s with window := slots }
    else none
  | .request id shares floor =>
    let payout := quote c shares s.price
    if s.status = 1 ∧ (s.ticket id).isNone ∧ shares > 0 ∧
        s.reserved ≤ s.total ∧ shares ≤ s.total - s.reserved ∧ payout > 0 ∧
        payout ≥ floor then
      (step auth s.ledger ⟨c.share, .transfer actor c.custody shares⟩).map fun out =>
        { s with
          ledger := out, reserved := s.reserved + shares,
          ticket := put s id ⟨actor, shares, s.price, payout, slot + s.window, 1⟩ }
    else none
  | .settle id =>
    (s.ticket id).bind fun r =>
      if actor = c.controller ∧ r.status = 1 ∧ slot ≤ r.deadline ∧
          s.total ≥ s.reserved ∧ s.reserved ≥ r.shares then
        (run auth s.ledger [⟨c.nav, .transfer actor r.owner r.payout⟩,
          ⟨c.share, .transfer c.custody actor r.shares⟩]).map fun out =>
          { s with
            ledger := out, total := s.total - r.shares, reserved := s.reserved - r.shares,
            ticket := put s id { r with status := 2 } }
      else none
  | .cancel id =>
    (s.ticket id).bind fun r =>
      if r.status = 1 ∧ r.owner = actor ∧ s.reserved ≥ r.shares then
        (step auth s.ledger ⟨c.share, .transfer c.custody r.owner r.shares⟩).map fun out =>
          { s with
            ledger := out, reserved := s.reserved - r.shares,
            ticket := put s id { r with status := 3 } }
      else none

end Projection

open Projection
variable {c : Config n} {s t : State n m} {auth : Admit n} {slot shares floor : Nat}
  {actor : Fin n} {id : Fin m} {r : Ticket n} {e : Action m}

def due : Option (Ticket n) → Nat
  | some r => if r.status = 1 then r.shares else 0
  | none => 0

def pending (records : Fin m → Option (Ticket n)) :=
  ((List.finRange m).map (fun i => due (records i))).sum

private theorem update (s : State n m) (id : Fin m) (r : Ticket n) :
    pending (put s id r) + due (s.ticket id) = pending s.ticket + due (some r) := by
  have h := sum_change (fun j => due (put s id r j)) (fun j => due (s.ticket j)) id
    (fun j away => by simp [put, away]) _ (List.nodup_finRange m) (List.mem_finRange id)
  simpa [pending, put] using h

theorem lock (ok : execute c auth s actor slot (.request id shares floor) = some t) :
    s.status = 1 ∧ s.ticket id = none ∧ 0 < shares ∧ shares ≤ s.total - s.reserved ∧
    (0 < quote c shares s.price ∧ floor ≤ quote c shares s.price) ∧
    t.ticket id = some ⟨actor, shares, s.price, quote c shares s.price, slot + s.window, 1⟩ ∧
    t.reserved = s.reserved + shares ∧
    step auth s.ledger ⟨c.share, .transfer actor c.custody shares⟩ = some t.ledger := by
  simp only [execute] at ok
  split at ok
  · rename_i guard
    obtain ⟨active, unused, amount, _, room, value⟩ := guard
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨active, Option.isNone_iff_eq_none.mp unused, amount, room, value,
      by simp [put], rfl, moved⟩
  · contradiction

theorem settlement (ok : execute c auth s actor slot (.settle id) = some t) :
    actor = c.controller ∧ ∃ r, s.ticket id = some r ∧ r.status = 1 ∧ slot ≤ r.deadline ∧
      t.ticket id = some { r with status := 2 } ∧ t.total + r.shares = s.total ∧
      t.reserved + r.shares = s.reserved ∧
      run auth s.ledger [⟨c.nav, .transfer c.controller r.owner r.payout⟩,
        ⟨c.share, .transfer c.custody c.controller r.shares⟩] = some t.ledger := by
  obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i guard
    obtain ⟨rfl, openTicket, timely, enough, held⟩ := guard
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, r, found, openTicket, timely, by simp [put],
      Nat.sub_add_cancel (Nat.le_trans held enough), Nat.sub_add_cancel held, moved⟩
  · contradiction

theorem cancellation (ok : execute c auth s actor slot (.cancel id) = some t) :
    ∃ r, s.ticket id = some r ∧ r.status = 1 ∧ r.owner = actor ∧
      t.ticket id = some { r with status := 3 } ∧ t.total = s.total ∧
      t.reserved + r.shares = s.reserved ∧
      step auth s.ledger ⟨c.share, .transfer c.custody r.owner r.shares⟩ = some t.ledger := by
  obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i guard
    obtain ⟨openTicket, owner, held⟩ := guard
    obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨r, found, openTicket, owner, by simp [put], rfl, Nat.sub_add_cancel held, moved⟩
  · contradiction

/-- Transfer admission can fail on the second leg, even after payment.
    A rejected operation preserves the prior ticket and both balances. -/
theorem rollback {mid : Ledger.State n} (found : s.ticket id = some r)
    (paid : step auth s.ledger ⟨c.nav, .transfer actor r.owner r.payout⟩ = some mid)
    (denied : step auth mid ⟨c.share, .transfer c.custody actor r.shares⟩ = none) :
    execute c auth s actor slot (.settle id) = none ∧
    commit auth s.ledger [⟨c.nav, .transfer actor r.owner r.payout⟩,
      ⟨c.share, .transfer c.custody actor r.shares⟩] = s.ledger := by
  simp [execute, found, commit, run, paid, denied]

structure Covered (c : Config n) (s : State n m) : Prop where
  backed : Ledger.Backed s.ledger
  reserved : pending s.ticket = s.reserved
  reported : s.reserved ≤ s.total
  held : s.reserved ≤ s.ledger.balance c.share c.custody

/-- A self-transfer cannot add to custody. A controller paying in the
    same asset cannot draw its payment from the protected balance. -/
def Separate (c : Config n) (actor : Fin n) : Action m → Prop
  | .request .. => actor ≠ c.custody
  | .settle .. => c.nav = c.share → actor ≠ c.custody
  | _ => True

theorem initial_covered (c : Config n) (m price total : Nat)
    {l : Ledger.State n} (backed : Ledger.Backed l) :
    Covered c (initial (m := m) l price total) := by
  refine ⟨backed, ?_, Nat.zero_le _, Nat.zero_le _⟩
  have zero (xs : List (Fin m)) : (xs.map (fun _ => 0 : Fin m → Nat)).sum = 0 := by
    induction xs <;> simp_all
  exact zero _

theorem preserves (covered : Covered c s) (ok : execute c auth s actor slot e = some t)
    (sep : Separate c actor e) : Covered c t := by
  obtain ⟨backed, reserved, reported, held⟩ := covered
  cases e with
  | report price total status =>
    simp only [execute] at ok
    split at ok
    · rename_i guard
      cases ok
      exact ⟨backed, reserved, guard.2.2.2.2, held⟩
    · contradiction
  | window slots =>
    simp only [execute] at ok
    split at ok
    · cases ok
      exact ⟨backed, reserved, reported, held⟩
    · contradiction
  | request id amount floor =>
    simp only [execute] at ok
    split at ok
    · rename_i guard
      obtain ⟨_, unused, _, _, room, _⟩ := guard
      obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp ok
      have sum := update s id ⟨actor, amount, s.price, quote c amount s.price, slot + s.window, 1⟩
      simp [Option.isNone_iff_eq_none.mp unused, due, reserved] at sum
      have delta := ((exact_step moved).2.1 c.custody).2
      have away : actor ≠ c.custody := sep
      simp [debit, credit, Ne.symm away] at delta
      exact ⟨Ledger.preserves moved backed, sum, by dsimp; omega, by dsimp; omega⟩
    · contradiction
  | settle id =>
    obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · rename_i guard
      obtain ⟨_, pendingTicket, _, _, enough⟩ := guard
      obtain ⟨out, batch, rfl⟩ := Option.map_eq_some_iff.mp h
      have sum := update s id { r with status := 2 }
      simp [found, due, pendingTicket, reserved] at sum
      have delta := (Accounting.exact_batch c.share c.custody batch).1
      have backed' : Backed out := by
        suffices ∀ ops, run auth s.ledger ops = some out → Backed out from this _ batch
        intro ops executed
        simpa [commit, executed] using batch_preserves auth ops backed
      refine ⟨backed', by dsimp; omega, by dsimp; omega, ?_⟩
      dsimp only
      by_cases same : c.nav = c.share
      · have away := Ne.symm (sep same)
        simp [Accounting.sumFor, same, debit, credit, away] at delta
        omega
      · simp [Accounting.sumFor, same, debit, credit] at delta
        omega
    · contradiction
  | cancel id =>
    obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · rename_i guard
      obtain ⟨pendingTicket, _, enough⟩ := guard
      obtain ⟨out, moved, rfl⟩ := Option.map_eq_some_iff.mp h
      have sum := update s id { r with status := 3 }
      simp [found, due, pendingTicket, reserved] at sum
      have delta := ((exact_step moved).2.1 c.custody).2
      simp [debit, credit] at delta
      exact ⟨Ledger.preserves moved backed, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · contradiction

/-- Preserve all stored terms, even if the controller updates the market.
    The only allowed changes on an existing ID are its two terminal statuses. -/
def Retained (s t : State n m) : Prop :=
  ∀ i r, s.ticket i = some r →
    ∃ status, t.ticket i = some { r with status } ∧
      (status = r.status ∨ (r.status = 1 ∧ (status = 2 ∨ status = 3)))

private theorem unchanged (eq : t.ticket = s.ticket) : Retained s t :=
  fun i r found => ⟨r.status, by rw [eq]; exact found, Or.inl rfl⟩

private theorem finish (found : s.ticket id = some r) (openTicket : r.status = 1)
    {status : Nat} (closed : status = 2 ∨ status = 3)
    (eq : t.ticket = put s id { r with status }) : Retained s t := by
  intro i x before
  by_cases current : i = id
  · subst i
    have same := Option.some.inj (found.symm.trans before)
    subst x
    exact ⟨status, by simp [eq, put], .inr ⟨openTicket, closed⟩⟩
  · exact ⟨x.status, by simp [eq, put, current, before], .inl rfl⟩

theorem retained (ok : execute c auth s actor slot e = some t) : Retained s t := by
  cases e with
  | report | window =>
    simp only [execute] at ok
    split at ok
    · cases ok; exact unchanged rfl
    · contradiction
  | request id amount floor =>
    simp only [execute] at ok
    split at ok
    · rename_i guard
      have empty := Option.isNone_iff_eq_none.mp guard.2.1
      obtain ⟨out, _, rfl⟩ := Option.map_eq_some_iff.mp ok
      intro i r found
      have other : i ≠ id := by rintro rfl; simp [empty] at found
      exact ⟨r.status, by simp [put, other, found], .inl rfl⟩
    · contradiction
  | settle id =>
    obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · rename_i guard
      obtain ⟨out, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact finish found guard.2.1 (status := 2) (.inl rfl) rfl
    · contradiction
  | cancel id =>
    obtain ⟨r, found, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · rename_i guard
      obtain ⟨out, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact finish found guard.1 (status := 3) (.inr rfl) rfl
    · contradiction

inductive Run (c : Config n) : State n m → List (Fin n × Action m) → State n m → Prop where
  | nil (s : State n m) : Run c s [] s
  | cons {s t u : State n m} {actor : Fin n} {e : Action m} {auth : Admit n}
      {slot : Nat} {calls : List (Fin n × Action m)} :
      execute c auth s actor slot e = some t → Run c t calls u →
      Run c s ((actor, e) :: calls) u

variable {calls : List (Fin n × Action m)} {u : State n m}

theorem custody (run : Run c s calls t) (start : Covered c s)
    (protectedFunds : ∀ x ∈ calls, Separate c x.1 x.2) : Covered c t := by
  induction run with
  | nil => exact start
  | cons step _ ih =>
    exact ih (preserves start step (protectedFunds _ (.head _)))
      (fun x mem => protectedFunds x (.tail _ mem))

theorem frozen (run : Run c s calls t) : Retained s t := by
  induction run with
  | nil => exact unchanged rfl
  | cons step _ ih =>
    intro i r found
    obtain ⟨j, ticket, first⟩ := retained step i r found
    obtain ⟨k, last, second⟩ := ih i _ ticket
    exact ⟨k, last, by dsimp at second; omega⟩

/-- Ticket finality does not depend on the custody separation hypothesis. -/
theorem no_repeat (found : s.ticket id = some r) (final : r.status ≠ 1)
    (run : Run c s calls t) :
    t.ticket id = some r ∧
    execute c auth t actor slot (.request id shares floor) = none ∧
    execute c auth t actor slot (.settle id) = none ∧
    execute c auth t actor slot (.cancel id) = none := by
  obtain ⟨status, last, allowed⟩ := frozen run id r found
  have same : status = r.status := by omega
  subst status
  have ticket : t.ticket id = some r := last
  simp [execute, ticket, final]

/-- A controller's successful settlement still pays the original
    tick-rounded NAV, never less than the holder's signed minimum, after intervening reports, cancellations and requests. -/
theorem original_payment {owner : Fin n} {atRequest now : Nat} {requestAuth : Admit n}
    {out : State n m} (tick : 0 < c.tick)
    (opened : execute c requestAuth s owner atRequest (.request id shares floor) = some t)
    (later : Run c t calls u)
    (paid : execute c auth u actor now (.settle id) = some out) :
    let amount := quote c shares s.price
    actor = c.controller ∧ now ≤ atRequest + s.window ∧
    0 < amount ∧ floor ≤ amount ∧ amount * 10 ^ 28 ≤ shares * s.price ∧
    shares * s.price < (amount + c.tick) * 10 ^ 28 ∧ c.tick ∣ amount ∧
    run auth u.ledger [⟨c.nav, .transfer c.controller owner amount⟩,
      ⟨c.share, .transfer c.custody c.controller shares⟩] = some out.ledger := by
  obtain ⟨_, _, _, _, ⟨nonzero, least⟩, first, _⟩ := lock opened
  obtain ⟨_, during, _⟩ := frozen later id _ first
  obtain ⟨controller, _, before, _, timely, _, _, _, batch⟩ := settlement paid
  cases during.symm.trans before
  obtain ⟨lo, hi, aligned⟩ := Pricing.floor_spec (shares * s.price) (10 ^ 28) _ (by decide) tick
  exact ⟨controller, timely, nonzero, least, lo, hi, aligned, batch⟩

end SoraSwap.Redemption
