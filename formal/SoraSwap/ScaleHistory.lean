/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetHistory
import SoraSwap.LedgerScale

/-!
Fixed per-asset scales over a history of atomic principal-asset calls.
Reserve the gross amount of every planned mint, even in calls that fail.
The budget and input alignment are sufficient hypotheses on the supplied
operations. Admission may depend on the invocation and on the current state.
-/
namespace SoraSwap.ScaleHistory

open Ledger LedgerScale AssetTrace
open AssetAccess (Entry approved)
open AssetHistory (Journal journal total Reconciled)

variable {n : Nat} {sc : Asset → Nat} {s u v : State n} {o : Op n}
  {xs before after : List (Invocation n)} {x : Invocation n} {left right : List (Op n)}

def planned (xs : List (Invocation n)) := xs.flatMap Invocation.ops

/-- Committed operations retain their occurrence order, including duplicates.
    Each rejected invocation removes its whole batch from the journal. -/
theorem retained (s : State n) (xs : List (Invocation n)) :
    ((journal s xs).map Prod.snd).Sublist (planned xs) := by
  induction xs generalizing s with
  | nil => exact .slnil
  | cons x rest ih =>
    change ((journal s (x :: rest)).map Prod.snd).Sublist (x.ops ++ planned rest)
    cases ok : run x.auth s x.ops with
    | none =>
      rw [journal, ok]
      exact (ih s).trans (List.sublist_append_right ..)
    | some t =>
      simp only [journal, ok, List.map_append, List.map_map, Function.comp_def, List.map_id']
      exact (ih t).append_left x.ops

private theorem gross_le (sub : left.Sublist right) (a : Asset) :
    gross a left ≤ gross a right := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

private theorem restrict (room : Budget sc s right) (sub : left.Sublist right) :
    Budget sc s left :=
  ⟨fun o h => room.1 o (sub.subset h),
   fun a => Nat.lt_of_le_of_lt (Nat.add_le_add_left (gross_le sub a) _) (room.2 a)⟩

/-- Every call boundary retains enough capacity for the remaining plan.
    The empty and full invocation prefixes are both allowed. -/
theorem committed (safe : Safe sc s) (room : Budget sc s (planned xs))
    (cut : xs = before ++ after) :
    Safe sc (execute s before) ∧ Budget sc (execute s before) (planned after) := by
  subst xs
  induction before generalizing s with
  | nil => exact ⟨safe, room⟩
  | cons x rest ih =>
    change Budget sc s (x.ops ++ planned (rest ++ after)) at room
    obtain ⟨next, bound⟩ :=
      commit_safe safe (restrict room (List.sublist_append_left ..)) x.auth
    apply ih next
    refine ⟨fun o h => room.1 o (List.mem_append_right _ h), fun a => ?_⟩
    have capacity := room.2 a
    rw [gross_append, ← Nat.add_assoc] at capacity
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (bound a) _) capacity

/-- Includes intermediate states of calls that will later roll back.
    No success assumption on the suffix of this invocation is needed. -/
theorem staged (safe : Safe sc s) (room : Budget sc s (planned xs))
    (cut : xs = before ++ x :: after) (part : x.ops = left ++ right)
    (ok : run x.auth (execute s before) left = some u) :
    Safe sc u ∧ Budget sc u (right ++ planned after) := by
  obtain ⟨prior, pending⟩ := committed safe room cut
  change Budget sc (execute s before) (x.ops ++ planned after) at pending
  rw [part, List.append_assoc] at pending
  exact prefix_safe prior pending ok

/-- Every successful instruction between two staged states moves an
    amount representable directly at its asset's declared scale. -/
theorem instruction (safe : Safe sc s) (room : Budget sc s (planned xs))
    (cut : xs = before ++ x :: after) (part : x.ops = left ++ o :: right)
    (pre : run x.auth (execute s before) left = some u) (ok : step x.auth u o = some v) :
    Safe sc u ∧ AtScale (sc o.asset) (amount o.action) ∧
      Safe sc v ∧ Budget sc v (right ++ planned after) := by
  obtain ⟨prior, pending⟩ := staged safe room cut part pre
  change Budget sc u ([o] ++ (right ++ planned after)) at pending
  have single : run x.auth u [o] = some v := by simp [run, ok]
  exact ⟨prior, op_fits prior (restrict pending (List.sublist_append_left ..)) ok,
    prefix_safe prior pending single⟩

private theorem journal_gross (log : Journal n) (a : Asset) :
    total a issued log = gross a (log.map Prod.snd) := by
  induction log with
  | nil => rfl
  | cons row rest ih =>
    simp [total, gross] at ih ⊢
    exact ih

/-- The mint weights of the actual committed journal fit inside the
    initial reservation. The journal also reconciles each wallet, supply
    and issuance policy against the final safe state. -/
theorem history (safe : Safe sc s) (room : Budget sc s (planned xs)) :
    Safe sc (execute s xs) ∧ Budget sc s ((journal s xs).map Prod.snd) ∧
    ∀ a, Reconciled a s (execute s xs) (journal s xs) ∧
      total a issued (journal s xs) ≤ gross a (planned xs) := by
  have sub := retained s xs
  refine ⟨(committed safe room (List.append_nil xs).symm).1, restrict room sub, fun a =>
    ⟨AssetHistory.history s xs a, ?_⟩⟩
  rw [journal_gross]
  exact gross_le sub a

private theorem gross_aligned (aligned : ∀ o ∈ left, Aligned sc o) (a : Asset) :
    tick sc a ∣ gross a left := by
  induction left with
  | nil => exact Nat.dvd_zero _
  | cons o rest ih =>
    refine Nat.dvd_add ?_ (ih (fun j h => aligned j (.tail _ h)))
    split
    · rename_i same
      subst a
      have h := aligned o (.head _)
      unfold Aligned at h
      cases act : o.action <;> simp [act, amount, issued] at h ⊢
      exact h
    · exact Nat.dvd_zero _

/-- Both sides of the supply reconciliation fit at the declared scale,
    as do the separate mint and burn totals. Repeated transfers need
    no mint capacity, so this bound does not cover their total volume. -/
theorem totals (safe : Safe sc s) (room : Budget sc s (planned xs)) (a : Asset) :
    let log := journal s xs
    AtScale (sc a) (total a issued log) ∧ AtScale (sc a) (total a destroyed log) ∧
      AtScale (sc a) (s.supply a + total a issued log) ∧
      AtScale (sc a) ((execute s xs).supply a + total a destroyed log) := by
  intro log
  obtain ⟨done, budget, reconciled⟩ := history safe room
  have flow := (reconciled a).1.supply
  have mints : tick sc a ∣ total a issued log := by
    rw [journal_gross]
    exact gross_aligned budget.1 a
  have aligned := Nat.dvd_add (safe.supply a) mints
  have cap : s.supply a + total a issued log < limit sc a := by
    rw [journal_gross]
    exact budget.2 a
  have sum := atScale (safe.digits a) aligned cap
  refine ⟨atScale (safe.digits a) mints (Nat.lt_of_le_of_lt (Nat.le_add_left ..) cap),
    ?_, sum, flow.symm ▸ sum⟩
  rw [← flow] at aligned cap
  exact atScale (safe.digits a) ((Nat.dvd_add_iff_right (done.supply a)).mpr aligned)
    (Nat.lt_of_le_of_lt (Nat.le_add_left ..) cap)

/-- A journal row has a representable amount and an attributed entry
    with an actual successful instruction and successful batch suffix. -/
theorem recorded {entries : List Entry} {e : Entry} (pass : approved entries)
    (mapped : Mapped entries xs) (safe : Safe sc s) (room : Budget sc s (planned xs))
    (member : (e, o) ∈ journal s xs) :
    Attributed entries e o ∧ AtScale (sc o.asset) (amount o.action) ∧
      Event s xs (fun root op => root = e ∧ op = o) := by
  obtain ⟨attr, event⟩ := AssetHistory.recorded pass mapped member
  refine ⟨attr, ?_, event⟩
  obtain ⟨before, x, after, left, op, right, u, v, final, cut, part, pre, _, ok, _, _, rfl⟩ := event
  exact (instruction safe room cut part pre ok).2.1

def guarded (sc : Asset → Nat) (xs : List (Invocation n)) :=
  xs.map fun x => { x with auth := LedgerScale.checked sc x.auth }

/-- Under the static budget, testing each step dynamically preserves
    the final state and the entire ordered journal, including its entry labels. -/
theorem same_history (safe : Safe sc s) (room : Budget sc s (planned xs)) :
    execute s (guarded sc xs) = execute s xs ∧ journal s (guarded sc xs) = journal s xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    obtain ⟨next, pending⟩ := committed safe room (before := [x]) (after := rest) rfl
    have tail := ih next pending
    change Budget sc s (x.ops ++ planned rest) at room
    have same := same_run safe (restrict room (List.sublist_append_left ..)) x.auth
    cases ok : run x.auth s x.ops <;>
      simpa [guarded, execute, journal, commit, same, ok] using tail

/-- The scale and accounting guarantees for every history mapped to a
    given public entry bundle, with an independent scale for each asset. -/
def Exact (entries : List Entry) : Prop :=
  ∀ {n : Nat} (s : State n) (xs : List (Invocation n)), Mapped entries xs →
    ∀ sc, Safe sc s → Budget sc s (planned xs) →
      let final := execute s xs
      let log := journal s xs
      (Safe sc final ∧ Budget sc s (log.map Prod.snd) ∧
        ∀ a, Reconciled a s final log ∧ total a issued log ≤ gross a (planned xs)) ∧
      (∀ e o, (e, o) ∈ log → Attributed entries e o ∧
        AtScale (sc o.asset) (amount o.action) ∧
        Event s xs (fun root op => root = e ∧ op = o)) ∧
      (∀ a, AtScale (sc a) (total a issued log) ∧ AtScale (sc a) (total a destroyed log) ∧
        AtScale (sc a) (s.supply a + total a issued log) ∧
        AtScale (sc a) (final.supply a + total a destroyed log)) ∧
      (∀ before after, xs = before ++ after →
        Safe sc (execute s before) ∧ Budget sc (execute s before) (planned after)) ∧
      (∀ before x after left right u, xs = before ++ x :: after → x.ops = left ++ right →
        run x.auth (execute s before) left = some u →
        Safe sc u ∧ Budget sc u (right ++ planned after)) ∧
      (∀ before x after left o right u v, xs = before ++ x :: after → x.ops = left ++ o :: right →
        run x.auth (execute s before) left = some u → step x.auth u o = some v →
        Safe sc u ∧ AtScale (sc o.asset) (amount o.action) ∧ Safe sc v ∧
          Budget sc v (right ++ planned after)) ∧
      (execute s (guarded sc xs) = final ∧ journal s (guarded sc xs) = log)

theorem exact_history {entries : List Entry} (pass : approved entries) : Exact entries := by
  intro n s xs mapped sc safe room
  exact ⟨history safe room, fun _ _ member => recorded pass mapped safe room member,
    totals safe room, fun _ _ cut => committed safe room cut,
    fun _ _ _ _ _ _ cut part ok => staged safe room cut part ok,
    fun _ _ _ _ _ _ _ _ cut part pre ok => instruction safe room cut part pre ok,
    same_history safe room⟩

end SoraSwap.ScaleHistory
