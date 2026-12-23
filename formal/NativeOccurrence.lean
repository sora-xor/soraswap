/- SPDX-License-Identifier: Apache-2.0 -/
import NativeScale

/-!
Recover the invocation, the precise grant and the intermediate ledgers
at a cut in the native principal replay. The complete prefix and suffix
distinguish repeated operations even when they produce identical events.
-/
namespace SoraSwap.NativeOccurrence
open Ledger
open AssetAccess (Entry approved)
open AssetTrace (Invocation execute Mapped Attributed)
open AssetHistory (Journal journal)
open NativeScale (Layout Matches events Ready Receipt)
open Iroha (LedgerEvent)

variable {n : Nat} {s u v t : State n} {xs : List (Invocation n)}
  {auth : Admit n} {o : Op n} {ops : List (Op n)} {root : Entry}
  {left right : Journal n} {m : Layout n} {l b f : Iroha.Ledger}
  {entries : List Entry} {pre post : List LedgerEvent} {e : LedgerEvent}

/-- Split both the original invocation list and the committed journal.
    The prefix of the selected call starts after all earlier commits.
    The suffix of that call must succeed for the row to be visible. -/
def Origin (s : State n) (xs : List (Invocation n)) (left : Journal n)
    (root : Entry) (o : Op n) (right : Journal n) (u v : State n) : Prop :=
  ∃ before x after first last final,
    xs = before ++ x :: after ∧ x.entry = root ∧ x.ops = first ++ o :: last ∧
    left = journal s before ++ first.map (root, ·) ∧
    right = last.map (root, ·) ++ journal final after ∧
    run x.auth (execute s before) x.ops = some final ∧
    run x.auth (execute s before) first = some u ∧
    x.auth u o = true ∧ allowed u o.asset o.action = true ∧
    step x.auth u o = some v ∧ run x.auth v last = some final

private theorem split_call {first last : List (Op n)}
    (ok : run auth s (first ++ o :: last) = some t) :
    ∃ u v, run auth s first = some u ∧ auth u o = true ∧
      allowed u o.asset o.action = true ∧ step auth u o = some v ∧ run auth v last = some t := by
  induction first generalizing s with
  | nil =>
    obtain ⟨v, hit, tail⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨s, v, rfl, (exact_step hit).1, ?_, hit, tail⟩
    unfold step at hit
    split at hit
    · rename_i checks
      exact (Bool.and_eq_true_iff.mp checks).2
    · contradiction
  | cons p ps ih =>
    obtain ⟨a, head, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u, v, earlier, checks⟩ := ih rest
    exact ⟨u, v, by simp [run, head, earlier], checks⟩

private theorem earlier {x : Invocation n} {front : Journal n}
    (state : commit x.auth s x.ops = t)
    (rows : ∀ ys, journal s (x :: ys) = front ++ journal t ys)
    (hit : ∃ u v, Origin t xs left root o right u v) :
    ∃ u v, Origin s (x :: xs) (front ++ left) root o right u v := by
  obtain ⟨u, v, before, y, after, first, last, final, cut, name, ops, pre, post,
    done, start, rest⟩ := hit
  refine ⟨u, v, x :: before, y, after, first, last, final, by simp [cut],
    name, ops, ?_, post, ?_, ?_, rest⟩
  · rw [rows, pre, List.append_assoc]
  · simpa only [execute, state] using done
  · simpa only [execute, state] using start

theorem origin (atRow : journal s xs = left ++ (root, o) :: right) :
    ∃ u v, Origin s xs left root o right u v := by
  induction xs generalizing s left with
  | nil => simp [journal] at atRow
  | cons x xs ih =>
    cases ok : run x.auth s x.ops with
    | none =>
      have empty (ys) : journal s (x :: ys) = [] ++ journal s ys := by simp [journal, ok]
      rw [empty] at atRow
      exact earlier (by simp [commit, ok]) empty (ih atRow)
    | some t =>
      have batch (ys) : journal s (x :: ys) =
          x.ops.map (x.entry, ·) ++ journal t ys := by simp [journal, ok]
      rw [batch] at atRow
      rcases List.append_eq_append_iff.mp atRow with ⟨tail, pre, rest⟩ | ⟨suffix, full, rest⟩
      · rw [pre]
        exact earlier (by simp [commit, ok]) batch (ih rest)
      · cases suffix with
        | nil =>
          rw [List.append_nil] at full
          rw [← full, ← List.append_nil (x.ops.map _)]
          exact earlier (by simp [commit, ok]) batch (ih rest.symm)
        | cons head tail =>
          simp only [List.cons_append, List.cons.injEq] at rest
          obtain ⟨rfl, rfl⟩ := rest
          obtain ⟨first, more, ops, prefixRows, suffixRows⟩ := List.map_eq_append_iff.mp full
          obtain ⟨op, last, rfl, same, rfl⟩ := List.map_eq_cons_iff.mp suffixRows
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          obtain ⟨u, v, checks⟩ := split_call (ops ▸ ok : run x.auth s (first ++ op :: last) = some t)
          exact ⟨u, v, [], x, xs, first, last, t, rfl, rfl, ops, prefixRows.symm, rfl, ok, checks⟩

private theorem split_replay (ok : Iroha.replay (pre ++ post) l = .ok f) :
    ∃ b, Iroha.replay pre l = .ok b ∧ Iroha.replay post b = .ok f := by
  rw [Iroha.replay_append] at ok
  cases first : Iroha.replay pre l with
  | error => simp [first] at ok
  | ok b => exact ⟨b, rfl, by simpa only [first] using ok⟩

private theorem match_ops (start : Matches m s l) (ok : run auth s ops = some t)
    (host : Iroha.replay (ops.map m.event) l = .ok b) : Matches m t b := by
  induction ops generalizing s l with
  | nil => cases ok; cases host; exact start
  | cons o rest ih =>
    obtain ⟨u, paid, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, applied, tail⟩ := Iroha.replay_cons_ok host
    exact ih (NativeScale.agree start paid applied).1 more tail

private theorem match_calls (start : Matches m s l)
    (host : Iroha.replay (events m (journal s xs)) l = .ok b) : Matches m (execute s xs) b := by
  induction xs generalizing s l with
  | nil => cases host; exact start
  | cons x xs ih =>
    cases ok : run x.auth s x.ops with
    | none =>
      simp only [execute, commit, ok, Option.getD_none]
      exact ih start (by simpa only [journal, ok] using host)
    | some t =>
      have cut : events m (journal s (x :: xs)) =
          x.ops.map m.event ++ events m (journal t xs) := by
        simp [journal, ok, events, List.map_map, Function.comp_def]
      rw [cut] at host
      obtain ⟨a, first, rest⟩ := split_replay host
      simp only [execute, commit, ok]
      exact ih (match_ops start ok first) rest

/-- Both ledgers agree immediately before and after this event.
    Intermediate states need not be externally visible. -/
def Occurrence (entries : List Entry) (m : Layout n) (s : State n) (xs : List (Invocation n))
    (l f : Iroha.Ledger) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ left root o right u v a b,
    journal s xs = left ++ (root, o) :: right ∧
    events m left = pre ∧ m.event o = e ∧ events m right = post ∧
    Origin s xs left root o right u v ∧ Attributed entries root o ∧
    Iroha.replay pre l = .ok a ∧ e.apply a = .ok b ∧ Iroha.replay post b = .ok f ∧
    Matches m u a ∧ Matches m v b

theorem occurrence (pass : approved entries) (mapped : Mapped entries xs)
    (start : Matches m s l) (host : Iroha.replay (events m (journal s xs)) l = .ok f)
    (cut : events m (journal s xs) = pre ++ e :: post) : Occurrence entries m s xs l f pre e post := by
  rw [cut] at host
  obtain ⟨a, prior, tail⟩ := split_replay host
  obtain ⟨b, applied, later⟩ := Iroha.replay_cons_ok tail
  rw [events, List.map_map] at cut
  obtain ⟨left, more, rows, front, rest⟩ := List.map_eq_append_iff.mp cut
  obtain ⟨⟨root, o⟩, right, rfl, eq, back⟩ := List.map_eq_cons_iff.mp rest
  have first : events m left = pre := by rw [events, List.map_map, front]
  have last : events m right = post := by rw [events, List.map_map, back]
  have event : m.event o = e := eq
  obtain ⟨u, v, source⟩ := origin rows
  have attr := (AssetHistory.recorded pass mapped (s := s) (e := root) (o := o)
    (by rw [rows]; simp)).1
  refine ⟨left, root, o, right, u, v, a, b, rows, first, event, last, source, attr,
    prior, applied, later, ?_⟩
  obtain ⟨before, x, after, prefixOps, suffixOps, final, _, _, _, prefixRows, _, _,
    prefixRun, _, _, paid, _⟩ := source
  have prefixEvents : pre = events m (journal s before) ++ prefixOps.map m.event := by
    rw [← first, prefixRows]
    simp [events, List.map_map, Function.comp_def]
  rw [prefixEvents] at prior
  obtain ⟨mid, calls, part⟩ := split_replay prior
  have matched := match_ops (match_calls start calls) prefixRun part
  rw [← event] at applied
  exact ⟨matched, (NativeScale.agree matched paid applied).1⟩

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} (m : Layout n) (s : State n) (xs : List (Invocation n)) (l : Iroha.Ledger),
    Mapped entries xs → Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned xs) →
    (∀ row ∈ journal s xs, Ready m l row.2) →
    ∃ f, Receipt entries m s xs l f ∧ ∀ pre e post, events m (journal s xs) = pre ++ e :: post →
      Occurrence entries m s xs l f pre e post

theorem verified (pass : approved entries) : Checked entries := by
  intro n m s xs l mapped start safe room ready
  obtain ⟨f, receipt⟩ := NativeScale.verified pass m s xs l mapped start safe room ready
  exact ⟨f, receipt, fun _ _ _ cut => occurrence pass mapped start receipt.replay cut⟩

end SoraSwap.NativeOccurrence

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeOccurrence.origin, `SoraSwap.NativeOccurrence.occurrence,
      `SoraSwap.NativeOccurrence.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked exact invocation, grant and intermediate ledgers at each native event"
