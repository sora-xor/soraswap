/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementCommit

/-!
A schedule records contention in atomic reservation order. A request
can stop before that point, lose its response after that point, or
finish. A restart retains just the spent flags. Replies are aligned
with jobs, with none for both an interrupted job and a withheld reply.
-/
namespace SoraSwap.StatementRecovery
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Attempt)
open StatementCommit (Store restore commit)
open StatementPermit (Grant run)
open StatementOutput (Reply output)
open FundingPlan (Flow)

inductive Phase where
  | before
  | after
  | finish
  deriving DecidableEq

structure Job where
  attempt : Attempt
  phase : Phase

def attempts (jobs : List Job) :=
  jobs.filterMap fun j => if j.phase = .before then none else some j.attempt

variable {α β : Type}

def step (f : α → Claim) (read : α → Reply) (book : List α) (s : Store) (j : Job) :
    Store × Reply :=
  match j.phase with
  | .before => (s,none)
  | .after => ((commit f book s j.attempt).1,none)
  | .finish =>
    let (next,answer) := commit f book s j.attempt
    (next,answer.bind read)

def serve (f : α → Claim) (read : α → Reply) (book : List α) (s : Store) :
    List Job → Store × List Reply
  | [] => (s,[])
  | j :: js =>
    let (next,reply) := step f read book s j
    let (last,replies) := serve f read book next js
    (last,reply :: replies)

variable {f : α → Claim} {g : β → Claim} {read : α → Reply} {view : β → Reply}
  {book : List α} {other : List β} {used : List Word} {s : Store} {w : Word}
  {jobs l tail more : List Job} {j k : Job} {a : α} {ys : List Flow}

theorem length (f : α → Claim) (read : α → Reply) (book : List α) (s : Store) (jobs : List Job) :
    (serve f read book s jobs).2.length = jobs.length := by
  induction jobs generalizing s <;> simp_all [serve]

theorem restart (f : α → Claim) (read : α → Reply) (book : List α)
    (s : Store) (l tail : List Job) :
    serve f read book s (l ++ tail) =
      let first := serve f read book s l
      let next := serve f read book first.1 tail
      (next.1,first.2 ++ next.2) := by
  induction l generalizing s <;> simp_all [serve]

theorem atJob (split : jobs = l ++ j :: tail) :
    (serve f read book s jobs).2[l.length]? =
      some (step f read book (serve f read book s l).1 j).2 := by
  rw [split,restart]
  simp only [serve,List.getElem?_append_right (Nat.le_of_eq (length ..)),length,
    Nat.sub_self,List.getElem?_cons_zero]

/-- Exact durable state after every prefix, independent of audit results. -/
theorem durable (f : α → Claim) (read : α → Reply) (book : List α)
    (used : List Word) (jobs : List Job) :
    (serve f read book (restore used) jobs).1 =
      restore (run f book used (attempts jobs)).used := by
  induction jobs generalizing used with
  | nil => rfl
  | cons j js ih =>
    cases ph : j.phase <;>
      simp [serve,step,ph,StatementCommit.exact,ih,attempts,run] at *

theorem retained (spent : s w = true) : (serve f read book s jobs).1 w = true := by
  induction jobs generalizing s with
  | nil => exact spent
  | cons j js ih =>
    apply ih (s := (step f read book s j).1)
    cases ph : j.phase <;> simp only [step,ph]
    · exact spent
    · exact StatementCommit.retained spent
    · exact StatementCommit.retained spent

/-- The position changes because jobs lost before commit never reach
    the serial verifier. Jobs lost after commit still count. -/
theorem simulate (split : jobs = l ++ j :: tail) :
    (serve f read book (restore used) jobs).2[l.length]? =
      if j.phase = .finish then
        (output f read book used (attempts l ++ j.attempt :: attempts tail))[(attempts l).length]?
      else some none := by
  rw [atJob split,durable,StatementOutput.position rfl]
  cases ph : j.phase <;> simp [step,ph,StatementCommit.exact]

theorem released (split : jobs = l ++ j :: tail) :
    (serve f read book (restore used) jobs).2[l.length]? = some (some ys) ↔
      j.phase = .finish ∧ ∃ a, Grant f book (run f book used (attempts l)).used j.attempt a ∧
        read a = some ys := by
  rw [simulate split]
  split
  · rename_i finished
    rw [StatementOutput.release_iff rfl,and_iff_right finished]
  · simp_all

theorem consumed (split : jobs = l ++ j :: tail) (reached : j.phase ≠ .before)
    (valid : Grant f book (run f book used (attempts l)).used j.attempt a) :
    (serve f read book (restore used) jobs).1 j.attempt.request.nonce = true := by
  rw [durable,restore,decide_eq_true_eq]
  have atCommit : attempts jobs = attempts l ++ j.attempt :: attempts tail := by
    simp [split,attempts,List.filterMap_append,reached]
  exact StatementPermit.consumed atCommit ((StatementPermit.granted atCommit).mpr valid)

/-- Even an unreported successful authorization precludes disclosure
    after a restart, with any later verifier sharing this store. -/
theorem replay (split : jobs = l ++ j :: tail) (reached : j.phase ≠ .before)
    (valid : Grant f book (run f book used (attempts l)).used j.attempt a)
    (same : k.attempt.request.nonce = j.attempt.request.nonce) (after : List Job) :
    (serve g view other (serve f read book (restore used) jobs).1 (more ++ k :: after)).2[more.length]? =
      some none := by
  rw [atJob rfl]
  have spent : (serve g view other (serve f read book (restore used) jobs).1 more).1
      k.attempt.request.nonce = true := by
    rw [same]
    exact retained (consumed split reached valid)
  cases ph : k.phase <;> simp [step,ph,StatementCommit.blocked spent]

end SoraSwap.StatementRecovery
