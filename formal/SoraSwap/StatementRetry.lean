/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementSchedule
import SoraSwap.StatementPermitExamples

/-!
The same retry can succeed after an interruption before reservation
and fail after a lost response. Both schedules leave the same flags.
-/
namespace SoraSwap.StatementRetry
open StateRoot (Word)
open StatementMessage (Claim)
open StatementAuthority (Attempt)
open StatementCommit (prepare commit restore)
open StatementPermit (authorize)
open StatementOutput (Reply)
open StatementRecovery (serve step)
open StatementSchedule (finish)

variable {α : Type} {f : α → Claim} {book : List α} {used : List Word}
  {r : Attempt} {a : α} {read : α → Reply}

def retry (f : α → Claim) (read : α → Reply) (book : List α) (used : List Word)
    (r : Attempt) (reply : Reply) :=
  let s := restore used
  let spent := restore (r.request.nonce :: used)
  serve f read book s [⟨r,.before⟩,finish r] = (spent,[none,reply]) ∧
  serve f read book s [⟨r,.after⟩,finish r] = (spent,[none,none]) ∧
  serve f read book s [finish r,⟨r,.after⟩] = (spent,[reply,none])

theorem schedules (ok : authorize f book used r = some a) :
    retry f read book used r (read a) := by
  have first : commit f book (restore used) r = (restore (r.request.nonce :: used),some a) := by
    rw [StatementCommit.exact,ok]; rfl
  have second := StatementCommit.blocked (f := f) (book := book) (r := r)
    (s := restore (r.request.nonce :: used)) (by simp [restore])
  simp [retry,serve,step,finish,first,second]

open StatementAuthorityExamples (claim attempt)
open StatementPermitExamples (issued late otherChannel)

/-- Preparing a valid signature does not extend the challenge window
    or let a worker switch the authenticated channel. -/
theorem recheck :
    prepare id [claim] late.request = some claim ∧
    prepare id [claim] otherChannel.request = some claim ∧
    commit id [claim] (restore []) late = (restore [],none) ∧
    commit id [claim] (restore []) otherChannel = (restore [],none) := by
  have win : (commit id [claim] (restore []) attempt).2 = some claim := by
    rw [StatementCommit.exact,issued]
  have prepared := (StatementCommit.installed win).2.2.1
  have stale : prepare id [claim] late.request = some claim := prepared
  have moved : prepare id [claim] otherChannel.request = some claim := prepared
  refine ⟨stale,moved,?_,?_⟩
  · unfold commit; rw [stale]; rfl
  · unfold commit; rw [moved]; rfl

theorem lost : retry id (fun _ => some []) [claim] [] attempt (some []) :=
  schedules issued

theorem withheld : retry id (fun _ => none) [claim] [] attempt none :=
  schedules issued

end SoraSwap.StatementRetry
