/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdObserver

/-! SharedCheck reads releases and exposures from the observation log
and checks reuse against posted batches. Interspersed invocations can
change step counts, so compare observers at equal event counts. -/
namespace SoraSwap.AttemptPrivacy
open MultiSigner (Step events)
open SignerTimeline (Population)
open SignerAudit (inputs projectStep Hashes)
open SharedCheck (Keys safe guard accepted)
open PostedHistory (Batch posted)
open CredentialGuard (allUsers Contains)
open SignerIsolation (Item)

variable {n : Nat} {s t : Ledger.State n} {p : Population}
  {xs ys left right front rest : List (Step p n)}

theorem observations (pk : Keys) (sha : Hashes) (k : Nat) (q : CanonicalRequest.Request)
    (xs : List (Step p n)) :
    (inputs xs).all (safe pk sha k q) =
      (inputs ((events xs).map Step.observe : List (Step p n))).all (safe pk sha k q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | invoke call =>
      simp only [inputs,events,List.filterMap_cons,projectStep,List.all_cons,safe,
        Bool.true_and] at ih ⊢
      exact ih
    | observe e =>
      cases h : projectStep (Step.observe e : Step p n) <;>
        simp only [inputs,events,List.filterMap_cons,List.map_cons,h,List.all_cons] at ih ⊢ <;>
        rw [ih]

theorem guard_eq (log : events xs = events ys) (pk : Keys) (sha : Hashes) (b : Batch n) :
    guard pk sha (inputs xs) b = guard pk sha (inputs ys) b := by
  unfold SharedCheck.guard
  cases b.tag with
  | none => rfl
  | some pair =>
    obtain ⟨k,q⟩ := pair
    simp only [Option.any_some]
    rw [observations pk sha k q xs,observations pk sha k q ys,log]

theorem same (log : events xs = events ys) (batches : posted s xs = posted t ys) :
    accepted s xs = accepted t ys := by
  rw [accepted,accepted,SharedCheck.check,SharedCheck.check,batches]
  rw [show guard p.verification p.sha (inputs xs) = guard p.verification p.sha (inputs ys) from
    funext (guard_eq log _ _)]

theorem aligned (log : events xs = events ys) (cut : xs = left ++ right)
    (other : ys = front ++ rest) (clock : (events left).length = (events front).length) :
    events left = events front := by
  rw [cut,other] at log
  simp only [events,List.filterMap_append] at log
  exact List.append_inj_left log clock

theorem knowledge (log : events xs = events ys) (i : Nat) (item : Item) :
    (SharedObserver.Before (events xs) i item ↔ SharedObserver.Before (events ys) i item) ∧
    (EdObserver.Before (events xs) i item ↔ EdObserver.Before (events ys) i item) := by
  rw [log]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Even when information from several profiles is pooled, a key or
password cannot be recovered as either component of a nested pair. -/
theorem hidden (log : events xs = events ys)
    (audit : CredentialGuard.passed allUsers (events xs) = true)
    (i : Nat) {item : Item} (secret : Contains p allUsers item) :
    ¬ EdObserver.Before (events ys) i item := by
  have ok := EdObserver.secure.mp (CredentialGuard.all_iff.mp audit)
  rw [← log]
  induction item with
  | key k => exact (ok.1 i k).1
  | password id => exact ok.2 i id
  | data | signature => contradiction
  | pair a b l r =>
    intro seen
    rcases secret with x|y
    · exact l x (.left seen)
    · exact r y (.right seen)

end SoraSwap.AttemptPrivacy
