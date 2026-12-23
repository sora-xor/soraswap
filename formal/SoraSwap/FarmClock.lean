/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmWindow

/-!
The slot bound can be measured since initialization. Translate each
accepted public call to the clock with zero origin. Earlier rejected
requests need no counterpart, since they leave the snapshot unchanged.
-/
namespace SoraSwap.FarmClock
open FarmCalls
open FarmCustody (Venue)
open Staking.Farm (sync emission scale)
variable {n : Nat} {s t : Snapshot n} {v : Venue n} {r : Request n}
  {origin : Nat} {i : Ledger.State n}

def relative (origin : Nat) (s : Snapshot n) : Snapshot n :=
  {s with farm := {s.farm with slot := s.farm.slot - origin}}

def earlier (origin : Nat) (r : Request n) : Request n :=
  {r with height := r.height - origin}

private theorem posted {y : FarmJournal.Payment n} (ok : post v s y = some t) :
    t.farm.slot = s.farm.slot ∧ t.positions.length = s.positions.length ∧
      post v (relative origin s) y = some (relative origin t) := by
  unfold post at *
  split at ok
  · rename_i valid
    obtain ⟨l,success,eq⟩ := Option.map_eq_some_iff.mp ok
    subst t
    exact ⟨rfl,rfl,by simp [relative,valid,success]⟩
  contradiction

private theorem sameLength {k : String} {x : Fin n} {c : Site n}
    (hit : find k s.positions = some (x,c)) :
    s.positions.length = c.left.length + (c.right.length + 1) := by
  rw [located hit]
  simp [Site.write]

theorem forward (ok : attempt v s r = some t) :
    s.farm.slot ≤ r.height ∧ t.farm.slot = r.height ∧
    s.positions.length ≤ t.positions.length := by
  unfold attempt at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨by assumption,rfl,Nat.le_refl _⟩
    contradiction
  · split at ok
    · obtain ⟨slot,size,_⟩ := posted (origin := 0) ok
      exact ⟨by grind,slot,Nat.le_of_eq size.symm⟩
    contradiction
  · split at ok
    · split at ok
      · obtain ⟨slot,size,_⟩ := posted (origin := 0) ok
        exact ⟨by grind,slot,by rw [size]; exact Nat.le_succ _⟩
      · rename_i hit
        split at ok
        · obtain ⟨slot,size,_⟩ := posted (origin := 0) ok
          exact ⟨by grind,slot,by rw [size,sameLength hit]; simp [resize,Site.write]⟩
        contradiction
    contradiction
  · split at ok
    · contradiction
    · rename_i hit
      split at ok
      · obtain ⟨slot,size,_⟩ := posted (origin := 0) ok
        exact ⟨by grind,slot,by rw [size,sameLength hit]; simp [resize,Site.write]⟩
      contradiction
  · split at ok
    · contradiction
    · rename_i hit
      split at ok
      · obtain ⟨slot,size,_⟩ := posted (origin := 0) ok
        exact ⟨by grind,slot,by rw [size,sameLength hit]; simp [Site.write]⟩
      contradiction

theorem translate (start : origin ≤ s.farm.slot) (ok : attempt v s r = some t) :
    attempt v (relative origin s) (earlier origin r) = some (relative origin t) := by
  have pre := (forward ok).1
  have allowed : s.farm.slot - origin ≤ r.height - origin := by omega
  have elapsed : r.height - origin - (s.farm.slot - origin) = r.height - s.farm.slot := by omega
  simp only [attempt,earlier,relative,pre,allowed,true_and,and_true,↓reduceIte] at ok ⊢
  cases action : r.action <;> simp only [action] at ok ⊢
  · cases ok
    simp [advance,sync,emission,elapsed]
  all_goals
    repeat' first
      | contradiction
      | split at ok
  all_goals
    have result := (posted (origin := origin) ok).2
    simp_all +contextual [deposit,payout,resize,advance,sync,emission,relative]

theorem segment (rs : List (Request n)) (start : origin ≤ s.farm.slot)
    (past : Traced v i (relative origin s)) :
    let t := run v s rs
    Traced v i (relative origin t) ∧ s.farm.slot ≤ t.farm.slot ∧
      s.positions.length ≤ t.positions.length := by
  induction rs generalizing s with
  | nil => exact ⟨past,Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    simp only [run,List.foldl_cons,commit]
    cases step : attempt v s r with
    | none => exact ih start past
    | some t =>
      obtain ⟨le,slot,size⟩ := forward step
      rw [← slot] at le
      have next := (successful past (translate start step)).1
      obtain ⟨finish,after,large⟩ := ih (Nat.le_trans start le) next
      exact ⟨finish,Nat.le_trans le after,Nat.le_trans size large⟩

theorem elapsed (v : Venue n) (i : Ledger.State n) (origin : Nat) (requests : List (Request n)) :
    let t := run v (initial i origin) requests
    Traced v i (relative origin t) ∧ origin ≤ t.farm.slot := by
  have init : relative origin (initial i origin) = initial i 0 := by simp [initial,relative]
  have past : Traced v i (relative origin (initial i origin)) := by
    rw [init]
    exact ⟨_,.start 0⟩
  obtain ⟨history,later,_⟩ := segment requests (Nat.le_refl _) past
  exact ⟨history,later⟩

def span (origin : Nat) (s : Snapshot n) :=
  (s.farm.slot - origin - 1) * (s.positions.length - 1)

/-- One final height and position count suffice to check every prefix.
    A rejected request, including an attempted rewind, does not advance
    the clock or create a position. -/
theorem prefixes (v : Venue n) (i : Ledger.State n) (origin : Nat)
    (before after : List (Request n))
    (bound : span origin (run v (initial i origin) (before ++ after)) < scale) :
    FarmPrecision.Covered v i (run v (initial i origin) before) := by
  let t := run v (initial i origin) before
  let u := run v t after
  have size : span origin u < scale := by simpa [u,t,run] using bound
  obtain ⟨prior,atLeast⟩ := elapsed v i origin before
  have facts : Traced v i (relative origin u) ∧ t.farm.slot ≤ u.farm.slot ∧
      t.positions.length ≤ u.positions.length := segment after atLeast prior
  have ok := FarmWindow.positions prior (count := u.positions.length)
    (height := u.farm.slot - origin) facts.2.2 (.inl (Nat.sub_le_sub_right facts.2.1 origin)) size
  exact ⟨ok.funded,ok.principal,ok.reserve⟩

theorem reserve (v : Venue n) (i : Ledger.State n) (origin : Nat)
    (requests : List (Request n))
    (bound : span origin (run v (initial i origin) requests) < scale) :
    FarmPrecision.Covered v i (run v (initial i origin) requests) :=
  prefixes v i origin requests [] (by simpa using bound)

end SoraSwap.FarmClock
