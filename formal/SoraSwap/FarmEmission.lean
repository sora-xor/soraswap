/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmMargin

/-!
For an accepted request, compute the margin just after advancing the
slot with the old stake and budget. No subsequent part of that request
can change it. Rejected requests never publish an intermediate state.
-/
namespace SoraSwap.FarmEmission
open FarmCalls
open FarmCustody (Venue book reward)
open FarmLedger (unpaid fresh)
open Staking.Farm (Index Position earned share claim accrue reset sync emission)
open Cohorts
open FarmMargin (slack margin funds residue)
open FarmPrecision (exposure table)

variable {n : Nat} {v : Venue n} {i : Ledger.State n} {s t : Snapshot n} {r : Request n}

def staged (v : Venue n) (s : Snapshot n) (height : Nat) : Snapshot n :=
  {s with farm := advance v s height}

private theorem idle (i j : Index) (ps : Book) (empty : total ps = 0) :
    unpaid j ps = unpaid i ps := by
  unfold unpaid
  congr 1
  apply List.map_congr_left
  intro x mem
  simp [earned,FarmAccrual.inactive x mem empty,share]

theorem resize_unpaid (j : Index) (k : Nat) (l r : Book) (p : Position) (q : Nat)
    (sum : k = total (l ++ p :: r)) :
    unpaid (accrue j k p).1 (l ++ updated j k p q :: r) = unpaid j (l ++ p :: r) := by
  have other : unpaid (accrue j k p).1 (l ++ r) = unpaid j (l ++ r) := by
    rcases FarmAccrual.untouched (i := j) l r sum with eq | empty
    · rw [eq]
    exact idle _ _ _ empty
  have each : (updated j k p q).accrued + earned (accrue j k p).1 (updated j k p q) =
      p.accrued + earned j p := by simp [updated,reset,accrue,earned]
  simp only [unpaid,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at other ⊢
  omega

theorem pay_unpaid (v : Venue n) (j : Index) (p : Position) (l r : Book) :
    unpaid j (l ++ claim p v.tick :: r) + reward v p = unpaid j (l ++ p :: r) := by
  have le : reward v p ≤ p.accrued :=
    by simpa only [Nat.mul_one,reward] using (Pricing.floor_spec p.accrued 1 v.tick (by decide) v.positive).1
  have same : earned j (claim p v.tick) = earned j p := rfl
  simp only [unpaid,List.map_append,List.sum_append,List.map_cons,List.sum_cons,same]
  unfold reward at *
  simp only [claim]
  omega

private theorem cursor (c : Site n) (key : String) (x : Fin n) (p : Position) :
    table (c.write key x p) = table c.left ++ p :: table c.right := by
  simp [table,rows_write,book]

private theorem posted {y : FarmJournal.Payment n} (ok : post v s y = some t) :
    slack t = slack s := by
  unfold post at ok
  split at ok
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  contradiction

private theorem changed (past : Traced v i s) (height : Nat) (key : String) (x : Fin n)
    (c : Site n) (q : Nat)
    (before : table s.positions = table c.left ++ c.position :: table c.right ∨
      c = ⟨[],fresh (advance v s height).index,s.positions⟩) :
    slack (resize s (advance v s height) key x c q) = slack (staged v s height) := by
  obtain ⟨h,_⟩ := past
  have sum : s.totals.stake = total (table s.positions) :=
    (FarmLedger.valid (FarmCustody.projection h)).stake
  let j := (advance v s height).index
  have old : s.totals.stake = total (table c.left ++ c.position :: table c.right) ∧
      unpaid j (table s.positions) = unpaid j (table c.left ++ c.position :: table c.right) := by
    rcases before with before | rfl
    · rw [← before]
      exact ⟨sum,rfl⟩
    simp [sum,total,table,rows,book,unpaid,earned,share,fresh]
  simp only [slack,resize,staged,cursor,FarmLedger.move]
  rw [resize_unpaid _ _ _ _ _ _ old.1,← old.2]

theorem stable (past : Traced v i s) (ok : attempt v s r = some t) :
    slack t = slack (staged v s r.height) := by
  unfold attempt at ok
  split at ok
  · split at ok
    · cases ok
      rfl
    contradiction
  · split at ok
    · rw [posted ok]
      simp [slack,staged,advance,sync]
      omega
    contradiction
  · split at ok
    · split at ok
      · rw [posted ok]
        exact changed past _ _ _ _ _ (.inr rfl)
      · rename_i hit
        split at ok
        · rw [posted ok]
          exact changed past _ _ _ _ _ (.inl (by rw [located hit,cursor]))
        contradiction
    contradiction
  · split at ok
    · contradiction
    · rename_i hit
      split at ok
      · rw [posted ok]
        exact changed past _ _ _ _ _ (.inl (by rw [located hit,cursor]))
      contradiction
  · rename_i key _
    split at ok
    · contradiction
    · rename_i x c hit
      split at ok
      · rw [posted ok]
        have same := changed past r.height key r.caller c c.position.stake
          (v := v) (.inl (by rw [located hit,cursor]))
        rw [← same]
        simp only [slack,resize,FarmLedger.move,cursor]
        have paid := pay_unpaid v ((accrue (advance v s r.height).index s.totals.stake c.position).1)
          (updated (advance v s r.height).index s.totals.stake c.position c.position.stake)
          (table c.left) (table c.right)
        omega
      contradiction

theorem synchronized (past : Traced v i s) (ok : attempt v s r = some t) :
    margin v i t = margin v i (staged v s r.height) ∧
      margin v i t * Staking.Farm.scale + exposure s =
        residue (advance v s r.height).index (table s.positions) := by
  let a : Request n := {r with action := .syncSlot}
  have advanceOK : attempt v s a = some (staged v s r.height) := by
    simp [attempt,a,staged,(FarmClock.forward ok).1]
  have middle := (FarmCalls.successful past advanceOK).1
  have same : margin v i t = margin v i (staged v s r.height) := by
    rw [funds (FarmCalls.successful past ok).1,stable past ok,funds middle]
  have eq := FarmMargin.reconcile middle
  rw [FarmPrecision.successful past advanceOK,
    show FarmPrecision.change v s a = 0 from rfl,Int.add_zero] at eq
  exact ⟨same,by rw [same]; exact eq⟩

theorem no_emission (past : Traced v i s) (ok : attempt v s r = some t)
    (zero : emission s.farm r.height v.rate s.totals.stake = 0) :
    margin v i t = margin v i s := by
  rw [(synchronized past ok).1]
  simp [margin,staged,advance,sync,zero,Staking.Farm.advance]

end SoraSwap.FarmEmission
