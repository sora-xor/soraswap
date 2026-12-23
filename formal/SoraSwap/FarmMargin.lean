/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmOpening

/-!
Separate the fractions still present in the book from paid and currently
claimable whole model units. This gives an exact identity against the
treasury, in either asset configuration and with any opening balance.
-/
namespace SoraSwap.FarmMargin
open FarmCalls
open FarmCustody (Venue)
open FarmPrecision (table changes exposure Covered)
open FarmLedger (gap paid unpaid required liability)
open FarmPosted (Manager Ready Reserve)
open FarmOpening (replay)
open Staking.Farm (scale Index earned)
open Cohorts

variable {n : Nat} {s : Snapshot n} {v : Venue n} {i : Ledger.State n}

/-- Scaled units not yet reflected in the whole-unit reward obligation. -/
def residue (j : Index) (ps : Book) : Nat :=
  gap j ps + (ps.map fun p => pending j p % scale).sum

theorem parts (j : Index) (ps : Book) :
    liability j ps = (paid ps + unpaid j ps) * scale + residue j ps := by
  have split : assets j ps =
      (paid ps + unpaid j ps) * scale + (ps.map fun p => pending j p % scale).sum := by
    induction ps with
    | nil => simp [assets,paid,unpaid]
    | cons p ps ih =>
      have each := Nat.div_add_mod (pending j p) scale
      rw [Nat.mul_comm] at each
      change earned j p * scale + pending j p % scale = pending j p at each
      simp only [assets,paid,unpaid,List.map_cons,List.sum_cons,value,Nat.add_mul] at *
      omega
  unfold liability residue
  omega

/-- Signed reward funding left after distributions, budget and all accrued
    and individually earned amounts. No subtraction is saturated at zero. -/
def slack (s : Snapshot n) : Int :=
  (s.totals.funded : Int) - s.totals.distributed - s.farm.budget -
    unpaid s.farm.index (table s.positions)

/-- Free reward-asset balance above the protected opening treasury,
    budget, unpaid entitlement and any principal held in that asset. -/
def margin (v : Venue n) (i : Ledger.State n) (s : Snapshot n) : Int :=
  (s.ledger.balance v.reward v.treasury : Int) - i.balance v.reward v.treasury -
    s.farm.budget - unpaid s.farm.index (table s.positions) -
    (if v.reward = v.principal then total (table s.positions) else (0 : Nat))

theorem funds (past : Traced v i s) : margin v i s = slack s := by
  obtain ⟨h,_⟩ := past
  have valid := FarmLedger.valid (FarmCustody.projection h)
  have stake : s.totals.stake = total (table s.positions) := valid.stake
  have held := valid.custody
  have eq := FarmCustody.treasury h v.reward
  unfold margin slack
  by_cases same : v.reward = v.principal <;> simp [same] at eq ⊢ <;> omega

theorem reconcile (past : Traced v i s) :
    margin v i s * scale + exposure s = residue s.farm.index (table s.positions) := by
  rw [funds past]
  obtain ⟨h,_⟩ := past
  have dist : s.totals.distributed = paid (table s.positions) :=
    (FarmLedger.valid (FarmCustody.projection h)).distributions
  unfold slack exposure required
  rw [dist,parts]
  unfold scale
  omega

theorem treasury (v : Venue n) (i : Ledger.State n) (height : Nat) (rs : List (Request n)) :
    let s := run v (initial i height) rs
    margin v i s * scale + (changes v (initial i height) rs).sum =
      residue s.farm.index (table s.positions) := by
  have start : Traced v i (initial i height) := ⟨_,.start height⟩
  have identity := reconcile (traced v i height rs).1
  have opening : exposure (initial i height) = 0 := by
    simp [exposure,initial,required,liability,table,rows,FarmCustody.book,assets,gap,
      fractions,total,Staking.Farm.share]
  rw [FarmPrecision.history start,opening,Int.zero_add] at identity
  exact identity

theorem covered_iff (past : Traced v i s) :
    Covered v i s ↔ 0 ≤ margin v i s := by
  rw [funds past]
  unfold slack
  constructor
  · intro ok
    have := ok.funded
    omega
  intro ok
  exact FarmPrecision.of_funding past (by omega)

theorem ready_iff (c : Manager n) (height : Nat) (rs : List (Request n)) :
    Ready c (replay c height rs) ↔ 0 ≤ margin c.venue c.origin (replay c height rs) := by
  constructor
  · intro ok
    have h := ok.2.2
    unfold Reserve at h
    unfold margin table
    simp only at h
    omega
  intro cash
  exact FarmOpening.opening c height rs ((covered_iff (traced _ _ _ _).1).mpr cash)

theorem exact_reserve (c : Manager n) (height : Nat) (rs : List (Request n)) :
    let s := replay c height rs
    Ready c s ↔ (changes c.venue (initial c.origin height) rs).sum ≤
      (residue s.farm.index (table s.positions) : Int) := by
  have balance := treasury c.venue c.origin height rs
  dsimp only
  rw [ready_iff]
  simp only [replay,scale] at balance ⊢
  omega

end SoraSwap.FarmMargin
