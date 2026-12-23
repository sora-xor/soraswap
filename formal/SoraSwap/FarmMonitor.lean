/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmEmission

/-!
Find the minimum signed treasury margin over all prefixes in one replay.
Only positive emissions can lower the margin. Even then, the accumulated
rounding changes can rule out a new minimum without reading other positions.
-/
namespace SoraSwap.FarmMonitor
open FarmCalls
open FarmCustody (Venue)
open Staking.Farm (scale emission)
open FarmPrecision (exposure change table Covered)
open FarmMargin (margin residue)
open FarmPosted (Manager Ready)
open FarmOpening (replay)

variable {n : Nat} {v : Venue n} {i : Ledger.State n} {s t : Snapshot n} {r : Request n}

/-- The lower bound obtained by setting every remaining fraction to zero
    already suffices unless the margin could fall by at least a whole unit. -/
def inspect (v : Venue n) (s : Snapshot n) (height : Nat) (z low : Int) : Int :=
  if emission s.farm height v.rate s.totals.stake = 0 then low
  else if z + low * scale < (scale : Int) then low
  else min low (((residue (advance v s height).index (table s.positions) : Int) - z) / scale)

def scan (v : Venue n) (s : Snapshot n) (z low : Int) : List (Request n) → Int
  | [] => low
  | r :: rest =>
    match attempt v s r with
    | none => scan v s z low rest
    | some t => scan v t (z + change v s r) (inspect v s r.height z low) rest

def minimum (v : Venue n) (i : Ledger.State n) (s : Snapshot n) (rs : List (Request n)) : Int :=
  scan v s (exposure s) (margin v i s) rs

def audit (v : Venue n) (i : Ledger.State n) (height : Nat) (rs : List (Request n)) : Int :=
  scan v (initial i height) 0 0 rs

theorem inspected (past : Traced v i s) (ok : attempt v s r = some t) (low : Int)
    (prior : low ≤ margin v i s) :
    inspect v s r.height (exposure s) low = min low (margin v i t) := by
  have eq := (FarmEmission.synchronized past ok).2
  unfold inspect
  split
  · rename_i zero
    rw [FarmEmission.no_emission past ok zero]
    omega
  unfold scale at *
  split
  · omega
  omega

private theorem step (past : Traced v i s) (r : Request n) (rest : List (Request n))
    (low : Int) (prior : low ≤ margin v i s) :
    scan v s (exposure s) low (r :: rest) =
      scan v (commit v s r) (exposure (commit v s r)) (min low (margin v i (commit v s r))) rest := by
  rw [scan]
  unfold commit
  cases ok : attempt v s r with
  | none => simp [Int.min_eq_left prior]
  | some t => simp only [Option.getD_some,inspected past ok low prior,FarmPrecision.successful past ok]

theorem bound (past : Traced v i s) (rs : List (Request n)) (low b : Int)
    (prior : low ≤ margin v i s) :
    b ≤ scan v s (exposure s) low rs ↔ b ≤ low ∧
      ∀ k, b ≤ margin v i (run v s (rs.take k)) := by
  induction rs generalizing s low with
  | nil =>
    simp only [scan,List.take_nil,run,List.foldl_nil]
    exact ⟨fun h => ⟨h,fun _ => Int.le_trans h prior⟩,fun h => h.1⟩
  | cons r rest ih =>
    have next : Traced v i (commit v s r) := (FarmCalls.history past [r]).1
    rw [step past r rest low prior,ih next _ (Int.min_le_right _ _)]
    constructor
    · rintro ⟨le,all⟩
      refine ⟨by omega,fun k => ?_⟩
      cases k with
      | zero => exact Int.le_trans (by omega) prior
      | succ j => exact all j
    rintro ⟨first,all⟩
    have second : b ≤ margin v i (commit v s r) := all 1
    exact ⟨by omega,fun k => all (k+1)⟩

theorem minimum_iff (past : Traced v i s) (rs : List (Request n)) (b : Int) :
    b ≤ minimum v i s rs ↔ ∀ k, b ≤ margin v i (run v s (rs.take k)) := by
  unfold minimum
  rw [bound past rs _ b (Int.le_refl _)]
  exact ⟨And.right,fun all => ⟨all 0,all⟩⟩

/-- The computed minimum is attained by a real prefix. -/
theorem attained (past : Traced v i s) (rs : List (Request n)) :
    ∃ k ≤ rs.length, minimum v i s rs = margin v i (run v s (rs.take k)) := by
  have le := (minimum_iff past rs _).mp (Int.le_refl _)
  apply Classical.byContradiction
  intro miss
  have better : minimum v i s rs + 1 ≤ minimum v i s rs := by
    apply (minimum_iff past rs _).mpr
    intro k
    have bounded : ∀ j ≤ rs.length, minimum v i s rs + 1 ≤ margin v i (run v s (rs.take j)) := by
      intro j hj
      have lower := le j
      have ne : minimum v i s rs ≠ margin v i (run v s (rs.take j)) := fun eq => miss ⟨j,hj,eq⟩
      omega
    by_cases small : k ≤ rs.length
    · exact bounded k small
    have final := bounded rs.length (Nat.le_refl _)
    rw [List.take_length] at final
    rwa [List.take_of_length_le (show rs.length ≤ k by omega)]
  omega

theorem initial (v : Venue n) (i : Ledger.State n) (height : Nat) (rs : List (Request n)) :
    audit v i height rs = minimum v i (FarmCalls.initial i height) rs := by
  simp [audit,minimum,exposure,margin,FarmCalls.initial,FarmLedger.required,FarmLedger.liability,
    FarmLedger.gap,FarmLedger.unpaid,table,rows,FarmCustody.book,Cohorts.total,Cohorts.assets,
    Cohorts.fractions,Staking.Farm.share]

theorem every_prefix (v : Venue n) (i : Ledger.State n) (height : Nat) (rs : List (Request n)) :
    0 ≤ audit v i height rs ↔
      ∀ k, Covered v i (run v (FarmCalls.initial i height) (rs.take k)) := by
  have start : Traced v i (FarmCalls.initial i height) := ⟨_,.start height⟩
  rw [initial,minimum_iff start]
  exact forall_congr' fun k => (FarmMargin.covered_iff (traced v i height (rs.take k)).1).symm

theorem posted (c : Manager n) (height : Nat) (rs : List (Request n)) :
    0 ≤ audit c.venue c.origin height rs ↔ ∀ k, Ready c (replay c height (rs.take k)) := by
  have start : Traced c.venue c.origin (FarmCalls.initial c.origin height) := ⟨_,.start height⟩
  rw [initial,minimum_iff start]
  exact forall_congr' fun k => (FarmMargin.ready_iff c height (rs.take k)).symm

theorem shortfall (v : Venue n) (i : Ledger.State n) (height : Nat) (rs : List (Request n))
    (negative : audit v i height rs < 0) :
    ∃ k ≤ rs.length, let t := run v (FarmCalls.initial i height) (rs.take k)
      ¬ Covered v i t ∧ margin v i t = audit v i height rs := by
  have start : Traced v i (FarmCalls.initial i height) := ⟨_,.start height⟩
  obtain ⟨k,len,exactly⟩ := attained start rs
  rw [← initial] at exactly
  refine ⟨k,len,?_,exactly.symm⟩
  rw [FarmMargin.covered_iff (traced v i height (rs.take k)).1,← exactly]
  omega

end SoraSwap.FarmMonitor
