/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmPrecision

/-!
Bound rounding from the number of positive emissions, independently
of how many stake changes or claims take place between them. The first
emission has no inherited carry. Both the slot and total budget already
consumed are upper bounds on the number of such emissions.
-/
namespace SoraSwap.FarmWindow
open Staking.Farm Cohorts
open FarmLedger (Totals gap required fresh unpaid)
open FarmCalls (run initial traced Request)

def limit (f : Farm) (a : Totals) := min f.slot (a.funded - f.budget)

def allowance (f : Farm) (ps : Book) (a : Totals) :=
  (limit f a - 1) * (ps.length - 1)

structure Bound (f : Farm) (ps : Book) (a : Totals) : Prop where
  funded : f.budget ≤ a.funded
  zero : limit f a = 0 → f.index.remainder = 0
  assets : f.budget * scale + Cohorts.assets f.index ps ≤ a.funded * scale + allowance f ps a

variable {f : Farm} {ps : Book} {a : Totals} {quantum : Nat}

theorem Bound.gap (old : Bound f ps a) :
    allowance f ps a + FarmLedger.gap f.index ps ≤ limit f a * (ps.length - 1) := by
  have maxGap := (fraction_gap f.index ps).2
  unfold allowance FarmLedger.gap
  cases h : limit f a with
  | zero => simp [share,old.zero h]
  | succ k =>
    rw [Nat.succ_mul]
    simp only [Nat.succ_sub_one]
    omega

theorem advance_bound (h : FarmLedger.History quantum f ps a) (old : Bound f ps a)
    (next rate topUp : Nat) (forward : f.slot ≤ next) :
    Bound (sync f next rate a.stake topUp) ps {a with funded := a.funded + topUp} := by
  rw [show sync f next rate a.stake topUp = sync f next rate (total ps) topUp by
    rw [(FarmLedger.valid h).stake]]
  let t := sync f next rate (total ps) topUp
  let b := {a with funded := a.funded + topUp}
  let e := emission f next rate (total ps)
  obtain ⟨balance,_,_,_,inactive⟩ := budget f next rate (total ps) topUp forward
  change t.budget + e = f.budget + topUp at balance
  have funds := old.funded
  have post : b.funded = a.funded + topUp := rfl
  have slot : t.slot = next := rfl
  change Bound t ps b
  by_cases idle : e = 0
  · have index : t.index = f.index := by
      change advance f.index (total ps) e = _
      simp [advance,idle]
    have more : limit f a ≤ limit t b := by unfold limit; omega
    have le := Nat.mul_le_mul_right (ps.length - 1) (Nat.sub_le_sub_right more 1)
    have scaleEq := congrArg (· * scale) balance
    simp only [idle,Nat.add_zero,Nat.add_mul] at scaleEq
    refine ⟨by omega,fun no => by rw [index]; exact old.zero (by omega),?_⟩
    change t.budget * scale + assets t.index ps ≤ b.funded * scale + _
    rw [index,post,Nat.add_mul]
    have before := old.assets
    unfold allowance at before ⊢
    omega
  have later : f.slot < next := by
    have notSame : next ≠ f.slot := fun eq => idle (inactive (.inl eq)).1
    omega
  have increase : limit f a + 1 ≤ limit t b := by unfold limit; omega
  refine ⟨by omega, by intro no; omega, ?_⟩
  have step := FarmLedger.sync_bound f ps next rate topUp forward
  change required t ps ≤ required f ps + topUp * scale at step
  unfold required FarmLedger.liability at step
  have before := old.assets
  have gapLimit := old.gap
  have le := Nat.mul_le_mul_right (ps.length - 1)
    (show limit f a ≤ limit t b - 1 by omega)
  rw [post,Nat.add_mul]
  unfold allowance at before gapLimit ⊢
  omega

theorem bound (h : FarmLedger.History quantum f ps a) : Bound f ps a := by
  induction h with
  | start => constructor <;> simp [assets]
  | @register f ps a past ih =>
    refine ⟨ih.funded,ih.zero,?_⟩
    have old := ih.assets
    have le := Nat.mul_le_mul_left (limit f a - 1)
      (show ps.length - 1 ≤ (fresh f.index :: ps).length - 1 by simp)
    unfold fresh at le
    simp only [allowance,assets,List.map_cons,List.sum_cons,value,pending,fresh,share,
      Nat.zero_mul,Nat.mul_zero,Nat.zero_div,Nat.zero_add,Nat.sub_zero] at old ⊢
    omega
  | advanceSlot past next rate topUp forward _ ih => exact advance_bound past ih _ _ _ forward
  | @checkpoint f a l r p q past ih =>
    refine ⟨ih.funded,?_,?_⟩
    · intro empty
      have zero := ih.zero empty
      simp only [accrue]
      split <;> simp [zero]
    · have before := ih.assets
      have le := checkpoint_bound f.index a.stake p q l r
      simp only [FarmLedger.move,allowance,limit,List.length_append,List.length_cons] at before ⊢
      omega
  | pay l r p tick positive _ past ih =>
    refine ⟨ih.funded,ih.zero,?_⟩
    simpa only [claim_bound _ _ _ positive,allowance,limit,List.length_append,List.length_cons]
      using ih.assets

theorem rewards (h : FarmLedger.History quantum f ps a) :
    a.distributed + unpaid f.index ps + f.budget ≤
      a.funded + min a.resizes (allowance f ps a) / scale := by
  have first := FarmLedger.rewards h
  have value := (bound h).assets
  have whole := FarmLedger.whole f.index ps
  have exactPaid := (FarmLedger.valid h).distributions
  unfold scale at *
  omega

theorem payouts (h : FarmLedger.History quantum f ps a)
    (small : min a.resizes (allowance f ps a) < quantum * scale) :
    a.distributed ≤ a.funded := by
  have slack := (Nat.div_lt_iff_lt_mul (show 0 < scale by decide)).mpr small
  have owed := rewards h
  by_cases ok : a.distributed ≤ a.funded
  · exact ok
  obtain ⟨funded,paid⟩ := FarmLedger.aligned h
  have low := Nat.le_of_dvd (show 0 < a.distributed - a.funded by omega) (Nat.dvd_sub paid funded)
  omega

variable {n : Nat} {v : FarmCustody.Venue n} {i : Ledger.State n} {s : FarmCalls.Snapshot n}

def ceiling (s : FarmCalls.Snapshot n) :=
  min s.totals.resizes (allowance s.farm (FarmPrecision.table s.positions) s.totals)

theorem principal (past : FarmCalls.Traced v i s)
    (small : ceiling s < v.tick * scale) :
    i.balance v.principal v.treasury + total (FarmPrecision.table s.positions) ≤
      s.ledger.balance v.principal v.treasury := by
  obtain ⟨h,_⟩ := past
  by_cases same : v.principal = v.reward
  · have fund := payouts (FarmCustody.projection h) small
    have treasury := FarmCustody.treasury h v.principal
    have valid := FarmLedger.valid (FarmCustody.projection h)
    have flow := valid.custody
    have stake : s.totals.stake = total (FarmPrecision.table s.positions) := valid.stake
    simp [same] at treasury ⊢
    omega
  exact Nat.le_of_eq (FarmCustody.principal h same).symm

theorem covered (past : FarmCalls.Traced v i s) (small : ceiling s < scale) :
    FarmPrecision.Covered v i s := by
  apply FarmPrecision.of_funding past
  obtain ⟨h,_⟩ := past
  have owed := rewards (FarmCustody.projection h)
  change s.totals.distributed + unpaid s.farm.index (FarmPrecision.table s.positions) +
      s.farm.budget ≤ s.totals.funded + ceiling s / scale at owed
  simpa [Nat.div_eq_of_lt small] using owed

theorem reserve (v : FarmCustody.Venue n) (i : Ledger.State n) (height : Nat)
    (requests : List (Request n))
    (small : ceiling (run v (initial i height) requests) < scale) :
    FarmPrecision.Covered v i (run v (initial i height) requests) :=
  covered (traced v i height requests).1 small

/-- No request counter or rounding journal is needed. The slot is the
    recorded height, not a count measured from deployment. -/
theorem positions (past : FarmCalls.Traced v i s) {count height : Nat}
    (names : s.positions.length ≤ count)
    (window : s.farm.slot ≤ height ∨ s.totals.funded - s.farm.budget ≤ height)
    (small : (height - 1) * (count - 1) < scale) :
    FarmPrecision.Covered v i s := by
  apply covered past
  have width : limit s.farm s.totals - 1 ≤ height - 1 := by unfold limit; omega
  have length : (FarmPrecision.table s.positions).length - 1 ≤ count - 1 := by
    simp [FarmPrecision.table,FarmCustody.book,FarmCalls.rows]
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul width length)) small

theorem two_positions (past : FarmCalls.Traced v i s) (names : s.positions.length ≤ 2)
    (window : s.farm.slot ≤ 1000000000 ∨ s.totals.funded - s.farm.budget ≤ 1000000000) :
    FarmPrecision.Covered v i s :=
  positions past names window (by decide)

end SoraSwap.FarmWindow
