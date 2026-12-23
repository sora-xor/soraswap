/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmAccrual

/-!
An operational projection of the two farm arithmetic helpers. Each Nat
quantity or decimal is its mantissa at scale 28. Integer indices have
scale zero. Keep the signed differences, branch conditions, division
and subtraction used by farm.ko. Assume representable intermediates,
faithful checked conversions and exact reads of the stored cells.
-/
namespace SoraSwap.FarmArithmetic
open Staking.Farm (Index Position Farm share accrue earned reset sync emission scale)
open FarmLedger (History Totals)
open FarmLedger.Updates
open Cohorts (total Book pending)

def carryShare (i : Index) (amount : Nat) : Nat :=
  if amount = 0 ∨ i.remainder = 0 then 0
  else i.remainder * amount / i.basis

def signed (i : Index) (p : Position) : Int :=
  let delta := debtDelta i.value p.debt
  let indexed := (p.stake : Int) * delta
  netCredit indexed (carryShare i p.stake) p.carryDebt

def checkpoint (i : Index) (n : Nat) (p : Position) : Index × Position :=
  let delta := debtDelta i.value p.debt
  let next := {p with debt := i.value}
  if p.stake > 0 ∧ (i.remainder > 0 ∨ p.carryDebt > 0) then
    let credit := signed i p
    let amount := if credit > 0 then p.accrued + credit.toNat / rewardScale else p.accrued
    if p.stake = n then
      ({i with remainder := 0, basis := 0},{next with accrued := amount, carryDebt := 0})
    else (i,{next with accrued := amount, carryDebt := carryShare i p.stake})
  else if p.stake > 0 ∧ delta > 0 then
    (i,{next with accrued := p.accrued + p.stake * delta.toNat / rewardScale})
  else (i,next)

def slot (f : Farm) (height rate n : Nat) : Option (Farm × Nat) :=
  if height < f.slot then none
  else if height = f.slot then some (f,0)
  else
    let advanced := {f with slot := height}
    if n > 0 ∧ rate > 0 ∧ f.budget > 0 then
      let raw := rate * period height f.slot
      let amount := if raw > f.budget then f.budget else raw
      if amount > 0 then
        let scaled := scaledAmount amount (carryShare f.index n)
        let delta := scaled / n
        let rem := leftover scaled delta n
        let j : Index := ⟨addIndex f.index.value delta,rem,n⟩
        some ({advanced with index := j, budget := spend f.budget amount}, amount)
      else some (advanced,0)
    else some (advanced,0)

variable {f : Farm} {q : Nat} {ps : Book} {a : Totals} {i : Index} {p : Position}

theorem carry (i : Index) (amount : Nat) : carryShare i amount = share i amount := by
  unfold carryShare
  split
  · rename_i zero
    rcases zero with rfl | h <;> simp_all [share]
  rfl

theorem divisor (h : History q f ps a) (amount : Nat)
    (branch : ¬ (amount = 0 ∨ f.index.remainder = 0)) : 0 < f.index.basis := by
  have valid := (FarmLedger.index_invariants h).1
  omega

theorem credit (ok : FarmAccrual.Current i p) :
    signed i p = (pending i p : Int) := by
  obtain ⟨debt,positive⟩ := ok
  unfold signed pending netCredit debtDelta
  rw [carry,Int.ofNat_sub positive,Int.natCast_add,Int.natCast_mul,Int.ofNat_sub debt]

theorem checkpoint_eq (ok : FarmAccrual.Current i p) (n : Nat) :
    checkpoint i n p = accrue i n p := by
  have exactCredit := credit ok
  have small : p.stake = 0 → p.carryDebt = 0 := by
    intro zero
    have bound := ok.2
    simp [zero,share] at bound
    exact bound
  have whole : (if signed i p > 0 then p.accrued + (signed i p).toNat / rewardScale
      else p.accrued) = p.accrued + earned i p := by
    rw [exactCredit]
    split
    · simp [earned,pending,scale,rewardScale]
    have none : pending i p = 0 := by omega
    change p.accrued = p.accrued + pending i p / scale
    simp [none]
  simp only [checkpoint,accrue,whole,carry,debtDelta]
  by_cases active : 0 < p.stake
  · by_cases fractional : 0 < i.remainder ∨ 0 < p.carryDebt
    · by_cases sole : p.stake = n
      · subst n
        simp [active,fractional,reset,share]
      simp [active,fractional,sole,reset]
    have rem : i.remainder = 0 := by omega
    have debt : p.carryDebt = 0 := by omega
    by_cases delta : p.debt < i.value
    · simp [active,rem,debt,delta,reset,share,earned,scale,rewardScale]
    have none : i.value - p.debt = 0 := by omega
    simp [active,rem,debt,delta,reset,share,earned,none]
  have zero : p.stake = 0 := by omega
  simp [zero,small zero,reset,earned,share]

theorem slot_eq (f : Farm) (height rate n : Nat) :
    slot f height rate n =
      if f.slot ≤ height then some (sync f height rate n 0,emission f height rate n) else none := by
  by_cases forward : f.slot ≤ height
  · have yes : ¬height < f.slot := by omega
    by_cases same : height = f.slot
    · subst height
      simp [slot,sync,emission,Staking.Farm.advance]
    by_cases active : n > 0 ∧ rate > 0 ∧ f.budget > 0
    · have hn := Nat.ne_of_gt active.1
      have amount : 0 < rate * (height - f.slot) := Nat.mul_pos active.2.1 (by omega)
      have positive : 0 < emission f height rate n := by
        simp only [emission,hn,ite_false]
        omega
      have cap : (if rate * period height f.slot > f.budget then f.budget else rate * period height f.slot) =
          emission f height rate n := by
        simp only [emission,hn,ite_false]
        split <;> unfold period at * <;> omega
      simp only [slot,scaledAmount,addIndex,leftover,rewardScale,yes,same,forward,
        active,true_and,ite_true,ite_false,cap,positive,sync,
        Staking.Farm.advance,Nat.ne_of_gt positive,scale,carry,Nat.add_zero,spend]
      rw [Nat.mod_eq_sub_mul_div,Nat.mul_comm n]
    have inactive : emission f height rate n = 0 := by
      have zero : n = 0 ∨ rate = 0 ∨ f.budget = 0 := by omega
      rcases zero with rfl | rfl | b
      · simp [emission]
      · simp [emission]
      simp [emission,b]
    simp [slot,forward,yes,same,active,sync,inactive,Staking.Farm.advance]
  simp [slot,forward,show height < f.slot by omega]

theorem synced {height : Nat} (h : History q f ps a) (rate : Nat) (forward : f.slot ≤ height)
    (mem : p ∈ ps) :
    let g := sync f height rate a.stake 0
    checkpoint g.index a.stake p = accrue g.index a.stake p ∧
      signed g.index p = (pending g.index p : Int) := by
  have next := History.advanceSlot h height rate 0 forward (Nat.dvd_zero _)
  have ok := FarmAccrual.reachable next p mem
  exact ⟨checkpoint_eq ok _,credit ok⟩

end SoraSwap.FarmArithmetic
