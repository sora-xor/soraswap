/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmSlot

/-! Resolve the three position checkpoint branches. Only a stored debt
may be read as nonzero. A fresh position can have no CarryDebt cell. -/
namespace SoraSwap.CodeFarmAccrue
open CodeFarmDecode (decode decoded expected Credit)
open CodeFarmSelect (Input select accrue)
open CodePolicy (Loaded)
open Staking.Farm (Index Position)
open FarmLedger.Updates (debtDelta netCredit rewardScale)
open FarmArithmetic (checkpoint signed carryShare)

variable {x : Loaded}

def input (i : Index) (total : Nat) (p : Position) (stored : Bool) : Input :=
  {method := .accrue, farm := ⟨0,0,i⟩, total, position := p, stored}

def run (file : CodeImage.File) (valid stored : Bool) (i : Index) (total : Nat)
    (p : Position) : Option (Index × Position) := do
  let .accrue c ← decode file (input i total p stored) | none
  let next := {p with debt := i.value}
  let delta := (i.value : Int) - p.debt
  match c with
  | .skip => return (i,next)
  | .simple =>
    let reward := p.stake * delta.toNat / rewardScale
    return (i,{next with accrued := p.accrued + reward})
  | .fractional converted sole =>
    let share ← CodeFarmCarry.run file i p.stake
    let accrued ← match converted with
      | none => some p.accrued
      | some present => do
        let debt := if present then p.carryDebt else 0
        let credit := (p.stake : Int) * delta + share - debt
        let reward ← CodeFarmSlot.checked file valid (credit.toNat / rewardScale)
        pure (p.accrued + reward)
    if sole then
      return ({i with remainder := 0,basis := 0},{next with accrued,carryDebt := 0})
    return (i,{next with accrued,carryDebt := share})

def present (p : Position) (b : Bool) := b || p.carryDebt != 0

theorem debt (p : Position) (b : Bool) :
    (if present p b then p.carryDebt else 0) = p.carryDebt := by
  by_cases h : p.carryDebt = 0 <;> simp [present,h]

def branch (i : Index) (total : Nat) (p : Position) (stored : Bool) : Credit :=
  if p.stake > 0 ∧ (i.remainder > 0 ∨ p.carryDebt > 0) then
    .fractional (if signed i p > 0 then some (present p stored) else none) (decide (p.stake = total))
  else if p.stake > 0 ∧ debtDelta i.value p.debt > 0 then .simple
  else .skip

theorem selected (h : CodeFarmImage.Checked x) (i : Index) (n : Nat) (p : Position) (b : Bool) :
    decode x.file (input i n p b) = some (.accrue (branch i n p b)) := by
  rw [decoded h]
  simp only [select,input,accrue,Input.carry,branch,present]
  by_cases z : p.stake = 0
  · simp [z,expected]
  have pos := Nat.pos_of_ne_zero z
  by_cases fr : i.remainder > 0 ∨ p.carryDebt > 0
  · simp [z,pos,fr,expected]
    rfl
  by_cases delta : debtDelta i.value p.debt > 0 <;> simp [z,pos,fr,delta,expected]

theorem exactCheckpoint (h : CodeFarmImage.Checked x) (i : Index) (n : Nat) (p : Position) (b : Bool) :
    run x.file true b i n p = some (checkpoint i n p) := by
  rw [run,selected h,branch,checkpoint]
  by_cases fr : p.stake > 0 ∧ (i.remainder > 0 ∨ p.carryDebt > 0)
  · simp only [ite_eq_left fr]
    by_cases earned : signed i p > 0 <;> by_cases sole : p.stake = n <;>
      simp only [earned,sole,ite_true,ite_false,decide_true,decide_false,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def,CodeFarmCarry.exactShare h,
        CodeFarmSlot.conversion h,debt] <;> first | rfl | (subst n; rfl)
  simp only [ite_eq_right fr]
  by_cases delta : p.stake > 0 ∧ debtDelta i.value p.debt > 0 <;>
    simp only [delta,ite_false] <;> rfl

theorem refusal (h : CodeFarmImage.Checked x) {i : Index} {n : Nat} {p : Position} (b : Bool)
    (fr : p.stake > 0 ∧ (i.remainder > 0 ∨ p.carryDebt > 0)) (earned : signed i p > 0) :
    run x.file false b i n p = none := by
  rw [run,selected h]
  simp [branch,fr,earned,CodeFarmCarry.exactShare h,CodeFarmSlot.conversion h]

end SoraSwap.CodeFarmAccrue
