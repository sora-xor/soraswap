/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmQuestions
import SoraSwap.FarmProgram

/-! Per-frame host inputs. For a dependent read the surrounding schedule
first checks ownership or creates a row. Missing carry debt defaults to zero. -/
namespace SoraSwap.CodeFarmSelect
open CodeFarmMachine (Path Frame Accrual Advance)
open CodeFarmQuestions (Question)
open Staking.Farm (Farm Position Index)
open FarmLedger.Updates (debtDelta period)
open FarmArithmetic (signed)

structure Input where
  method : Frame
  qty : Nat := 0
  self : Bool := false
  owner : Option Bool := none
  stored : Bool := false
  conversion : Bool := true
  definition : Option Bool := none
  height : Nat := 0
  rate : Nat := 0
  total : Nat := 0
  farm : Farm := ⟨0,0,⟨0,0,0⟩⟩
  position : Position := ⟨0,0,0,0,0⟩

def Input.present (f : Input) :=
  match f.method with
  | .root .claim | .root .unstake | .accrue => true
  | _ => f.owner.isSome

def Input.raw (f : Input) := f.rate * period f.height f.farm.slot
def Input.amount (f : Input) := if f.raw > f.farm.budget then f.farm.budget else f.raw
def Input.carry (f : Input) := f.stored || f.position.carryDebt != 0

def evaluate (f : Input) : Question → Bool
  | .fixed => true
  | .bound => f.present
  | .stored => f.carry
  | .owner => f.owner.getD false
  | .positive | .payable => decide (f.qty > 0)
  | .enough => decide (f.position.stake ≥ f.qty)
  | .self => f.self
  | .found => f.definition.isSome
  | .explicit => f.definition.getD false
  | .valid => f.conversion
  | .zero => f.qty == 0
  | .noRem => f.farm.index.remainder == 0
  | .staked => decide (f.position.stake > 0)
  | .remainder => decide (f.farm.index.remainder > 0)
  | .owed => decide (f.position.carryDebt > 0)
  | .earned => decide (signed f.farm.index f.position > 0)
  | .sole => f.position.stake == f.total
  | .changed => decide (debtDelta f.farm.index.value f.position.debt > 0)
  | .forward => decide (f.height ≥ f.farm.slot)
  | .same => f.height == f.farm.slot
  | .active => decide (f.total > 0)
  | .running => decide (f.rate > 0)
  | .funded => decide (f.farm.budget > 0)
  | .cap => decide (f.raw > f.farm.budget)
  | .emitting => decide (f.amount > 0)

def advance (f : Input) : Advance :=
  if f.height < f.farm.slot then .rewind
  else if f.height = f.farm.slot then .same
  else if f.total = 0 then .empty
  else if f.rate = 0 then .idle
  else if f.farm.budget = 0 then .unfunded
  else .emit (decide (f.raw > f.farm.budget)) (decide (f.amount > 0))

def accrue (f : Input) : Accrual :=
  let p := f.position
  let i := f.farm.index
  if p.stake = 0 then .empty
  else if i.remainder > 0 ∨ p.carryDebt > 0 then
    .fractional (decide (i.remainder > 0)) (decide (signed i p > 0)) (decide (p.stake = f.total))
  else .simple (decide (debtDelta i.value p.debt > 0))

def select (f : Input) : Path :=
  match f.method with
  | .owner => .owner f.owner
  | .move => .move (if f.qty = 0 then none else some f.self)
  | .checked => .checked f.conversion
  | .carry => .carry (if f.qty = 0 then none else some (decide (f.farm.index.remainder > 0)))
  | .advance => .advance (advance f)
  | .accrue => .accrue f.carry (accrue f)
  | .root .mirror => .mirror f.owner.isSome
  | .root .debt => .debt (f.owner.map fun _ => f.carry)
  | .root .claim => .claim (f.definition.map fun e => (e,decide (f.qty > 0)))
  | .root .unstake => .unstake (if f.qty = 0 then none else some (decide (f.qty ≤ f.position.stake)))
  | .root .stake => .stake (if f.qty = 0 then none else some f.owner.isNone)
  | .root .fund => .fund (decide (0 < f.qty))
  | .root .config => .config
  | .root .state => .state
  | .root .main => .main
  | .root .initFarm => .initFarm
  | .root .sync => .sync

theorem frame (f : Input) : (select f).frame = f.method := by
  cases eq : f.method <;> try solve | simp [select,eq,Path.frame]
  rename_i a
  cases a <;> simp [select,eq,Path.frame]

end SoraSwap.CodeFarmSelect
