/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmDecode

/-! Interpret the slot helper and its actual nested calls. The outer
option distinguishes a failed conversion or unrecognized frame from the
contract's explicit SlotRewind. Quantities use mantissas at scale 28. -/
namespace SoraSwap.CodeFarmSlot
open CodeFarmDecode (decode decoded expected)
open CodeFarmSelect (Input select advance)
open CodePolicy (Loaded)
open Staking.Farm (Farm)
open FarmLedger.Updates (period rewardScale)
open FarmArithmetic (slot)

variable {x : Loaded}

def checked (file : CodeImage.File) (valid : Bool) (value : Nat) : Option Nat := do
  let .checked true ← decode file {method := .checked,conversion := valid} | none
  return value

theorem conversion (h : CodeFarmImage.Checked x) (valid : Bool) (q : Nat) :
    checked x.file valid q = if valid then some q else none := by
  rw [checked,decoded h]
  cases valid <;> rfl

def input (f : Farm) (height rate total : Nat) : Input :=
  {method := .advance, farm := f, height, rate, total}

def run (file : CodeImage.File) (valid : Bool) (f : Farm) (height rate total : Nat) :
    Option (Option (Farm × Nat)) := do
  let .advance t ← decode file (input f height rate total) | none
  let next := {f with slot := height}
  match t with
  | .rewind => return none
  | .same => return some (f,0)
  | .idle => return some (next,0)
  | .emit cap active =>
    let raw ← checked file valid (rate * (height - f.slot))
    let q := if cap then f.budget else raw
    if !active then return some (next,q)
    let carry ← CodeFarmCarry.run file f.index total
    let scaled := q * rewardScale + carry
    let delta := scaled / total
    let j := Staking.Farm.Index.mk (f.index.value + delta) (scaled - delta * total) total
    return some (⟨height,f.budget - q,j⟩,q)

theorem selected (h : CodeFarmImage.Checked x) (f : Farm) (height rate total : Nat) :
    decode x.file (input f height rate total) =
      if height < f.slot then some (.advance .rewind)
      else if height = f.slot then some (.advance .same)
      else if total > 0 ∧ rate > 0 ∧ f.budget > 0 then
        let raw := rate * period height f.slot
        let q := if raw > f.budget then f.budget else raw
        some (.advance (.emit (decide (raw > f.budget)) (decide (q > 0))))
      else some (.advance .idle) := by
  rw [decoded h]
  simp only [input,select,advance,Input.raw,Input.amount]
  by_cases early : height < f.slot
  · simp [early,expected]
  simp only [early,ite_false]
  by_cases same : height = f.slot
  · simp [same,expected]
  simp only [same,ite_false]
  by_cases a : total = 0
  · simp [a,expected]
  by_cases b : rate = 0
  · simp [a,b,expected]
  by_cases c : f.budget = 0
  · simp [a,b,c,expected]
  simp [a,b,c,Nat.pos_of_ne_zero a,Nat.pos_of_ne_zero b,Nat.pos_of_ne_zero c,expected]

theorem exactSlot (h : CodeFarmImage.Checked x) (f : Farm) (height rate total : Nat) :
    run x.file true f height rate total = some (slot f height rate total) := by
  rw [run,selected h,slot]
  split
  · rfl
  split
  · rfl
  split
  · rename_i ready
    have elapsed : 0 < height - f.slot := by omega
    have pos := Nat.mul_pos ready.2.1 elapsed
    simp only [Option.bind_eq_bind,Option.bind_some,conversion h,ite_true,
      CodeFarmCarry.exactShare h,period]
    by_cases cap : rate * (height - f.slot) > f.budget
    · simp [cap,ready.2.2,FarmLedger.Updates.spend,FarmLedger.Updates.addIndex,
        FarmLedger.Updates.scaledAmount,FarmLedger.Updates.leftover]
    · simp [cap,pos,FarmLedger.Updates.spend,FarmLedger.Updates.addIndex,
        FarmLedger.Updates.scaledAmount,FarmLedger.Updates.leftover]
  rfl

theorem refusal (h : CodeFarmImage.Checked x) {f : Farm} {height rate total : Nat}
    (later : f.slot < height) (live : total > 0 ∧ rate > 0 ∧ f.budget > 0) :
    run x.file false f height rate total = none := by
  rw [run,selected h]
  simp [Nat.not_lt.mpr (Nat.le_of_lt later),Nat.ne_of_gt later,live,conversion h]

end SoraSwap.CodeFarmSlot
