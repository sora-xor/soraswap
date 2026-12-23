/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmGuards

/-! The share helper has no side effects. Decode the two return forms,
including the order of the multiply and divide and floor at scale 28. -/
namespace SoraSwap.CodeFarmCarry
open CodeFarmMachine (Cell Event Result)
open CodeFarmGuards (actual inspect)
open CodeFarmSelect (Input select)
open CodePolicy (Loaded)
open Staking.Farm (Index)
open FarmArithmetic (carryShare)

variable {x : Loaded}

def effect : Event → Bool
  | .call .. | .write .. | .payment .. | .convert .. => true
  | _ => false

def parse (i : Index) (q : Nat) (r : Result) : Option Nat := do
  guard (r.log.filter effect = [])
  let .returned [v] := r.final | none
  if v = .lit 10 then return 0
  guard (v = .mulDiv 0x10130 (.field (.lit 16)) (.unary 0x10142 .qty)
    (.unary 0x10142 (.field (.lit 17))) (.lit 13) (.raw 2))
  return i.remainder * q / i.basis

def input (i : Index) (q : Nat) : Input :=
  {method := .carry, qty := q, farm := ⟨0,0,i⟩}

def run (file : CodeImage.File) (i : Index) (q : Nat) :=
  (inspect file (input i q)).bind (parse i q)

theorem parsed (i : Index) (q : Nat) (b : Option Bool) :
    parse i q (CodeFarmSpec.carry b) =
      some (if b = some true then i.remainder * q / i.basis else 0) := by
  rcases b with _ | (_|_) <;> rfl

theorem inert (ok : CodeFarmImage.Checked x) (i : Index) (q : Nat) :
    ∃ r, inspect x.file (input i q) = some r ∧ r.log.filter effect = [] := by
  rw [actual ok,select]
  refine ⟨_,rfl,?_⟩
  have inertShare (b : Option Bool) : (CodeFarmSpec.carry b).log.filter effect = [] := by
    rcases b with _ | (_|_) <;> rfl
  exact inertShare _

theorem exactShare (ok : CodeFarmImage.Checked x) (i : Index) (q : Nat) :
    run x.file i q = some (carryShare i q) := by
  rw [run,actual ok]
  simp only [input,select,CodeFarmSpec.spec,Option.bind_some,parsed,carryShare]
  by_cases z : q = 0
  · simp [z]
  by_cases rem : i.remainder = 0
  · simp [z,rem]
  simp [z,rem,Nat.pos_of_ne_zero rem]

end SoraSwap.CodeFarmCarry
