/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmPayment

/-! Resolve edits staged after the ownership and amount guards. Keep
accounting counters and payment history separate from storage writes. -/
namespace SoraSwap.CodeFarmResize
open CodeFarmPayment (settle admitted)
open FarmCustody (Venue put)
open FarmCalls (Request Site Snapshot)
open FarmProgram (Outcome)
open CodePolicy (Loaded)
open Staking.Farm (Farm)
open FarmArithmetic (checkpoint)
open FarmLedger.Updates

variable {n : Nat} {x : Loaded}

def fund (file : CodeImage.File) (v : Venue n) (s : Snapshot n) (r : Request n)
    (f : Farm) (q : Nat) : Option (Outcome n) :=
  if v.tick ∣ q then
    settle file v s ⟨.fund,r.caller,q,r.auth⟩ (some q) fun _ =>
      some {s with
        farm := {f with budget := f.budget + q},
        totals := {s.totals with funded := s.totals.funded + q},
        funds := put s.funds r.caller q}
  else some (.failed .denied)

theorem funded (h : CodeFarmImage.Checked x) (v : Venue n) (s : Snapshot n) (r : Request n)
    (f : Farm) (q : Nat) (pos : q ≠ 0) :
    fund x.file v s r f q = some (FarmProgram.collectFunds v s r f q) := by
  rw [fund,FarmProgram.collectFunds]
  split
  · apply admitted h _ _ _ _ _ _ pos
    rfl
  rfl

def resize (file : CodeImage.File) (valid stored deposit : Bool) (v : Venue n)
    (s : Snapshot n) (r : Request n) (f : Farm) (key : String) (q : Nat)
    (c : Site n) : Option (Outcome n) := do
  let (j,p) ← CodeFarmAccrue.run file valid stored f.index s.totals.stake c.position
  let kind := if deposit then FarmJournal.Method.stake else .unstake
  settle file v s ⟨kind,r.caller,q,r.auth⟩ none fun _ => do
    let stake := if deposit then p.stake + q else c.position.stake - q
    let carryDebt ← CodeFarmCarry.run file j stake
    let a := s.totals
    let totals := if deposit then
        {a with stake := a.stake + q, deposited := a.deposited + q, resizes := a.resizes + 1}
      else {a with stake := a.stake - q, returned := a.returned + q, resizes := a.resizes + 1}
    return {s with
      farm := {f with index := j},
      positions := c.write key r.caller {p with stake,carryDebt}, totals}

theorem deposited (h : CodeFarmImage.Checked x) (b : Bool) (v : Venue n)
    (s : Snapshot n) (r : Request n) (f : Farm) (key : String) (q : Nat) (c : Site n)
    (pos : q ≠ 0) :
    resize x.file true b true v s r f key q c = some (FarmProgram.deposit v s r f key q c) := by
  rw [resize,CodeFarmAccrue.exactCheckpoint h,FarmProgram.deposit]
  cases checkpoint f.index s.totals.stake c.position with
  | mk j p =>
    simp only [Option.bind_eq_bind,Option.bind_some,ite_true]
    apply admitted h _ _ _ _ _ _ pos
    rw [CodeFarmCarry.exactShare h]
    rfl

theorem withdrawn (h : CodeFarmImage.Checked x) (b : Bool) (v : Venue n)
    (s : Snapshot n) (r : Request n) (f : Farm) (key : String) (q : Nat) (c : Site n)
    (pos : q ≠ 0) (enough : q ≤ c.position.stake) :
    resize x.file true b false v s r f key q c = some (FarmProgram.withdraw v s r f key q c) := by
  rw [resize,CodeFarmAccrue.exactCheckpoint h,FarmProgram.withdraw]
  simp only [ite_eq_right (Nat.not_lt.mpr enough)]
  cases checkpoint f.index s.totals.stake c.position with
  | mk j p =>
    simp only [Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,ite_false]
    apply admitted h _ _ _ _ _ _ pos
    rw [CodeFarmCarry.exactShare h]
    rfl

end SoraSwap.CodeFarmResize
