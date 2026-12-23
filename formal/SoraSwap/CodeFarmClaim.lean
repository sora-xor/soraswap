/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmResize

/-! At the claim continuation use the newly accrued balance. A missing
asset definition fails closed. An absent scale means a scale of 28. -/
namespace SoraSwap.CodeFarmClaim
open CodeFarmPayment (settle admitted)
open CodeFarmDecode (decode decoded expected)
open CodeFarmSelect (select)
open FarmCustody (Venue)
open FarmCalls (Request Site Snapshot)
open FarmProgram (Outcome)
open CodePolicy (Loaded)
open Staking.Farm (Farm Index Position)
open FarmArithmetic (checkpoint)

variable {n : Nat} {x : Loaded}

def tick (scale : Option Nat) : Nat := 10 ^ (28 - scale.getD 28)

structure Host where
  scale : Option Nat
  found : Bool := true
  emissionOK : Bool := true
  creditOK : Bool := true
  stored : String → Bool := fun _ => true

structure Accurate (g : Host) (v : Venue n) : Prop where
  found : g.found = true
  emission : g.emissionOK = true
  credit : g.creditOK = true
  range : g.scale.getD 28 ≤ 28
  aligned : tick g.scale = v.tick

def amount (scale : Option Nat) (p : Position) := p.accrued / tick scale * tick scale

def disburse (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (f : Farm) (key : String) (c : Site n) (j : Index) (p : Position) :
    Option (Outcome n) := do
  let definition := if g.found then some g.scale.isSome else none
  let .claim result ← decode file {method := .root .claim, qty := amount g.scale p, definition} | none
  match result with
  | none => none
  | some (_,false) => return .failed .noReward
  | some (explicit,true) =>
    let q := amount (if explicit then g.scale else none) p
    settle file v s ⟨.claim,r.caller,q,r.auth⟩ none fun _ =>
      let row := {p with accrued := p.accrued - q, claimed := p.claimed + q, debt := j.value}
      some {s with
        farm := {f with index := j}, positions := c.write key r.caller row,
        totals := {s.totals with distributed := s.totals.distributed + q}}

def harvest (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (f : Farm) (key : String) (c : Site n) : Option (Outcome n) := do
  let (j,p) ← CodeFarmAccrue.run file g.creditOK (g.stored key) f.index s.totals.stake c.position
  disburse file g v s r f key c j p

theorem absent (h : CodeFarmImage.Checked x) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (f : Farm) (key : String) (c : Site n) (lost : g.found = false) :
    harvest x.file g v s r f key c = none := by
  unfold harvest
  cases CodeFarmAccrue.run x.file g.creditOK (g.stored key) f.index s.totals.stake c.position with
  | none => rfl
  | some pair =>
    cases pair
    simp [disburse,decoded h,lost,select,expected]

theorem harvested (h : CodeFarmImage.Checked x) {g : Host} {v : Venue n} (a : Accurate g v)
    (s : Snapshot n) (r : Request n) (f : Farm) (key : String) (c : Site n) :
    harvest x.file g v s r f key c = some (FarmProgram.harvest v s r f key c) := by
  rw [harvest,a.credit,CodeFarmAccrue.exactCheckpoint h,FarmProgram.harvest]
  cases checkpoint f.index s.totals.stake c.position with
  | mk j p =>
    have scale : (if g.scale.isSome then g.scale else none) = g.scale := by cases g.scale <;> rfl
    simp only [Option.bind_eq_bind,Option.bind_some,disburse,a.found,ite_true,decoded h,select,
      Option.map_some,amount,a.aligned]
    by_cases zero : p.accrued / v.tick * v.tick = 0
    · simp [zero,expected]
    have pos := Nat.pos_of_ne_zero zero
    simp only [pos,decide_true,expected,Option.bind_some,scale,a.aligned,zero,ite_false]
    apply admitted h _ _ _ _ _ _ zero
    rfl

end SoraSwap.CodeFarmClaim
