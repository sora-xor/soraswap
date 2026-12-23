/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteControl

/-!
Exact outcomes of the administration programs over decoded inputs.
The host admission bit is an explicit premise. JSON and the child return
are opaque. The only JSON field interpreted by this router is the name.
-/
namespace SoraSwap.CodeRouteControl
open CodeImage (File)

structure Inputs (α : Type) where
  actor : Nat
  owner : Nat
  guardian : Nat
  admin : Bool
  pause : Int
  permission : α
  name : α → Option String
  enabled : Bool
  pool : Nat
  account : Nat → Option Nat
  direct : Nat
  via : Nat

inductive Action (α : Type) where
  | pause (value : Int)
  | lookup (pool : Nat)
  | change (grant : Bool) (recipient : Nat) (permission : α)
  deriving DecidableEq, Repr

inductive Result (α : Type) where
  | denied
  | abort (code : Nat)
  | unavailable (pool : Nat)
  | done (actions : List (Action α))
  | quantity (amount : Nat)
  deriving DecidableEq, Repr

variable {α : Type} {f : File}

def test (e : Inputs α) : Test → Bool
  | .owner => e.actor == e.owner
  | .guardian => e.actor == e.guardian
  | .zero => e.pause == 0
  | .one => e.pause == 1
  | .present => (e.name e.permission).isSome
  | .permission => e.name e.permission == some "CanTransferAsset"
  | .enabled => e.enabled
  | .best => e.via ≤ e.direct

def Result.prepend (a : Action α) : Result α → Result α
  | .done xs => .done (a::xs)
  | r => r

def execute (e : Inputs α) (gate : Result α) (account : Option Nat) : Program → Result α
  | .abort code => .abort code
  | .unit => .done []
  | .returned i => .quantity (if i = 0 then e.direct else e.via)
  | .branch t yes no =>
    if test e t then execute e gate account yes else execute e gate account no
  | .ownerCall _ rest =>
    match gate with
    | .done [] => execute e gate account rest
    | other => other
  | .grantee _ rest =>
    match e.account e.pool with
    | none => .unavailable e.pool
    | some id => (execute e gate (some id) rest).prepend (.lookup e.pool)
  | .permission _ grant rest =>
    match account with
    | none => .unavailable e.pool
    | some id => (execute e gate account rest).prepend (.change grant id e.permission)
  | .pause _ rest => (execute e gate account rest).prepend (.pause e.pause)

def run (file : File) (e : Inputs α) (root : CodeQuoteIR.Shape) : Option (Result α) := do
  let body ← extract file root
  if root = best then return execute e .denied none body
  if !e.admin then return .denied
  let gate ← extract file owner
  return execute e (execute e .denied none gate) none body

def pauseResult (e : Inputs α) : Result α :=
  if !e.admin then .denied
  else if e.pause = 0 then
    if e.actor = e.owner then .done [.pause 0] else .abort 10
  else if e.pause = 1 then
    if e.actor = e.owner ∨ e.actor = e.guardian then .done [.pause 1] else .abort 11
  else .abort 13

def permissionResult (e : Inputs α) : Result α :=
  if !e.admin then .denied
  else if e.actor ≠ e.owner then .abort 10
  else if e.name e.permission ≠ some "CanTransferAsset" then .abort 16
  else match e.account e.pool with
    | none => .unavailable e.pool
    | some id => .done [.lookup e.pool,.change e.enabled id e.permission]

theorem Verified.bestQuote (ok : Verified f) (e : Inputs α) :
    run f e best = some (.quantity (max e.direct e.via)) := by
  rw [run,ok.compare]
  by_cases h : e.via ≤ e.direct
  · simp [select,execute,test,h,Nat.max_eq_left h]
  · simp [select,execute,test,h,Nat.max_eq_right (Nat.le_of_not_le h)]

theorem Verified.set (ok : Verified f) (e : Inputs α) :
    run f e toggle = some (pauseResult e) := by
  rw [run,ok.setPaused]
  have diff : toggle ≠ best := by decide
  simp only [Option.bind_eq_bind,Option.bind_some,diff,ite_false,ok.checkOwner]
  cases admin : e.admin
  · simp [pauseResult,admin]
  by_cases z : e.pause = 0
  · by_cases actor : e.actor = e.owner <;>
      simp [pauseResult,admin,pause,execute,test,assertOwner,z,actor,Result.prepend]
  by_cases o : e.pause = 1
  · by_cases actor : e.actor = e.owner <;> by_cases g : e.actor = e.guardian <;>
      simp [pauseResult,admin,pause,execute,test,assertOwner,o,actor,g,Result.prepend]
  simp [pauseResult,admin,pause,execute,test,z,o]

theorem Verified.authorize (ok : Verified f) (e : Inputs α) :
    run f e nested = some (permissionResult e) := by
  rw [run,ok.permissionCall]
  have diff : nested ≠ best := by decide
  simp only [Option.bind_eq_bind,Option.bind_some,diff,ite_false,ok.checkOwner]
  cases admin : e.admin
  · simp [permissionResult,admin]
  by_cases own : e.actor = e.owner
  · cases name : e.name e.permission with
    | none => simp [permissionResult,admin,permission,execute,test,assertOwner,own,name]
    | some k =>
      by_cases valid : k = "CanTransferAsset"
      · cases acct : e.account e.pool <;> cases flag : e.enabled <;>
          simp [permissionResult,admin,permission,execute,test,assertOwner,own,name,valid,acct,flag,
            Result.prepend]
      simp [permissionResult,admin,permission,execute,test,assertOwner,own,name,valid]
  simp [permissionResult,admin,permission,execute,test,assertOwner,own]

theorem Verified.pause_iff (ok : Verified f) (e : Inputs α) (actions : List (Action α)) :
    run f e toggle = some (.done actions) ↔ e.admin = true ∧
      ((e.pause = 0 ∧ e.actor = e.owner) ∨
       (e.pause = 1 ∧ (e.actor = e.owner ∨ e.actor = e.guardian))) ∧
      actions = [.pause e.pause] := by
  rw [ok.set]
  simp only [pauseResult]
  repeat' split
  all_goals simp_all <;> grind

theorem Verified.change_iff (ok : Verified f) (e : Inputs α) (actions : List (Action α)) :
    run f e nested = some (.done actions) ↔ e.admin = true ∧ e.actor = e.owner ∧
      e.name e.permission = some "CanTransferAsset" ∧
      ∃ id, e.account e.pool = some id ∧
        actions = [.lookup e.pool,.change e.enabled id e.permission] := by
  rw [ok.authorize]
  simp only [permissionResult]
  repeat' split
  all_goals simp_all <;> grind

end SoraSwap.CodeRouteControl
