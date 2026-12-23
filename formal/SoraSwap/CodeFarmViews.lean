/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmCarry

/-!
Resolve the farm's five public reads from the returned symbolic cells.
The snapshot models synchronized CurrentSlot and LastAccrualSlot, and
the first matching row supplies a position's fields. A zero carry debt
may be stored explicitly or absent. The observable result includes
the PositionMissing error on a debt query for an unregistered name.
-/
namespace SoraSwap.CodeFarmViews
open CodeFarmBlocks (Action)
open CodeFarmMachine (Cell Event Result)
open CodeFarmSelect (Input select)
open CodeFarmGuards (inspect actual)
open CodeFarmCarry (effect)
open CodePolicy (Loaded)
open FarmCustody (Venue)
open FarmCalls (Snapshot)
open Staking.Farm (Position)

inductive Query where
  | main
  | config
  | state
  | mirror (key : String)
  | debt (key : String)
  deriving DecidableEq, Repr

def Query.action : Query → Action
  | .main => .main
  | .config => .config
  | .state => .state
  | .mirror _ => .mirror
  | .debt _ => .debt

theorem public_iff {files : List Loaded} {bundle : List AssetAccess.Entry}
    (ok : CodeFarmImage.Bundle files bundle) (a : Action) :
    ((bundle.filter fun e => e.name == CodeFarmBlocks.owner ++ "." ++ a.name).map
      fun e => (e.mutable,e.role)) = [(false,.anyone)] ↔
      ∃ q : Query, q.action = a := by
  have role := ok.roles a
  unfold CodeFarmImage.access at role
  rw [role]
  constructor
  · intro valid
    cases a <;> simp [Action.mask] at valid
    · exact ⟨.config,rfl⟩
    · exact ⟨.state,rfl⟩
    · exact ⟨.main,rfl⟩
    · exact ⟨.mirror "",rfl⟩
    · exact ⟨.debt "",rfl⟩
  · rintro ⟨q,rfl⟩
    cases q <;> rfl

inductive Value (n : Nat) where
  | integer (v : Nat)
  | quantity (v : Nat)
  | decimal (v : Nat)
  | asset (a : Ledger.Asset)
  | account (who : Fin n)
  deriving DecidableEq, Repr

inductive Answer (n : Nat) where
  | returned (values : List (Value n))
  | aborted (table code : Nat)
  deriving DecidableEq, Repr

variable {n : Nat} {x : Loaded}

def position (s : Snapshot n) (key : String) :=
  (FarmCalls.find key s.positions).map fun pair => pair.2.position

def selected (s : Snapshot n) : Query → Option Position
  | .mirror key | .debt key => position s key
  | _ => none

abbrev Stored := String → Bool

def input (s : Snapshot n) (stored : Stored) (q : Query) : Input :=
  let p := selected s q
  {method := .root q.action
   owner := p.map fun _ => true
   stored := match q with | .debt k => stored k | _ => false
   position := p.getD ⟨0,0,0,0,0⟩}

/-- Only farm_state invokes a helper. The filter also retains transfers,
state writes and conversions so the equality excludes all three. -/
def calls : Query → List Event
  | .state => [.call 1152 .carry [.field (.lit 15)]]
  | _ => []

theorem effects (s : Snapshot n) (stored : Stored) (q : Query) :
    (CodeFarmSpec.spec (select (input s stored q))).log.filter effect = calls q := by
  cases q with
  | main | state | config => rfl
  | mirror k =>
    simp only [input,Query.action,selected,select]
    cases position s k <;> rfl
  | debt k =>
    simp only [input,Query.action,selected,select,Input.carry]
    cases position s k with
    | none => rfl
    | some p =>
      cases stored k <;> by_cases zero : p.carryDebt = 0 <;> simp [zero] <;> rfl

theorem inert (ok : CodeFarmImage.Checked x) (s : Snapshot n) (stored : Stored) (q : Query) :
    ∃ r, inspect x.file (input s stored q) = some r ∧ r.log.filter effect = calls q ∧
      ∀ e ∈ r.log.filter effect, e = .call 1152 .carry [.field (.lit 15)] ∧
        ∃ child, inspect x.file (CodeFarmCarry.input s.farm.index s.totals.stake) = some child ∧
          child.log.filter effect = [] := by
  refine ⟨_,actual ok _,effects s stored q,?_⟩
  rw [effects]
  intro e hit
  cases q <;> try contradiction
  exact ⟨List.mem_singleton.mp hit,CodeFarmCarry.inert ok _ _⟩

def resolve (file : CodeImage.File) (v : Venue n) (s : Snapshot n) (p : Option Position) :
    Cell → Option (Value n)
  | .lit 8 => some (.quantity 0)
  | .lit 10 => some (.decimal 0)
  | .lit 19 => some (.integer 0)
  | .lit 39 => some (.integer 1)
  | .field (.lit 34) => some (.asset v.principal)
  | .field (.lit 26) => some (.asset v.reward)
  | .field (.lit 29) => some (.account v.treasury)
  | .field (.lit 35) => some (.quantity v.rate)
  | .field (.lit 36) | .field (.lit 37) => some (.integer s.farm.slot)
  | .field (.lit 3) => some (.integer s.farm.index.value)
  | .field (.lit 15) => some (.quantity s.totals.stake)
  | .field (.lit 38) => some (.quantity s.farm.budget)
  | .field (.lit 31) => some (.quantity s.totals.distributed)
  | .field (.key 1 (.encoded 0 .id)) => p.map fun a => .quantity a.stake
  | .field (.key 14 (.encoded 0 .id)) => p.map fun a => .quantity a.accrued
  | .field (.key 32 (.encoded 0 .id)) => p.map fun a => .quantity a.claimed
  | .field (.key 5 (.encoded 0 .id)) => p.map fun a => .integer a.debt
  | .field (.key 6 (.encoded 0 .id)) => p.map fun a => .decimal a.carryDebt
  | .out 1152 => (CodeFarmCarry.run file s.farm.index s.totals.stake).map .decimal
  | _ => none

def read (file : CodeImage.File) (v : Venue n) (s : Snapshot n) (stored : Stored) (q : Query) :
    Option (Answer n) := do
  let r ← inspect file (input s stored q)
  guard (r.log.filter effect = calls q)
  match r.final with
  | .aborted table code => return .aborted table code
  | .returned cells => return .returned (← cells.mapM (resolve file v s (selected s q)))

def answer (v : Venue n) (s : Snapshot n) : Query → Answer n
  | .main => .returned [.integer 1]
  | .config => .returned [.asset v.principal,.asset v.reward,.account v.treasury,.quantity v.rate]
  | .state => .returned [.integer s.farm.slot,.integer s.farm.slot,.integer s.farm.index.value,
      .decimal (FarmArithmetic.carryShare s.farm.index s.totals.stake)]
  | .mirror key =>
    let found := position s key
    let p := found.getD ⟨0,0,0,0,0⟩
    .returned [.integer (if found.isSome then 1 else 0),.quantity p.stake,.quantity p.accrued,
      .quantity p.claimed,.quantity s.totals.stake,.quantity s.farm.budget,
      .quantity s.totals.distributed,.quantity v.rate]
  | .debt key =>
    match position s key with
    | none => .aborted 21 1
    | some p => .returned [.integer p.debt,.decimal p.carryDebt]

theorem returned (ok : CodeFarmImage.Checked x) (v : Venue n) (s : Snapshot n)
    (stored : Stored) (q : Query) : read x.file v s stored q = some (answer v s q) := by
  simp only [read,actual ok,Option.bind_eq_bind,Option.bind_some,effects,guard,ite_true]
  cases q with
  | main | config => rfl
  | state =>
    have share : resolve x.file v s none (.out 1152) =
        some (.decimal (FarmArithmetic.carryShare s.farm.index s.totals.stake)) := by
      simp [resolve,CodeFarmCarry.exactShare ok]
    simp only [input,selected,select,Query.action,CodeFarmSpec.spec,CodeFarmSpec.global,
      List.mapM_cons,share]
    rfl
  | mirror k =>
    simp only [input,selected,select,Query.action,answer]
    cases position s k <;> rfl
  | debt k =>
    simp only [input,selected,select,Query.action,answer,Input.carry]
    cases position s k with
    | none => rfl
    | some p =>
      cases p with
      | mk _ _ carry _ _ => cases carry <;> cases stored k <;> rfl

end SoraSwap.CodeFarmViews
