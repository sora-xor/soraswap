/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorRuntime

/-!
Public operator views on a canonical registry. Health is the stored
decimal in units of 10⁻²⁸, supplied separately from the threshold bit
in the execution model. Observations are query names, service indices
and returned values. A successful withdrawal retains the release slot.
-/
namespace SoraSwap.CodeOperatorRead
open CodeOperatorSelect (Frame base select recorded)
open CodeOperatorRuntime (inspect actual)
open CodeOperatorMachine (Cell Event)
open CodeOperatorDecode (writes packets parse)
open CodePolicy (Loaded)
open OperatorExecution (Context Service State Terms)
open OperatorExecution.Projection (delaySlots)

variable {n n' m : Nat} {x : Loaded}

def field (r : Service n) (health : Nat) : Nat → Option Nat
  | 16 => some r.terms.minimum
  | 15 => some r.funds.bonded
  | 20 => some health
  | 25 => some r.last
  | 9 => some r.funds.fees
  | 17 => some r.funds.jailed.toNat
  | 29 => some r.funds.pending
  | 31 => some r.funds.due
  | _ => none

def number (f : Frame n) (health : Nat) : Cell → Option Nat
  | .lit 1 | .lit 18 | .lit 23 => some 0
  | .lit 24 => some 1
  | .lit 37 => some 7200
  | .field (.key 34 (.lit 33)) => f.delay
  | .field (.key k (.encoded 3 .id)) => f.row.bind fun r => field r health k
  | _ => none

def query (file : CodeImage.File) (f : Frame n) (health : Nat) : Option (List Nat) := do
  let r ← inspect file f
  let .returned values := r.final | none
  values.mapM (number f health)

def state (row : Option (Service n)) (health : Nat) :=
  match row with
  | none => [0,0,0,0,0,0,0]
  | some r =>
    [1,r.terms.minimum,r.funds.bonded,health,r.last,r.funds.fees,r.funds.jailed.toNat]

def unbond (row : Option (Service n)) (delay : Option Nat) :=
  match row with
  | none => [0,0,delaySlots delay]
  | some r => [r.funds.pending,r.funds.due,delaySlots delay]

theorem fixed (ok : CodeOperatorImage.Checked x) (f : Frame n) (health : Nat) :
    query x.file {f with method := .main} health = some [1] := by
  rw [query,actual ok]
  rfl

theorem read (ok : CodeOperatorImage.Checked x) (f : Frame n) (health : Nat) :
    query x.file {f with method := .state} health = some (state f.row health) := by
  rw [query,actual ok]
  cases f
  rename_i row _ _
  cases row <;> rfl

theorem pending (ok : CodeOperatorImage.Checked x) (f : Frame n) (health : Nat) :
    query x.file {f with method := .unbond} health = some (unbond f.row f.delay) := by
  rw [query,actual ok]
  cases f
  rename_i delay row _ _
  cases row with
  | none => cases delay <;> rfl
  | some r =>
    cases prior : recorded r with
    | true => cases delay <;> simp only [select,Frame.previous,Option.any,prior] <;> rfl
    | false =>
      have zero : r.funds.pending = 0 ∧ r.funds.due = 0 := by
        simp [recorded] at prior
        exact prior
      cases delay <;>
        simp only [select,Frame.previous,Option.any,prior,unbond,zero.1,zero.2] <;> rfl

def lookup : Event → Bool
  | .lookup _ => true
  | _ => false

theorem inert (ok : CodeOperatorImage.Checked x) {f : Frame n}
    (view : f.method ∈ [.main,.state,.unbond]) :
    ∃ r, inspect x.file f = some r ∧ writes r.log = [] ∧ packets r.log = [] ∧
      parse r = none ∧ r.log.all lookup = true ∧
      ∃ values, r.final = .returned values ∧ values.length = f.method.width := by
  refine ⟨_,actual ok f,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at view
  rcases view with h | h | h <;> simp only [CodeOperatorDecode.decoded,select,h]
  · exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  · cases f.row.isSome <;> exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  · cases f.previous <;> cases f.delay.isSome <;> exact ⟨rfl,rfl,rfl,rfl,_,rfl,rfl⟩

inductive View (m : Nat) where
  | main
  | state (i : Fin m)
  | unbond (i : Fin m)
  deriving DecidableEq, Repr

def ask (file : CodeImage.File) (ctx : Context n) (s : State n m)
    (health : Fin m → Nat) : View m → Option (List Nat)
  | .main => query file (base ctx s.delay none .main) 0
  | .state i => query file (base ctx s.delay (s.book i) .state) (health i)
  | .unbond i => query file (base ctx s.delay (s.book i) .unbond) (health i)

def visible (s : State n m) (health : Fin m → Nat) : View m → List Nat
  | .main => [1]
  | .state i => state (s.book i) (health i)
  | .unbond i => unbond (s.book i) s.delay

theorem exactView (ok : CodeOperatorImage.Checked x) (ctx : Context n) (s : State n m)
    (health : Fin m → Nat) (v : View m) :
    ask x.file ctx s health v = some (visible s health v) := by
  cases v with
  | main => exact fixed ok (base ctx s.delay none .main) 0
  | state i => exact read ok (base ctx s.delay (s.book i) .state) (health i)
  | unbond i => exact pending ok (base ctx s.delay (s.book i) .unbond) (health i)

inductive Plan (m : Nat) where
  | stop
  | ask (v : View m) (next : List Nat → Plan m)

def collect (file : CodeImage.File) (ctx : Context n) (s : State n m) (health : Fin m → Nat) :
    Plan m → Option (List (View m × List Nat))
  | .stop => some []
  | .ask v next => do
    let row ← ask file ctx s health v
    return (v,row) :: (← collect file ctx s health (next row))

theorem adaptive (ok : CodeOperatorImage.Checked x) (ctx : Context n) (ctx' : Context n')
    {s : State n m} {t : State n' m} {a b : Fin m → Nat}
    (same : visible s a = visible t b) (plan : Plan m) :
    collect x.file ctx s a plan = collect x.file ctx' t b plan := by
  induction plan with
  | stop => rfl
  | ask v next ih => simp only [collect,exactView ok,same,ih]

/-- One query distinguishes any difference in the public projection. -/
theorem observations (ok : CodeOperatorImage.Checked x) (ctx : Context n) (ctx' : Context n')
    (s : State n m) (t : State n' m) (a b : Fin m → Nat) :
    (∀ plan, collect x.file ctx s a plan = collect x.file ctx' t b plan) ↔
      visible s a = visible t b := by
  refine ⟨fun all => ?_,fun same => adaptive ok ctx ctx' same⟩
  funext v
  have hit := all (.ask v fun _ => .stop)
  simpa [collect,exactView ok] using hit

/-- Replace every owner, vault, asset, ledger balance and supply. Only
the minimum of the original registration terms is retained. -/
def reassign (s : State n m) (l : Ledger.State n') (terms : Fin m → Terms n') : State n' m :=
  ⟨l,s.delay,fun i => (s.book i).map fun r =>
    ⟨{terms i with minimum := r.terms.minimum},r.funds,r.last⟩⟩

theorem identities (ok : CodeOperatorImage.Checked x) (ctx : Context n) (ctx' : Context n')
    (s : State n m) (health : Fin m → Nat) (l : Ledger.State n') (terms : Fin m → Terms n')
    (plan : Plan m) :
    collect x.file ctx s health plan =
      collect x.file ctx' (reassign s l terms) health plan := by
  apply adaptive ok ctx ctx' _ plan
  funext v
  cases v with
  | main => rfl
  | state i | unbond i =>
    simp only [visible,reassign]
    cases s.book i <;> rfl

end SoraSwap.CodeOperatorRead
