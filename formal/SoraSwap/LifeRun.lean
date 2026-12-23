/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeClock

/-! Replay all principal operations in transaction and then host order.
Registration adds a new incarnation. A monetary operation has to use
the token already present at that point. Retirement is outside this lane. -/
namespace SoraSwap.LifeRun
open StateRoot (Bytes Word)
open StateJournal (Image update)
open QuantityLifecycle (derive aid definition)

structure Context where
  network : Bytes
  header : Word
  deriving DecidableEq

inductive Change where
  | birth (ordinal : Nat)
  | payment (index : Nat) (token : Bytes)
  | missing
  deriving DecidableEq

structure Row where
  batch : Nat
  identity : Bytes
  host : Nat
  key : Bytes
  action : Change
  deriving DecidableEq

def issue (ctx : Context) (row : Row) (time : Nat) :=
  derive ctx.network (aid row.key) ctx.header.val row.identity time

def accept (ctx : Context) (db : Image) (row : Row) :=
  match row.action with
  | .birth time =>
    decide (ctx.network.length = 32 ∧ row.identity.length = 32 ∧ time + 1 < 256^8 ∧
      definition (aid row.key) = row.key ∧ db row.key = none)
  | .payment _ token => decide (db row.key = some token)
  | .missing => false

def apply (ctx : Context) (db : Image) (row : Row) : Image :=
  match row.action with
  | .birth time => update db row.key (some (issue ctx row time))
  | _ => db

def endState (ctx : Context) (db : Image) (rows : List Row) := rows.foldl (apply ctx) db

def run (ctx : Context) (db : Image) : List Row → Bool
  | [] => true
  | row :: more => accept ctx db row && run ctx (apply ctx db row) more

variable {ctx : Context} {db : Image} {rows left right : List Row} {row : Row}
  {k v : Bytes} {time j : Nat}

theorem append (ctx : Context) (db : Image) (l r : List Row) :
    run ctx db (l ++ r) = (run ctx db l && run ctx (endState ctx db l) r) := by
  induction l generalizing db with
  | nil => simp [run,endState]
  | cons a b ih => simp only [List.cons_append,run,ih,Bool.and_assoc,endState,List.foldl_cons]

theorem atStep (ok : run ctx db (left ++ row :: right) = true) :
    run ctx db left = true ∧ accept ctx (endState ctx db left) row = true ∧
      run ctx (apply ctx (endState ctx db left) row) right = true := by
  simpa only [append,run,Bool.and_eq_true] using ok

theorem kept (ok : run ctx db rows = true) (seen : db k = some v) :
    endState ctx db rows k = some v := by
  induction rows generalizing db with
  | nil => exact seen
  | cons x xs ih =>
    obtain ⟨pass,more⟩ := Bool.and_eq_true_iff.mp ok
    apply ih more
    cases h : x.action with
    | birth time =>
      have different : k ≠ x.key := by
        intro eq
        rw [eq] at seen
        simp [accept,h,seen] at pass
      simp [apply,h,update,different,seen]
    | _ => simpa [apply,h] using seen

theorem created (ok : run ctx db (left ++ row :: right) = true)
    (action : row.action = .birth time) :
    db row.key = none ∧ endState ctx db left row.key = none ∧
    endState ctx db (left ++ row :: right) row.key = some (issue ctx row time) := by
  obtain ⟨prior,atRow,more⟩ := atStep ok
  simp only [accept,action,decide_eq_true_eq] at atRow
  have fresh := atRow.2.2.2.2
  refine ⟨?_,fresh,?_⟩
  · cases first : db row.key with
    | none => rfl
    | some token => rw [kept prior first] at fresh; contradiction
  · rw [endState,List.foldl_append,List.foldl_cons]
    exact kept more (by simp [apply,action,update])

theorem paid (ok : run ctx db (left ++ row :: right) = true)
    (action : row.action = .payment j v) :
    endState ctx db left row.key = some v ∧
      endState ctx db (left ++ row :: right) row.key = some v := by
  obtain ⟨_,atRow,more⟩ := atStep ok
  simp only [accept,action,decide_eq_true_eq] at atRow
  refine ⟨atRow,?_⟩
  rw [endState,List.foldl_append,List.foldl_cons]
  exact kept more (by rw [apply,action]; exact atRow)

theorem origin (ok : run ctx db rows = true) (final : endState ctx db rows k = some v) :
    db k = some v ∨ ∃ l a t r, rows = l ++ a :: r ∧ a.key = k ∧ a.action = .birth t ∧
      db k = none ∧ issue ctx a t = v := by
  induction rows generalizing db with
  | nil => exact .inl final
  | cons x xs ih =>
    obtain ⟨active,later⟩ := Bool.and_eq_true_iff.mp ok
    by_cases birth : (∃ t, x.action = .birth t) ∧ x.key = k
    · obtain ⟨⟨t,action⟩,rfl⟩ := birth
      have born := created (left := []) (right := xs) (row := x) ok action
      exact .inr ⟨[],x,t,xs,rfl,rfl,action,born.1,Option.some.inj (born.2.2.symm.trans final)⟩
    have same : apply ctx db x k = db k := by
      cases act : x.action with
      | birth u =>
        have no : k ≠ x.key := fun eq => birth ⟨⟨u,act⟩,eq.symm⟩
        simp [apply,act,update,no]
      | _ => simp [apply,act]
    rcases ih later final with old | ⟨l,a,t,r,pair,key,action,fresh,issued⟩
    · exact .inl (same.symm.trans old)
    · exact .inr ⟨x::l,a,t,r,by rw [pair]; rfl,key,action,same.symm.trans fresh,issued⟩

end SoraSwap.LifeRun
