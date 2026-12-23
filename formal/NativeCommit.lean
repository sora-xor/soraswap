/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBudget

/-!
Atomic transaction boundary for lists of linked handlers. The scheduler
keeps the actual error and successful instructions for each transaction.
No state from a failed transaction is handed to the next transaction.
-/
namespace SoraSwap.NativeProgram

open Iroha (Err AssetDefId)
open NativeDirect (Row)

structure Receipt where
  error : Option Err
  committed : List Call

def commit (w : Store) (cs : List Call) : Receipt × Store :=
  match run w cs with
  | .ok v => (⟨none,cs⟩,v)
  | .error e => (⟨some e,[]⟩,w)

def schedule (w : Store) : List (List Call) → List Receipt × Store
  | [] => ([],w)
  | cs :: more =>
    let out := commit w cs
    let tail := schedule out.2 more
    (out.1 :: tail.1,tail.2)

def committed (receipts : List Receipt) := receipts.flatMap Receipt.committed

variable {w u v : Store} {cs ts : List Call} {txs more : List (List Call)}
  {e : Err} {receipts : List Receipt}

theorem run_append (w : Store) (cs ts : List Call) :
    run w (cs ++ ts) = match run w cs with
      | .ok u => run u ts
      | .error e => .error e := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,run,run]
    cases perform w c with
    | ok x => exact ih x
    | error => rfl

theorem failed (w : Store) (cs : List Call) (e : Err) (out : Store) (xs : List Call) :
    commit w cs = (⟨some e,xs⟩,out) ↔ run w cs = .error e ∧ xs = [] ∧ out = w := by
  unfold commit
  cases run w cs <;> simp [eq_comm,and_assoc]

theorem rollback (earlier : run w cs = .ok u) {bad}
    (rejected : perform u bad = .error e) (ts : List Call) :
    commit w (cs ++ bad :: ts) = (⟨some e,[]⟩,w) := by
  apply (failed ..).mpr
  rw [run_append,earlier]
  change run u (bad :: ts) = _ ∧ _
  rw [run,rejected]
  exact ⟨rfl,rfl,rfl⟩

theorem first_error (fail : run w cs = .error e) :
    ∃ pre bad post u, cs = pre ++ bad :: post ∧ run w pre = .ok u ∧ perform u bad = .error e := by
  induction cs generalizing w with
  | nil => contradiction
  | cons c cs ih =>
    rw [run] at fail
    cases eq : perform w c with
    | error err =>
      rw [eq] at fail
      cases fail
      exact ⟨[],c,cs,w,rfl,rfl,eq⟩
    | ok u =>
      rw [eq] at fail
      obtain ⟨pre,bad,post,x,rfl,initial,here⟩ := ih fail
      exact ⟨c :: pre,bad,post,x,rfl,by rw [run,eq]; exact initial,here⟩

theorem retry (fail : run w cs = .error e) (more : List (List Call)) :
    schedule w (cs :: more) =
      (⟨some e,[]⟩ :: (schedule w more).1,(schedule w more).2) := by
  rw [schedule,(failed w cs e w []).mpr ⟨fail,rfl,rfl⟩]

theorem batch_append (w : Store) (txs more : List (List Call)) :
    schedule w (txs ++ more) =
      let first := schedule w txs
      let second := schedule first.2 more
      (first.1 ++ second.1,second.2) := by
  induction txs generalizing w with
  | nil => rfl
  | cons cs txs ih =>
    rw [List.cons_append,schedule,ih,schedule]
    rfl

/-- The receipts form one successful linked program, even if some
    transactions fail after several calls have already run. -/
theorem flatten (result : schedule w txs = (receipts,v)) :
    run w (committed receipts) = .ok v ∧ receipts.length = txs.length := by
  induction txs generalizing w receipts with
  | nil => cases result; exact ⟨rfl,rfl⟩
  | cons cs txs ih =>
    rw [schedule] at result
    cases outcome : run w cs with
    | error e =>
      have denied := (failed w cs e w []).mpr ⟨outcome,rfl,rfl⟩
      simp only [denied] at result
      cases rest : schedule w txs with
      | mk xs y =>
        rw [rest] at result
        cases result
        obtain ⟨valid,len⟩ := ih rest
        exact ⟨valid,congrArg Nat.succ len⟩
    | ok u =>
      have accepted : commit w cs = (⟨none,cs⟩,u) := by rw [commit,outcome]
      simp only [accepted] at result
      cases rest : schedule u txs with
      | mk xs y =>
        rw [rest] at result
        cases result
        obtain ⟨valid,len⟩ := ih rest
        refine ⟨?_,congrArg Nat.succ len⟩
        change run w (cs ++ committed xs) = _
        rw [run_append,outcome]
        exact valid

theorem scheduled (initial : w.consistent) (result : schedule w txs = (receipts,v)) :
    v.consistent ∧ ∃ rows, Executes w (committed receipts) rows v ∧
      ∀ d spec, w.numeric.ledger.spec d = some spec →
        (v.left d).map (· + mints d rows) = w.left d := by
  obtain ⟨rows,ok⟩ := project initial (flatten result).1
  exact ⟨ok.consistent initial,rows,ok,fun _ _ present => ok.budget present⟩

end SoraSwap.NativeProgram
