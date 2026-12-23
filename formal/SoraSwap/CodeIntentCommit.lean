/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentPosting

/-! A deployment has distinct accounts. Validate permission before
invocation and commit a single row only after every payment succeeds. -/
namespace SoraSwap.CodeIntentCommit
open CodeIntentExecution (Proposal preview)
open CodeIntentSelect (Registry Consistent input base)
open CodeIntentPosting (post authorized)
open CodeIntentHistory (Local)
open CodePolicy (Loaded)
open Escrow (Config State write)
open EscrowExecution (Context Call Result)
open Ledger (Op)

variable {n : Nat}

def proposal (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) (op : Call n) := do
  guard (ctx.assetOps ∧ c.custody ≠ c.fees)
  let f ← input m c ctx s i op
  preview file f

def execute (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) (op : Call n) :=
  (proposal file m c ctx s i op).bind (post ctx.auth s i)

def commit (file : CodeImage.File) (m : Registry) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) (op : Call n) :=
  ((execute file m c ctx s i op).map Result.state).getD s

variable {x : Loaded} {m : Registry} {c : Config n} {ctx : Context n} {s : State n}
  {i : Nat} {op : Call n}

theorem proposed (ok : CodeIntentImage.Checked x) :
    proposal x.file m c ctx s i op =
      if ctx.assetOps ∧ c.custody ≠ c.fees then authorized m c ctx s i op else none := by
  unfold proposal authorized
  cases input m c ctx s i op <;> simp [guard,CodeIntentPlan.proposed ok] <;> split <;> rfl

theorem posted (ok : CodeIntentImage.Checked x) (reg : Consistent m c) (localBook : Local s) :
    execute x.file m c ctx s i op = EscrowExecution.Projection.execute .router c ctx s i op := by
  rw [execute,proposed ok,EscrowExecution.Projection.execute]
  simp only [reduceCtorEq,false_or]
  split
  · rename_i pass
    exact CodeIntentPosting.posted reg pass.2 localBook
  · rfl

theorem rejected (fail : proposal x.file m c ctx s i op = none ∨
    ∃ p, proposal x.file m c ctx s i op = some p ∧ Ledger.run ctx.auth s.ledger p.ops = none) :
    execute x.file m c ctx s i op = none ∧ commit x.file m c ctx s i op = s := by
  rcases fail with fail | ⟨p,h,fail⟩ <;> simp [commit,execute,post, *]

theorem failedLeg {p : Proposal n} {before after : List (Op n)} {a : Op n}
    {t : Ledger.State n} (seen : proposal x.file m c ctx s i op = some p)
    (order : p.ops = before ++ a :: after) (pre : Ledger.run ctx.auth s.ledger before = some t)
    (failed : Ledger.step ctx.auth t a = none) :
    execute x.file m c ctx s i op = none ∧ commit x.file m c ctx s i op = s := by
  refine rejected (.inr ⟨p,seen,?_⟩)
  rw [order,CodeIntentPosting.append,pre,Option.bind_some,Ledger.run,failed,Option.bind_none]

theorem applied {out : Result n} (paid : execute x.file m c ctx s i op = some out) :
    ctx.assetOps ∧ c.custody ≠ c.fees ∧ ∃ f p, input m c ctx s i op = some f ∧ f.subject = i ∧
      preview x.file f = some p ∧ proposal x.file m c ctx s i op = some p ∧
      Ledger.run ctx.auth s.ledger p.ops = some out.state.ledger ∧
      out.state = write s i p.row out.state.ledger ∧ out.receipt = p.row.result := by
  obtain ⟨p,proposed,ran⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨l,eff,rfl⟩ := Option.map_eq_some_iff.mp ran
  have read := proposed
  simp [proposal,guard,Option.bind_eq_some_iff] at read
  obtain ⟨⟨yes,distinct⟩,f,found,pre⟩ := read
  refine ⟨yes,distinct,f,p,found,?_,pre,proposed,eff,rfl,rfl⟩
  cases op <;> simp [input] at found <;> subst f <;> rfl

end SoraSwap.CodeIntentCommit
