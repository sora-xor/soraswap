/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentBatch

/-! A registry need not be total. Registration needs its input definition
only. A successful fill needs both definitions. A refund needs neither.
Missing definitions veto attempts before any payment can take effect. -/
namespace SoraSwap.CodeIntentPartial
open CodePolicy (Loaded)
open CodeIntentSelect (Registry input tick base)
open CodeIntentPlan (plan create fill)
open CodeIntentPosting (Ready authorized)
open CodeIntentHistory (Attempt Local accepted)
open CodeIntentCommit (execute)
open CodeIntentBatch (run)
open CodeIntentDeployment (deploy Installed Maintained)
open Escrow (Config State)
open EscrowExecution (Call Context Result)

variable {n : Nat} {x : Loaded} {m : Registry} {c : Config n} {ctx : Context n}
  {s : State n} {i : Nat} {op : Call n} {out : Result n}

def Compatible (m : Registry) (c : Config n) :=
  ∀ a, (m a).isSome → tick m a = c.tick a

theorem required (valid : Compatible m c) {p : CodeIntentExecution.Proposal n}
    (seen : authorized m c ctx s i op = some p) : Ready m c s i op := by
  cases op with
  | openIntent a =>
    simp only [authorized,input,base,Option.bind_some,plan,create] at seen
    split at seen
    · rename_i allowed
      have found := allowed.2.2.2.2.2.2.2.2.1
      exact ⟨found,valid a found⟩
    contradiction
  | fill q =>
    intro r row
    simp only [authorized,input,base,Option.bind_some,plan,fill,row] at seen
    split at seen
    · rename_i allowed
      have first := allowed.2.2.2.2.1
      have second := allowed.2.2.2.2.2.2.1
      exact ⟨⟨first,valid _ first⟩,second,valid _ second⟩
    contradiction
  | _ => trivial

theorem refineCall (ok : CodeIntentImage.Checked x) (valid : Compatible m c) (localBook : Local s)
    (paid : execute x.file m c ctx s i op = some out) :
    Ready m c s i op ∧ EscrowExecution.Projection.execute .router c ctx s i op = some out := by
  rw [execute,CodeIntentCommit.proposed ok] at paid
  split at paid
  · rename_i pass
    obtain ⟨p,hit,_⟩ := Option.bind_eq_some_iff.mp paid
    have ready := required valid hit
    refine ⟨ready,?_⟩
    rw [EscrowExecution.Projection.execute,ite_eq_left ⟨pass.1,.inr pass.2⟩,
      ← CodeIntentPosting.atCall ready pass.2 localBook]
    exact paid
  contradiction

theorem replay (ok : CodeIntentImage.Checked x) (valid : Compatible m c) (localBook : Local s)
    (xs : List (Attempt n)) :
    let result := run x.file m c s xs
    let kept := accepted xs result.2
    result.2.length = xs.length ∧
    CodeIntentHistory.run c s kept = (result.1,List.replicate kept.length true) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases h : execute x.file m c a.ctx s a.id a.call with
    | none =>
      obtain ⟨len,next⟩ := ih localBook
      simp [run,h,accepted,len,next]
    | some out =>
      have refined := (refineCall ok valid localBook h).2
      obtain ⟨len,next⟩ := ih (CodeIntentHistory.localStep localBook refined)
      simp [run,h,accepted,CodeIntentHistory.run,refined,len,next,List.replicate_succ]

theorem installed {host : CodeIntentDeployment.Host n} {template : Config n}
    {vault treasury : Fin n} {l : Ledger.State n} {d : Installed n}
    (ok : CodeIntentImage.Checked x)
    (start : deploy x.file m host template ctx vault treasury l = some d)
    (valid : Compatible m d.config) (backed : Ledger.Backed l) (xs : List (Attempt n)) :
    let result := run x.file m d.config d.state xs
    let kept := accepted xs result.2
    result.2.length = xs.length ∧
    Maintained x.file m d.config vault treasury l kept result.1 (List.replicate kept.length true) := by
  have empty := (CodeIntentDeployment.started ok start).2.2.2.2.2
  have localBook : Local d.state := by intro i r h; simp [empty] at h
  obtain ⟨len,exactRun⟩ := replay ok valid localBook xs
  refine ⟨len,?_⟩
  have b := CodeIntentDeployment.batch ok start backed
    (accepted xs (run x.file m d.config d.state xs).2)
  rw [exactRun] at b
  exact b

end SoraSwap.CodeIntentPartial
