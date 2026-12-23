/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentPartial
import SoraSwap.EscrowExit

/-! Registry availability, permissions and admission rules may change on
each attempt. Cancellation remains available under the maker's grant
even when every asset definition query would fail. -/
namespace SoraSwap.CodeIntentRecovery
open CodePolicy (Loaded)
open CodeIntentSelect (Registry)
open CodeIntentHistory (Local)
open CodeIntentPartial (Compatible refineCall)
open CodeIntentCommit (execute commit)
open Escrow (State Config Offer fee)
open EscrowExecution (Call Context Result History closing)
open EscrowExecution.Projection (initial)
open EscrowExit (payment)

variable {n : Nat} {x : Loaded} {c : Config n} {s t u : State n} {m : Registry}
  {ctx : Context n} {id : Nat} {op : Call n} {out : Result n} {l : Ledger.State n}

inductive Sequence (x : Loaded) (c : Config n) (s : State n) : State n → Prop where
  | start : Sequence x c s s
  | next {t : State n} (prior : Sequence x c s t) (market : Registry)
      (valid : Compatible market c) (caller : Context n) (i : Nat) (call : Call n) :
      Sequence x c s (commit x.file market c caller t i call)

theorem history (ok : CodeIntentImage.Checked x) (book : Local s)
    (calls : Sequence x c s t) : Local t ∧ History .router c s t := by
  induction calls with
  | start => exact ⟨book,.start⟩
  | @next prior _ market valid caller i call ih =>
    unfold commit
    cases paid : execute x.file market c caller prior i call with
    | none => exact ih
    | some result =>
      have h := (refineCall ok valid ih.1 paid).2
      have step := ih.2.next caller i call
      simp only [EscrowExecution.Projection.applyCall,h,Option.map_some,Option.getD_some] at step
      exact ⟨CodeIntentHistory.localStep ih.1 h,step⟩

theorem available (ok : CodeIntentImage.Checked x) (base : Ledger.Backed l)
    (calls : Sequence x c (initial l) s) (market : Registry) (ctx : Context n) (i : Nat) :
    (∃ result, execute x.file market c ctx s i .cancel = some result) ↔
      ctx.assetOps ∧ ∃ o k, s.book i = some ⟨o,k,none⟩ ∧ o.owner = ctx.actor ∧
        ctx.auth s.ledger (payment c o) = true := by
  obtain ⟨localBook,routed⟩ := history ok (CodeIntentDeployment.fresh l) calls
  rw [← EscrowExit.cancel_iff base routed]
  have equal : execute x.file market c ctx s i .cancel =
      EscrowExecution.Projection.execute .router c ctx s i .cancel := by
    rw [execute,CodeIntentCommit.proposed ok,EscrowExecution.Projection.execute]
    simp only [reduceCtorEq,false_or]
    split
    · rename_i pass
      exact CodeIntentPosting.atCall (by trivial) pass.2 localBook
    · rfl
  rw [equal]

theorem repayment (ok : CodeIntentImage.Checked x) (base : Ledger.Backed l)
    (calls : Sequence x c (initial l) s) {o : Offer n} {k : Nat}
    (found : s.book id = some ⟨o,k,none⟩) (permitted : ctx.assetOps)
    (maker : o.owner = ctx.actor) (grant : ctx.auth s.ledger (payment c o)) :
    let after := commit x.file m c ctx s id .cancel
    after.book id = some ⟨o,k,some ⟨ctx.actor,ctx.slot,.cancelled⟩⟩ ∧
    after.ledger.balance o.asset o.owner = s.ledger.balance o.asset o.owner + o.amount ∧
    after.ledger.balance o.asset c.custody + o.amount = s.ledger.balance o.asset c.custody ∧
    (∀ a, a ≠ o.asset → after.ledger.balance a = s.ledger.balance a) ∧
    after.ledger.supply = s.ledger.supply := by
  obtain ⟨result,paid⟩ := (available ok base calls m ctx id).mpr ⟨permitted,o,k,found,maker,grant⟩
  obtain ⟨localBook,routed⟩ := history ok (CodeIntentDeployment.fresh l) calls
  have diff := (EscrowExit.available base routed found).1
  obtain ⟨_,_,f,p,got,_,pre,_,ran,post,_⟩ := CodeIntentCommit.applied paid
  simp only [CodeIntentSelect.input,Option.some.injEq] at got
  subst f
  rw [CodeIntentPlan.proposed ok] at pre
  simp only [CodeIntentPlan.plan,CodeIntentSelect.base,CodeIntentPlan.cancel,found,
    Option.bind_some] at pre
  split at pre
  · rename_i pass
    cases pre
    simp only [CodeIntentExecution.closing] at ran
    rw [CodeIntentPosting.one _ _ _ _ _ _ (pass.2.2.imp_right Ne.symm)] at ran
    obtain ⟨all,other,supply,_⟩ := Escrow.transfer_exact (EscrowExecution.move_iff.mp ran)
    simp only [commit,paid,Option.map_some,Option.getD_some]
    rw [post]
    simp only [Escrow.write,CodeIntentExecution.closing,ite_true]
    exact ⟨trivial,by simpa [← maker,Ne.symm diff] using all o.owner,
      by simpa [← maker,diff] using all c.custody,other,supply⟩
  contradiction

theorem terminal (ok : CodeIntentImage.Checked x) (book : Local s)
    (valid : Compatible m c) (close : closing op)
    (paid : execute x.file m c ctx s id op = some out)
    (later : Sequence x c out.state t) {market : Registry} (next : Compatible market c)
    (other : Context n) (action : Call n) : execute x.file market c other t id action = none := by
  have success := (refineCall ok valid book paid).2
  obtain ⟨localBook,calls⟩ := history ok (CodeIntentHistory.localStep book success) later
  cases h : execute x.file market c other t id action with
  | none => rfl
  | some result =>
    have blocked := EscrowExecution.no_replay close success calls other action
    rw [(refineCall ok next localBook h).2] at blocked
    contradiction

end SoraSwap.CodeIntentRecovery
