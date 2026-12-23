/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginPortfolio
import SoraSwap.CodeMarginPersist

/-! Combine file-backed calls with multi-market accounting. Admission,
the storage update and the journal row all come from one invocation. -/
namespace SoraSwap.CodeMarginGlobal
open CodeMarginBook (Book)
open CodeMarginRegistry (Command next)
open CodeMarginRouting (Directory Coherent Stable target attempt)
open CodeMarginPortfolio (finish journal ops batch)
open CodeMarginMulti (run execute)
open CodePolicy (Loaded)

variable {n m k : Nat} {x : Loaded} {b : Book n m k} {d : Directory}
  {xs : List (Command n m k)}

theorem result (ok : CodeMarginImage.Checked x) :
    (run x.file d b xs).1 = finish d b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    rw [run,CodeMarginMulti.equivalent ok]
    exact ih

theorem verified (ok : CodeMarginImage.Checked x) :
    let t := (run x.file d b xs).1
    CodeMarginHistory.replay b.ledger (journal d b xs) = some t.ledger ∧
      t.ledger.supply = b.ledger.supply ∧ (Ledger.Backed b.ledger → Ledger.Backed t.ledger) ∧
      ∀ coin who, t.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) (ops d b xs) =
        b.ledger.balance coin who + Accounting.sumFor coin (Ledger.credit who) (ops d b xs) := by
  rw [result ok]
  obtain ⟨paid,supply,safe⟩ := CodeMarginPortfolio.exactRun d b xs
  exact ⟨paid,supply,safe,CodeMarginPortfolio.wallet d b xs⟩

theorem packet (ok : CodeMarginImage.Checked x) {r : CodeMarginRouting.Request n m k}
    {c : MarginExecution.Config n} (listed : b.markets (target b r) = some c) :
    (batch d b (.call r)).2 =
      CodeMarginCommit.posted x.file (CodeMarginMulti.flags d b r c) c
        (CodeMarginRouting.state b (target b r)) (attempt d b r c) := by
  rw [CodeMarginCommit.packets ok]
  simp [batch,listed]

theorem localPayment (ok : CodeMarginImage.Checked x) (h : Coherent b) (stable : Stable d b)
    {t : Book n m k} {r : CodeMarginRouting.Request n m k}
    (hit : execute x.file d b (.call r) = some t) :
    let i := target b r
    ∃ c, b.markets i = some c ∧
      CodeMarginHistory.execute c (b.localState i) (attempt d b r c) = some (t.localState i) ∧
      (∀ j, j ≠ i → t.localState j = {b.localState j with ledger := t.ledger}) ∧
      ∃ p : CodeMarginExecution.Proposal n,
        CodeMarginPersist.Recorded x.file (CodeMarginRouting.frame d b r c) p ∧
        (batch d b (.call r)).2 = p.ops ∧ Ledger.run r.auth b.ledger p.ops = some t.ledger := by
  obtain ⟨c,_,p,listed,seen,_,_,_⟩ := CodeMarginPersist.committed ok stable hit
  obtain ⟨res,raw,inspected,parsed,resolved,stored⟩ := seen
  have staged : CodeMarginRuntime.preview x.file (CodeMarginRouting.frame d b r c) = some p := by
    rw [CodeMarginRuntime.preview,inspected,Option.bind_some,parsed,Option.bind_some,resolved]
  have pass := hit
  rw [CodeMarginMulti.equivalent ok] at pass
  simp only [next,listed,Option.bind_eq_bind,Option.bind_some] at pass
  obtain ⟨u,ran,out⟩ := Option.bind_eq_some_iff.mp pass
  have done := CodeMarginProject.localStep h ran
  have stagedCall := CodeMarginCommit.effects (flags := CodeMarginMulti.flags d b r c) ok
    ((CodeMarginCommit.applied ok).trans ran)
  obtain ⟨grant,q,got,amount,admitted,_⟩ := stagedCall
  have allowed := (Bool.and_eq_true_iff.mp grant).1
  rw [CodeMarginCommit.proposal,ite_eq_left allowed] at got
  have same : q = p := Option.some.inj (got.symm.trans staged)
  subst q
  have ledger : (CodeMarginRegistry.save b r u).ledger = u.ledger := by
    unfold CodeMarginRegistry.save
    cases meth : r.method with
    | account => rfl
    | penalty z =>
      obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change
        (CodeMarginHistory.penalty (p := z) (by exact meth) ran).2
      rfl
  cases out
  refine ⟨c,listed,done,fun j diff => ?_,p,⟨res,raw,inspected,parsed,resolved,stored⟩,?_,?_⟩
  · rw [ledger]
    exact CodeMarginProject.foreign h ran diff
  · simp only [batch,listed,CodeMarginHistory.posted,ran,Option.isSome_some,ite_true]
    exact amount.symm
  · rw [ledger]
    exact admitted

end SoraSwap.CodeMarginGlobal
