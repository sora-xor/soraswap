/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowDeployment
import SoraSwap.EscrowExit

/-! A reachable open offer always has a funded escape for the maker.
This includes offers for which the taker is custody. The theorems
describe admissible next calls, without assuming eventual submission. -/
namespace SoraSwap.CodeEscrowRecovery
open CodeEscrowCommit (execute posted Local)
open CodeEscrowBatch (run)
open CodeEscrowHistory (Attempt)
open CodePolicy (Loaded)
open Escrow (State Config Offer)
open EscrowExecution (Context History)
open EscrowExecution.Projection (initial finish perform resolve accept move status)
open EscrowExit (payment)

variable {n : Nat} {x : Loaded} {c : Config n} {l : Ledger.State n}
  {s : State n} {xs : List (Attempt n)} {i opened code : Nat} {o : Offer n}

structure Reached (x : Loaded) (c : Config n) (l : Ledger.State n) (s : State n) : Prop where
  checked : CodeEscrowImage.Checked x
  backed : Ledger.Backed l
  calls : History .escrow c (initial l) s
  localBook : CodeEscrowHistory.Local s

theorem reached (ok : CodeEscrowImage.Checked x) (base : Ledger.Backed l) :
    Reached x c l (run x.file c (initial l) xs).1 := by
  rw [CodeEscrowBatch.history ok (CodeEscrowDeployment.fresh l)]
  exact ⟨ok,base,CodeEscrowHistory.history ..,
    CodeEscrowHistory.localRun (CodeEscrowDeployment.fresh l) c xs⟩

variable {maker keeper : Context n}

theorem exits (valid : Reached x c l s) (ctx : Context n) (i : Nat) :
    ((∃ out, execute x.file c ctx s i .cancel = some out) ↔
      ctx.assetOps ∧ ∃ o k, s.book i = some ⟨o,k,none⟩ ∧ o.owner = ctx.actor ∧
        ctx.auth s.ledger (payment c o) = true) ∧
    ((∃ out, execute x.file c ctx s i .refund = some out) ↔
      ctx.assetOps ∧ ∃ o k, s.book i = some ⟨o,k,none⟩ ∧
        0 < o.expiry ∧ o.expiry < ctx.slot ∧ ctx.auth s.ledger (payment c o) = true) := by
  simp only [posted valid.checked (CodeEscrowBatch.atKey valid.localBook i)]
  exact ⟨EscrowExit.cancel_iff valid.backed valid.calls,
    EscrowExit.refund_iff valid.backed valid.calls⟩

theorem custody_taker (valid : Reached x c l s) (found : s.book i = some ⟨o,opened,none⟩)
    (self : o.kind = .escrow c.custody code)
    (ops : maker.assetOps) (owner : o.owner = maker.actor)
    (grant : maker.auth s.ledger (payment c o)) :
    (∃ out, execute x.file c maker s i .cancel = some out) ∧
    ∀ ctx k, execute x.file c ctx s i (.accept k) = none ∧
      execute x.file c ctx s i .trigger = none := by
  refine ⟨(exits valid maker i).1.mpr ⟨ops,o,opened,found,owner,grant⟩,?_⟩
  intro ctx k
  have positive := (EscrowExit.available valid.backed valid.calls found).2.1
  cases e : ctx.eventCode <;>
    simp [posted valid.checked (CodeEscrowBatch.atKey valid.localBook i),
      EscrowExecution.Projection.execute,perform,resolve,accept,move,status,found,self,e,positive]

theorem race (valid : Reached x c l s) (found : s.book i = some ⟨o,opened,none⟩)
    (ops : maker.assetOps) (owner : o.owner = maker.actor)
    (other : keeper.assetOps) (positive : 0 < o.expiry) (past : o.expiry < keeper.slot)
    (cancel : maker.auth s.ledger (payment c o)) (refund : keeper.auth s.ledger (payment c o)) :
    ∃ ledger,
      let a := finish maker s i ⟨o,opened,none⟩ .cancelled ledger
      let b := finish keeper s i ⟨o,opened,none⟩ .refunded ledger
      execute x.file c maker s i .cancel = some a ∧ execute x.file c keeper s i .refund = some b ∧
      execute x.file c keeper a.state i .refund = none ∧ execute x.file c maker b.state i .cancel = none ∧
      ledger.balance o.asset o.owner = s.ledger.balance o.asset o.owner + o.amount ∧
      ledger.balance o.asset c.custody + o.amount = s.ledger.balance o.asset c.custody ∧
      ledger.supply = s.ledger.supply := by
  obtain ⟨w,a,b,left,right,balances⟩ := EscrowExit.race valid.backed valid.calls found
    ops owner other positive past cancel refund
  have atStart := CodeEscrowBatch.atKey valid.localBook i
  have atA := CodeEscrowBatch.atKey (CodeEscrowHistory.localStep valid.localBook a) i
  have atB := CodeEscrowBatch.atKey (CodeEscrowHistory.localStep valid.localBook b) i
  refine ⟨w,?_⟩
  simp only [posted valid.checked atStart,posted valid.checked atA,posted valid.checked atB]
  exact ⟨a,b,left,right,balances⟩

end SoraSwap.CodeEscrowRecovery
