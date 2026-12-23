/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.HookEvidence
import SoraSwap.TwammPostedExamples

/-! Reprice a complete paid tick and reject reuse of the later cursor. -/
namespace SoraSwap.HookEvidenceExamples
open TwammPostedExamples (manager policy tick swap funded traded history steps picked refused rollback)
open PostedHistory (batch posted lookup_iff)
open SourceBatch (Tick tickPlan)
open HookEvidence (check)
open SignerTimeline (Population)

def capture (state : TwammIndexed.State manager) (_ : AssetIntent.Ticket) : Option (Tick 3) :=
  some ⟨manager,state⟩

theorem quoted :
    check policy (capture funded) (batch swap) = true ∧
    tickPlan (capture funded) tick.approval.ticket = some swap.inv.ops ∧
    swap.inv.ops.length = 4 := by
  have ok : check policy (capture funded) (batch swap) = true :=
    HookEvidence.checked steps.1 (fun _ _ _ => rfl)
  exact ⟨ok,HookEvidence.predicted ok (lookup_iff.mp picked.2.1) rfl,rfl⟩

theorem rejected :
    check policy (fun _ => none) (batch swap) = false ∧
    tickPlan (fun _ => none) tick.approval.ticket = (none : Option (List (Ledger.Op 3))) ∧
    check policy (capture traded) (batch swap) = false := by
  have root : (batch swap).name = AmountRoute.root := rfl
  simp only [check,root,ite_true,picked.2.1,Option.any_some,Option.any_none,capture,refused.1,
    Option.isSome_none,tickPlan,Option.bind_eq_bind,Option.bind_none]
  exact ⟨True.intro,True.intro,True.intro⟩

theorem historyCheck (p : Population) :
    (posted TwammPostedExamples.start.ledger (history p)).all (check policy (capture funded)) = true ∧
    (posted TwammPostedExamples.start.ledger (history p)).all (check policy (capture traded)) = false := by
  rw [(rollback p).2.2.2.2]
  simp only [List.all_cons,quoted.1,rejected.2.2,Bool.false_and,Bool.true_and]
  exact ⟨rfl,rfl⟩

end SoraSwap.HookEvidenceExamples
