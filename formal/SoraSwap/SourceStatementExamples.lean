/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceProtection
import SoraSwap.EscrowWriter

/-! A round trip with no net change remains visible to its maker. A
    bystander and the unused output asset see the same result as at open. -/
namespace SoraSwap.SourceStatementExamples
open EscrowAuditExamples (opening history projected coherent checked)
open EscrowPostedExamples (unit)
open EscrowWriter (audit model word reviewed present)
open EscrowAuditResults (request)
open SourceStatement (statement)
open SourceProtection (Protected)
open SourceReplay (requests)

set_option maxRecDepth 16384
set_option exponentiation.threshold 512
set_option maxHeartbeats 270000

theorem safe : SharedSafety.accept audit.users opening history (WriterAudit.permits audit) = true :=
  Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp checked).1,EscrowWriter.ok⟩

theorem swaps :
    audit.approvals.all (SwapIntent.review audit.network audit.users AssetSignatures.all
      audit.resolve (fun _ => SwapContinuityExamples.before)) = true :=
  rfl

theorem hubs :
    audit.approvals.all (N3xIntent.review audit.network audit.users AssetSignatures.all
      audit.resolve (fun _ => WriterExample.hub)) = true :=
  rfl

theorem hooks : (PostedHistory.posted opening history).all
    (HookEvidence.check audit (fun _ => none)) = true := by
  rw [projected]; rfl

theorem accepted {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    (proof : SourceProtection.Checked entries table AssetBindings.all)
    (paths : present table = true) :
    ∀ l r, history = l ++ r → ∀ f,
      Protected (SourcePrivate.isolate (SourceAudit.fromModel audit (model entries table)
        (fun _ => none)) f) opening history l :=
  proof (p := PermitFunding.people) audit word (fun _ => SwapContinuityExamples.before)
    (fun _ => WriterExample.hub) (fun _ => none) opening history (reviewed paths) swaps hubs
    hooks coherent safe (fun _ => rfl)

def Result (entries : List AssetAccess.Entry) (table : List AssetPath.Rule) :=
  ∀ f,
    let env := SourceAudit.fromModel audit (model entries table) (fun _ => none)
    let v := SourcePrivate.isolate env f
    let atOpen := statement v opening ([] : List (MultiSigner.Step PermitFunding.people 3))
    let closed := statement v opening history
    Protected v opening history history ∧
      SharedSafety.Protected history 0 ∧
      closed 0 10 = some ⟨⟨11 * unit,11 * unit⟩,11 * unit⟩ ∧
      closed 0 10 ≠ atOpen 0 10 ∧
      closed 2 10 = atOpen 2 10 ∧
      closed 0 20 = atOpen 0 20

theorem verified {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    (proof : SourceProtection.Checked entries table AssetBindings.all)
    (paths : present table = true) : Result entries table := by
  intro f env v atOpen closed
  have all := accepted proof paths
  have full : Protected v opening history history := all history [] (List.append_nil _).symm f
  have empty : Protected v opening history [] := all [] history (List.nil_append _).symm f
  have hit : request .fill ∈ requests opening history := by
    rw [requests,projected]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨full,full.secret hit,?_⟩
  have amounts (w : Fin 3) (a : Ledger.Asset) :=
    SourceStatement.postedSummary full.localReplay w a
  have start (w : Fin 3) (a : Ledger.Asset) :=
    SourceStatement.postedSummary empty.localReplay w a
  dsimp only [closed,atOpen]
  simp only [amounts,start,projected]
  exact ⟨rfl,fun h => absurd (congrArg (fun x => x.map (·.gross.paid)) h)
    (show some (11 * unit) ≠ some 0 from by decide +kernel),rfl,rfl⟩

end SoraSwap.SourceStatementExamples
