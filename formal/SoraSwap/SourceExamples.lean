/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceCertificate
import SoraSwap.N3xWriter
import SoraSwap.WriterAliases

/-! Specializations to actual path tables are generated at check time.
    All state, browser and signing witnesses in this file are synthetic. -/
namespace SoraSwap.SourceExamples
open AssetPath (Rule)
open AssetBindings (all)
open SourceCertificate (Checked Result)
open SourceAudit (fromModel)
open SourceReplay (requests replay)
open PostedHistory (posted batch)
open MultiSigner (ledger)
open SourceBudget (amount)
open SourceBatch (predict)

variable {entries : List AssetAccess.Entry} {table : List Rule}

section Deposit
open DlmmAuditExamples (accepted deposit policy history paidOnce)
open LiquidityPostedExamples (opening funded)
open WriterExample (model op word hub present alignment)
open WriterAliases (both)

def poolInput (entries : List AssetAccess.Entry) (table : List Rule) :=
  fromModel policy (model entries table) (fun _ => none)

def Deposit (entries : List AssetAccess.Entry) (table : List Rule) :=
  let env := poolInput entries table
  Result env opening history ∧ Result env opening both ∧
    predict env 0 accepted.val = some [op] ∧
    replay env opening [(0,accepted.val)] = some funded.ledger ∧
    posted opening history = posted opening both ∧ ledger opening history = ledger opening both

theorem depositChecked (proof : Checked entries table all) (hit : table.any present = true) :
    Deposit entries table := by
  have ready := proof (p := PermitFunding.people) policy word
    (fun _ => SwapContinuityExamples.before) (fun _ => hub) (fun _ => none) opening
  have first : Result (poolInput entries table) opening history :=
    ready history (alignment hit) rfl rfl rfl paidOnce (fun _ => rfl) history [] (List.append_nil _).symm
  have second : Result (poolInput entries table) opening both :=
    ready both (alignment hit) rfl rfl rfl (Bool.and_eq_true_iff.mp WriterAliases.checked).2
      (fun _ => rfl) both [] (List.append_nil _).symm
  have same : requests opening history = requests opening both := rfl
  obtain ⟨k,q,tag,price,_⟩ := first.perBatch (batch deposit)
    (show batch deposit ∈ [batch deposit] from List.mem_cons_self)
  change some (0,accepted.val) = some (k,q) at tag
  cases tag
  exact ⟨first,second,price,first.exact.exactState,SourceReplay.same first.exact second.exact same⟩
end Deposit

section Hub
open N3xAuditExamples (policy history projected ok)
open N3xIntentExamples (opening units paidLedger)
open N3xWriter (model word reviewed priced present)
open N3xContinuityExamples (hub)

def hubInput (entries : List AssetAccess.Entry) (table : List Rule) :=
  fromModel policy (model entries table) (fun _ => none)

def Hub (entries : List AssetAccess.Entry) (table : List Rule) :=
  let env := hubInput entries table
  let ks := N3xAuditResults.requests
  Result env opening history ∧
    replay env opening ks = some paidLedger ∧
    amount env 13 Ledger.issued ks = units 36 ∧
    amount env 13 Ledger.destroyed ks = units 36 ∧
    amount env 12 (Ledger.credit 2) ks = units 3

theorem hubChecked (proof : Checked entries table all) (hit : present table = true) :
    Hub entries table := by
  have hooks : (posted opening history).all
      (HookEvidence.check policy (fun _ => none)) = true := by rw [projected]; rfl
  have verified : Result (hubInput entries table) opening history :=
    proof policy word (fun _ => SwapContinuityExamples.before) hub.quote (fun _ => none)
      opening history (reviewed hit) rfl priced hooks ok (fun _ => rfl) history [] (List.append_nil _).symm
  have keys : requests opening history = N3xAuditResults.requests := by
    rw [requests,projected]; rfl
  have actual (coin : Ledger.Asset) (metric : Ledger.Action 3 → Nat) :
      amount (hubInput entries table) coin metric N3xAuditResults.requests =
        Accounting.sumFor coin metric ((posted opening history).flatMap PostedHistory.Batch.ops) := by
    rw [← keys]
    exact SourceBudget.computed verified.exact.exactBatches coin metric
  refine ⟨verified,?_,?_,?_,?_⟩
  · rw [← keys,verified.exact.exactState]; rfl
  all_goals rw [actual,projected]; rfl
end Hub

end SoraSwap.SourceExamples
