/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchCertificate
import SoraSwap.SourceStatementExamples
import SoraSwap.AuctionPostedExamples
import SoraSwap.SourceExamples

/-! Synthetic histories specialized to the full generated route and ABI tables. -/
namespace SoraSwap.BranchExamples
open BranchCertificate (Checked)
open BranchHistory (Consistent replay)
open BranchPrivacy (report)
open BranchReceipt (Frames calculate)
open SiteCandidates (forget)
open PostedHistory (posted batch)
open AssetBindings (all)
open SourceReplay (requests)
open MultiSigner (ledger)
open SourceAudit (Reviewed fromModel)

variable {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

section Deposit
open DlmmAuditExamples (history policy deposit approval accepted)
open LiquidityPostedExamples (opening unit manager start funded)
open WriterExample (model op present)

def frames : Frames 3 := fun _ => some (.liquidity manager start)

theorem consistent : Consistent frames policy (posted opening history) := by
  have list : posted opening history = [batch deposit] := rfl
  have paid := DlmmAuditExamples.replay
  rw [list,PostedHistory.scan] at paid
  obtain ⟨after,yes,done⟩ := Option.bind_eq_some_iff.mp paid
  intro b hit
  rw [list,List.mem_singleton] at hit
  subst b
  exact ⟨(0,accepted.val),rfl,rfl,rfl,after,yes⟩

def Deposit (entries : List AssetAccess.Entry) (table : List AssetPath.Rule) :=
  let e := forget (SourceExamples.poolInput entries table)
  let k := (0,accepted.val)
  replay e frames opening [k] = some ([[op]],funded.ledger) ∧
    calculate e k none = none ∧
    calculate e k (some (.auction AuctionPostedExamples.manager AuctionPostedExamples.start)) = none ∧
    replay e frames opening [k,k] = none ∧
    SharedSafety.Protected history 0 ∧
    ∀ f, report e frames f 0 11 (6 * unit) [k] = some ⟨⟨6 * unit,0⟩,0⟩ ∧
      report e frames f 1 11 (4 * unit) [k] = some ⟨⟨0,6 * unit⟩,10 * unit⟩

theorem depositChecked (proof : Checked entries table all)
    (abi : AssetABI.Complete entries AssetSignatures.all)
    (bindings : AssetBinding.Complete table AssetSignatures.all all)
    (amounts : AmountBindingCoverage.Checked table AssetSignatures.all all)
    (hit : table.any present = true) : Deposit entries table := by
  have audit : Reviewed policy (model entries table) (fun _ => none) opening history :=
    ⟨⟨abi,bindings,amounts,WriterExample.alignment hit,rfl,rfl⟩,
      DlmmAuditExamples.paidOnce,fun _ => rfl,rfl⟩
  have good := proof.all _ _ _ _ _ frames rfl rfl rfl audit consistent DlmmKeyExamples.coherent
    DlmmKeyExamples.checked history [] (List.append_nil _).symm
  have restored := WriterBody.restored (req := accepted)
    (PostedHistory.lookup_iff.mp DlmmAuditExamples.picked) rfl
  let e := forget (SourceExamples.poolInput entries table)
  have read : WriterBody.restore e.users 0 accepted.val = some approval.ticket := restored
  let defaults : RequestBook.Ticket → SourceScope.Defaults 3 :=
    fun _ => ⟨SwapContinuityExamples.before,WriterExample.hub⟩
  have key : (0,accepted.val) ∈ requests opening history := List.mem_cons_self
  refine ⟨good.closing,?_,?_,?_,(good.signed _ key defaults).2,fun f => ?_⟩
  · dsimp only [calculate]
    rw [read]; rfl
  · dsimp only [calculate]
    rw [read]; rfl
  · simp [replay,BranchHistory.read]
  exact ⟨good.totals f 0 11,good.totals f 1 11⟩

end Deposit

section Intent
open EscrowAuditExamples (opening history projected invoke ops paid)
open EscrowWriter (model audit present)
open EscrowPostedExamples (unit)
open SourceStatementExamples (swaps hubs hooks safe)

def empty : Frames 3 := fun _ => none

theorem noFrames : Consistent empty audit (posted opening history) := by
  rw [projected]
  intro b hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · exact ⟨EscrowAuditResults.request .deposit,rfl,rfl⟩
  exact ⟨EscrowAuditResults.request .fill,rfl,rfl⟩

def Intent (entries : List AssetAccess.Entry) (table : List AssetPath.Rule) :=
  let e := forget (fromModel audit (model entries table) (fun _ => none))
  let ks := EscrowAuditResults.requests
  replay e empty opening ks = some ([ops .deposit,ops .fill],paid.ledger) ∧
    SharedSafety.Protected history 0 ∧
    ∀ f, report e empty f 0 10 (11 * unit) ks = some ⟨⟨11 * unit,11 * unit⟩,11 * unit⟩

theorem intentChecked (proof : Checked entries table all)
    (abi : AssetABI.Complete entries AssetSignatures.all)
    (bindings : AssetBinding.Complete table AssetSignatures.all all)
    (amounts : AmountBindingCoverage.Checked table AssetSignatures.all all)
    (hit : present table = true) : Intent entries table := by
  have reviewed : Reviewed audit (model entries table) (fun _ => none) opening history :=
    ⟨⟨abi,bindings,amounts,EscrowWriter.reviewed hit,swaps,hubs⟩,EscrowWriter.ok,fun _ => rfl,hooks⟩
  have good := proof.all _ _ _ _ _ empty rfl rfl rfl reviewed noFrames EscrowAuditExamples.coherent
    safe history [] (List.append_nil _).symm
  have key : EscrowAuditResults.request .fill ∈ requests opening history := by
    rw [requests,projected]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  let defaults : RequestBook.Ticket → SourceScope.Defaults 3 :=
    fun _ => ⟨SwapContinuityExamples.before,WriterExample.hub⟩
  exact ⟨good.closing,(good.signed _ key defaults).2,fun f => good.totals f 0 10⟩

end Intent
end SoraSwap.BranchExamples
