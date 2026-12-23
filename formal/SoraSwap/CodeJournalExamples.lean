/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeScoped
import SoraSwap.AssetAlignmentExamples
import SoraSwap.WriterExample

/-!
Exercise signed amounts and an audited seed_bin receipt. All accounts,
requests, credentials, prices and ledger states here are synthetic.
-/
namespace SoraSwap.CodeJournalExamples
open AssetBindings (all)
open CodePolicy (Loaded)
open AssetPath (Rule Site)
open AssetPermitExamples (resolve sale fund)
open AssetAlignmentExamples (cover issue)

def field (t : AssetIntent.Ticket) (s : Site) (i coin : Nat) (slot : String) :=
  (AssetBinding.bind all s).bind fun b => CodeReadback.read resolve t b i coin slot

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem reserve :
    field (fund "1").ticket (cover 0) 0 10 "amount" = some (.quantity (10^28)) ∧
    field (fund "1").ticket (cover 1) 0 10 "amount" = none ∧
    field (fund "1").ticket (cover 0) 0 10 "asset_definition" = some (.asset 10) ∧
    field (fund "1").ticket (cover 0) 0 10 "destination" = some (.account 1) ∧
    field (fund "invalid").ticket (cover 0) 0 10 "amount" = none := by
  decide +kernel

theorem issuance :
    field sale.ticket issue[0] 0 20 "asset_definition" = some (.asset 20) ∧
    field sale.ticket issue[0] 0 20 "amount" = none ∧
    field sale.ticket issue[1] 1 20 "amount" = some (.quantity (10 * 10^28)) ∧
    field sale.ticket issue[2] 2 20 "amount" = some (.quantity (10^28)) ∧
    field sale.ticket issue[2] 2 20 "destination" = some (.account 2) := by
  decide +kernel

open DlmmAuditExamples (policy history paidOnce)
open LiquidityPostedExamples (opening)
open WriterExample (row model present alignment)

def Deposit (files : List Loaded) (entries : List AssetAccess.Entry) (table : List Rule) :=
  CodeJournal.Located files policy (model entries table) (fun _ => none)
    opening history [] row []

theorem deposit {files : List Loaded} {entries : List AssetAccess.Entry} {table : List Rule}
    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
    (code : CodeOrigins.Result files entries hash dir)
    (abi : AssetABI.Complete entries AssetSignatures.all)
    (bindings : AssetBinding.Complete table AssetSignatures.all all)
    (inventory : AmountBindingCoverage.Checked table AssetSignatures.all all)
    (hit : table.any present = true) : Deposit files entries table :=
  CodeJournal.locate (m := model entries table) (ticks := fun _ => none)
    (s := opening) (xs := history) code rfl
    ⟨⟨abi,bindings,inventory,alignment hit,rfl,rfl⟩,paidOnce,fun _ => rfl,rfl⟩ rfl

end SoraSwap.CodeJournalExamples
