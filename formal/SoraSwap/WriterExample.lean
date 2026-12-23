/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterCertified
import SoraSwap.DlmmKeyExamples
import SoraSwap.DlmmAuditExamples
import SoraSwap.AssetBindings
import SoraSwap.AssetRoutes
import SoraSwap.N3xIntentExamples

/-! Instantiate a signed journal receipt at the actual quote transfer
    inside seed_bin. The source checker supplies all public rules. -/
namespace SoraSwap.WriterExample
open DlmmAuditExamples
open LiquidityPostedExamples (opening unit)
open AssetBindings (all)
open AssetPath (Site Rule)
open WriterAmounts (Explains)
open MultiSigner (Row journal)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option exponentiation.threshold 512

def site (leg : Nat) : Site :=
  ⟨["dlmm.dlmm_pool.move_asset_if_needed#" ++ toString leg,
    "dlmm.dlmm_pool.transfer_pair#0","dlmm.dlmm_pool.add_position_liquidity_impl#0",
    "dlmm.dlmm_pool.seed_bin"],0,.transfer⟩

def op : Ledger.Op 3 := ⟨11,.transfer 0 1 (6 * unit)⟩
def row : Row 3 := ⟨some (0,accepted),deposit.inv.entry,op⟩
def hub : N3xIntent.Snapshot 3 :=
  ⟨N3xIntentExamples.cfg,N3xIntentExamples.ctx,N3xExecution.Projection.emptyBook⟩

def word (_ : AssetIntent.Ticket) := [site 1]

def model (entries : List AssetAccess.Entry) (table : List Rule) : WriterAmounts.Model 3 :=
  ⟨entries,table,all,word,fun _ => SwapContinuityExamples.before,fun _ => hub⟩

def present (r : Rule) :=
  decide (r.entry.name = approval.ticket.signature.root) &&
    AssetPath.accepts id r.entry.name r.body (word approval.ticket)

theorem amount :
    WriterAmounts.quantity policy.users 0 accepted "quote_amount" = some (6 * unit) ∧
    WriterAmounts.quantity policy.users 0 accepted "base_amount" = some 0 := by
  simp only [WriterAmounts.quantity,released.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl⟩

private def direct (i : Nat) (src : AssetPrincipal.Source) :=
  match src with
  | .signer => some (AssetOperands.Operand.account (0 : Fin 3))
  | other => AssetPrincipal.read policy.resolve approval.ticket i other

theorem aligned :
    AssetAlignment.align all policy.resolve approval.ticket [site 1] [op] = true ∧
    AssetAlignment.align all policy.resolve approval.ticket [site 0] [op] = false ∧
    AssetAlignment.align all policy.resolve approval.ticket [site 1]
      [⟨11,.transfer 0 1 (5 * unit)⟩] = false := by
  obtain ⟨_,_,_,_,old⟩ := PostedHistory.lookup_iff.mp picked
  have who : (approval.ticket.fields "authority").bind policy.resolve.account = some 0 := by
    rw [old.valid.authority]
    rfl
  have signer (i : Nat) : AssetPrincipal.read policy.resolve approval.ticket i =
      direct i := by
    funext src
    cases src <;> try rfl
    simp only [direct,AssetPrincipal.read,who,Option.map_some]
  simp only [AssetAlignment.align,AssetAlignment.alignFrom,AssetOperands.check,
    AssetOperands.accountCheck,AssetPrincipal.check,signer,who]
  decide +kernel

def Witness (entries : List AssetAccess.Entry) (table : List Rule) :=
  journal opening history = [row] ∧
  Explains policy (model entries table) opening history [] row [] ∧
  WriterAmounts.quantity policy.users 0 accepted "quote_amount" = some (LedgerScale.amount row.op.action)

private theorem singleton {n : Nat} {d : PostedHistory.Policy n} {a : AssetPermit.Approval n}
    {table : List Rule} {ops : List (Ledger.Op n)}
    (one : d.approvals = [a])
    (compiled : AssetPermit.compile d.network d.users AssetSignatures.all d.resolve a = some ops)
    (hit : table.any (fun r => decide (r.entry.name = a.ticket.signature.root) &&
      AssetPath.accepts id r.entry.name r.body (word a.ticket)) = true)
    (matchOps : AssetAlignment.align all d.resolve a.ticket (word a.ticket) ops = true) :
    d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table all word) = true := by
  rw [one,List.all_cons,List.all_nil,Bool.and_true,AssetAlignment.review,compiled]
  change (_ && (some ops).any _) = true
  rw [hit]
  exact matchOps

theorem alignment {table : List Rule} (hit : table.any present = true) :
    policy.approvals.all (AssetAlignment.review policy.network policy.users AssetSignatures.all
      policy.resolve table all word) = true := by
  have compiled : AssetPermit.compile policy.network policy.users AssetSignatures.all policy.resolve
      approval = some [op] := by
    obtain ⟨_,_,_,_,ok⟩ := PostedHistory.lookup_iff.mp picked
    exact AssetPermit.compile_iff.mpr ⟨ok.valid,ok.issued⟩
  exact singleton (d := policy) rfl compiled hit aligned.1

theorem verified {entries : List AssetAccess.Entry} {table : List Rule}
    (certificate : WriterAmounts.Checked entries table all) (hit : table.any present = true) :
    Witness entries table := by
  have rows : journal opening history = [row] := rfl
  exact ⟨rows,certificate policy word (fun _ => SwapContinuityExamples.before) (fun _ => hub)
    opening history (alignment hit) rfl rfl paidOnce (fun _ => rfl) [] row [] rows,amount.1⟩

theorem certified {entries : List AssetAccess.Entry} {table : List Rule}
    (certificate : WriterCertified.Checked entries table all) (hit : table.any present = true) :
    WriterCertified.Evidence policy (model entries table) opening history [] row [] := by
  have rows : journal opening history = [row] := rfl
  exact certificate policy word (fun _ => SwapContinuityExamples.before) (fun _ => hub)
    opening history (alignment hit) rfl rfl DlmmKeyExamples.coherent DlmmKeyExamples.checked
    (fun _ => rfl) [] row [] rows

end SoraSwap.WriterExample
