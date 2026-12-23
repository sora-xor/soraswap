/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowAuditResults
import SoraSwap.SourcePrivate
import SoraSwap.AmountConsistencyExamples
import SoraSwap.WriterExample

/-! Read the solver inputs from the offer created by the signed opening
    call. The generated path must retain both payments even though they
    have the same source and destination. -/
namespace SoraSwap.EscrowWriter
open EscrowBrowser (Phase accepted)
open EscrowAuditExamples (cfg policy approval ops phases opening history invoke funded issued projected)
open EscrowPostedExamples (unit)
open AssetPermitExamples (resolve)
open AssetBindings (all)
open AssetPath (Rule Site)
open SourceReplay (requests)
open SourcePrivate (isolate run sum)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

def venue (state : EscrowPosted.State 3) : AssetInstruction.Resolution 3 :=
  { resolve with storage := { resolve.storage with
    scale := fun _ => 0
    accountAt := fun addr name =>
      if addr ≠ "intents.settlement_router" then none else
        match name with
        | "RouterCustodyAccount" => some cfg.custody
        | "RouterFeeAccount" => some cfg.fees
        | _ => none
    mapAt := fun addr name key =>
      if addr ≠ "intents.settlement_router" ∨ key ≠ .name "order" then none else
      match EscrowTerms.offer state 1 with
      | some ⟨owner,10,_,_,.intent 20 ..⟩ =>
        match name with
        | "IntentInputAsset" => some (some (.asset "base"))
        | "IntentOutputAsset" => some (some (.asset "sale"))
        | "IntentOwner" => if owner = 0 then some (some (.account "alice")) else none
        | _ => none
      | _ => none
    amountAt := fun _ addr name key _ =>
      if addr ≠ "intents.settlement_router" ∨ key ≠ .name "order" then none else
      match EscrowTerms.offer state 1 with
      | some ⟨_,_,x,_,.intent _ _ rate _⟩ => AmountConsistencyExamples.observed x rate name
      | _ => none } }

def audit := { policy with resolve := venue funded }

def root : Phase → String
  | .deposit => EscrowPosted.Route.openIntent.name
  | .fill => EscrowPosted.Route.fill.name

def sites : Phase → List Site
  | .deposit => [⟨["intents.settlement_router.move_asset#0",root .deposit],0,.transfer⟩]
  | .fill => [AmountConsistencyExamples.site 1,AmountConsistencyExamples.site 2]

def word (t : AssetIntent.Ticket) :=
  if t.signature.root = root .deposit then sites .deposit else
    if t.signature.root = root .fill then sites .fill else []

def present (table : List Rule) :=
  phases.all fun r => table.any fun rule => decide (rule.entry.name = root r) &&
    AssetPath.accepts id rule.entry.name rule.body (sites r)

theorem compiled (r : Phase) :
    AssetPermit.compile audit.network audit.users AssetSignatures.all audit.resolve (approval r) =
      some (ops r) := by
  have yes := AssetPermit.compile_iff.mpr ⟨(issued r).valid,(issued r).issued⟩
  exact yes

private def direct (r : Phase) (i : Nat) (src : AssetPrincipal.Source) :=
  match src with
  | .signer => some (AssetOperands.Operand.account (0 : Fin 3))
  | other => AssetPrincipal.read audit.resolve (approval r).ticket i other

theorem aligned (r : Phase) :
    AssetAlignment.align all audit.resolve (approval r).ticket (sites r) (ops r) = true := by
  have who : ((approval r).ticket.fields "authority").bind audit.resolve.account = some 0 := by
    rw [(issued r).valid.authority]
    rfl
  have signer (i : Nat) :
      AssetPrincipal.read audit.resolve (approval r).ticket i = direct r i := by
    funext src
    cases src <;> try rfl
    simp only [direct,AssetPrincipal.read,who,Option.map_some]
  have actor := (issued r).valid.authority
  cases r <;> simp only [AssetAlignment.align,sites,ops,AssetAlignment.alignFrom,
    AssetOperands.check,AssetOperands.accountCheck,AssetPrincipal.check,signer,
    AmountConsistency.accepts,AmountConsistency.header,actor] <;> decide +kernel

theorem reviewed {table : List Rule} (hit : present table = true) :
    audit.approvals.all (AssetAlignment.review audit.network audit.users AssetSignatures.all
      audit.resolve table all word) = true := by
  change (phases.map approval).all _ = true
  rw [List.all_eq_true]
  intro a mem
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mem
  have name : (approval r).ticket.signature.root = root r := by cases r <;> rfl
  have onPath : word (approval r).ticket = sites r := by cases r <;> rfl
  simp only [AssetAlignment.review,compiled,onPath,name]
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp hit _ inside,aligned r⟩

theorem ok : EffectAudit.accept audit.users opening history (WriterAudit.permits audit) = true :=
  EscrowAuditExamples.ok

theorem rejected :
    let t := (approval .fill).ticket
    AmountConsistency.accepts all (venue EscrowAuditExamples.start) t (sites .fill) (ops .fill) = false ∧
    AmountConsistency.accepts all audit.resolve t [AmountConsistencyExamples.site 1]
      [⟨10,.transfer 1 0 (11 * unit)⟩] = false ∧
    AmountConsistency.accepts all audit.resolve t (sites .fill)
      [⟨10,.transfer 1 0 (9 * unit)⟩,⟨10,.transfer 1 0 (2 * unit)⟩] = false := by
  simp only [AmountConsistency.accepts,AmountConsistency.header,(issued .fill).valid.authority]
  decide +kernel

def model (entries : List AssetAccess.Entry) (table : List Rule) : WriterAmounts.Model 3 :=
  ⟨entries,table,all,word,fun _ => SwapContinuityExamples.before,fun _ => WriterExample.hub⟩

def Witness (entries : List AssetAccess.Entry) (table : List Rule) :=
  ∀ f,
    let env := SourceAudit.fromModel audit (model entries table) (fun _ => none)
    let v := isolate env f
    let ks := EscrowAuditResults.requests
    SourcePrivate.Exact v opening history ∧
      run v opening ks = some EscrowAuditExamples.paid.ledger ∧
      sum v 10 (Ledger.debit 0) ks = 11 * unit ∧
      sum v 10 (Ledger.credit 0) ks = 11 * unit ∧
      sum v 20 (Ledger.debit 0) ks = 0 ∧
      sum v 20 (Ledger.credit 0) ks = 0

theorem verified {entries : List AssetAccess.Entry} {table : List Rule}
    (proof : SourcePrivate.Checked entries table all) (hit : present table = true) :
    Witness entries table := by
  intro f env v ks
  have hooks : (PostedHistory.posted opening history).all
      (HookEvidence.check audit (fun _ => none)) = true := by rw [projected]; rfl
  have checked : SourcePrivate.Exact v opening history :=
    proof audit word (fun _ => SwapContinuityExamples.before) (fun _ => WriterExample.hub)
      (fun _ => none) opening history (reviewed hit) rfl rfl hooks ok (fun _ => rfl)
      history [] (List.append_nil _).symm f
  have keys : requests opening history = ks := by rw [requests,projected]; rfl
  have actual (coin : Ledger.Asset) (metric : Ledger.Action 3 → Nat) :
      sum v coin metric ks = Accounting.sumFor coin metric
        ((PostedHistory.posted opening history).flatMap PostedHistory.Batch.ops) := by
    rw [← keys,SourcePrivate.total]
    exact SourceBudget.computed ((SourcePrivate.ordered env f _).symm.trans checked.batches) coin metric
  refine ⟨checked,?_,?_,?_,?_,?_⟩
  · rw [← keys,checked.closing]; rfl
  all_goals rw [actual,projected]; rfl

end SoraSwap.EscrowWriter
