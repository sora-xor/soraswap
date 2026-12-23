/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverPermit
import SoraSwap.AssetPermitQuotes
import SoraSwap.AssetRoutes

/-! Align the compiled writer's transfer with the source call and the
amount reconstructed from the approved request. The one rule here is
specific to the cover ticket. No swap or N3x quote is used. -/
namespace CoverPayment
open SoraSwap
open GuestCover (payment seed)
open AssetBindings (all)
open AssetPath (Site Rule)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def site : Site :=
  ⟨["cover.policy_manager.move_asset#0","cover.policy_manager.fund_reserve"],0,.transfer⟩

def rule : Rule := ⟨seed.source,AssetRoutes.«cover.policy_manager.fund_reserve»⟩

private def unusedVenue : SwapIntent.Venue 2 :=
  ⟨AssetPermitQuotes.pool 0,fun base => if base then 10 else 11,by decide,0,1⟩

private def unusedHub : N3xIntent.Snapshot 2 :=
  ⟨⟨⟨⟨1,1,1,1,by decide⟩,10,11,12,13,1,fun _ => 0⟩,0,⟨2500,2500,5000,by decide⟩,
     0,0,by decide,by decide⟩,
   ⟨0,false,false,fun _ => false,fun _ _ => false⟩,N3xExecution.Projection.emptyBook⟩

def model : WriterAmounts.Model 2 :=
  ⟨bundle,[rule],all,fun t => if t.signature.root = rule.entry.name then [site] else [],
   fun _ => unusedVenue,fun _ => unusedHub⟩

theorem word : model.word ticket = [site] := rfl
theorem route : AssetPath.Runs ticket.signature.root rule.body (model.word ticket) :=
  (AssetPath.exact_sites _ _ _).mp (by decide +kernel)

theorem onlyRoute (xs : List Site) :
    AssetPath.Runs ticket.signature.root rule.body xs ↔ xs = model.word ticket := by
  constructor
  · simp only [AssetPath.Runs,rule,AssetRoutes.«cover.policy_manager.fund_reserve»,
      AssetRoutes.«cover.policy_manager.move_asset»,AssetPath.paths,AssetPath.join]
    rintro ⟨_,_,_,rfl,⟨_,_,_,rfl,⟨rfl,rfl⟩,rest⟩,tail⟩
    change _ = [] ∧ _ = AssetPath.Flow.next at rest
    obtain ⟨rfl,rfl⟩ := rest
    change _ = [] ∧ _ = AssetPath.Flow.next at tail
    obtain ⟨rfl,_⟩ := tail
    rfl
  · rintro rfl
    exact route

private def resolveOperand (i : Nat) (src : AssetPrincipal.Source) :=
  match src with
  | .signer => some (AssetOperands.Operand.account (0 : Fin 2))
  | other => AssetPrincipal.read resolution ticket i other

theorem aligned :
    AssetAlignment.align all resolution ticket (model.word ticket) [payment.op] = true := by
  have who : (ticket.fields "authority").bind resolution.account = some 0 := by
    rw [requested.authority]
    exact sender
  have signer (i : Nat) : AssetPrincipal.read resolution ticket i = resolveOperand i := by
    funext src
    cases src <;> try rfl
    simp only [resolveOperand,AssetPrincipal.read,who,Option.map_some]
  simp only [word,AssetAlignment.align,AssetAlignment.alignFrom,AssetOperands.check,
    AssetOperands.accountCheck,AssetPrincipal.check,signer,who]
  decide +kernel

theorem writerBody :
    WriterBody.decode directory 0 accepted.val.body = some (WriterBody.input ticket) := by
  obtain ⟨req,tag,_,_,read⟩ := WriterBody.recovered (approved (fun _ _ => false))
  have eq : accepted = req := (Prod.mk.inj (Option.some.inj tag)).2
  exact eq.symm ▸ read

theorem amount :
    WriterAmounts.quantity directory 0 accepted "amount" =
      some (LedgerScale.amount payment.op.action) := by
  simp only [WriterAmounts.quantity,writerBody,WriterBody.input,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem explained :
    ∃ b, AssetBinding.bind model.functions site = some b ∧
      AmountCoverage.source ticket.signature b = .signed ∧
      WriterAmounts.Explained config model approval accepted b [payment.op] 0 payment.op := by
  let b := (AssetBinding.bind model.functions site).get (by decide +kernel)
  have source : AmountCoverage.source ticket.signature b = .signed := by
    unfold b
    decide +kernel
  refine ⟨b,(Option.some_get _).symm,source,?_⟩
  unfold WriterAmounts.Explained
  rw [show approval.ticket = ticket from rfl,source]
  refine ⟨"amount",⟨by decide +kernel,"amount",rfl,AssetOperands.trace_iff.mp rfl⟩,?_,amount⟩
  decide +kernel

private theorem singleton {d : PostedHistory.Policy 2} {a : AssetPermit.Approval 2}
    {table : List Rule} {ops : List (Ledger.Op 2)} (one : d.approvals = [a])
    (pass : AssetPermit.compile d.network d.users AssetSignatures.all d.resolve a = some ops)
    (hit : table.any (fun r => decide (r.entry.name = a.ticket.signature.root) &&
      AssetPath.accepts id r.entry.name r.body (model.word a.ticket)) = true)
    (same : AssetAlignment.align all d.resolve a.ticket (model.word a.ticket) ops = true) :
    d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all d.resolve
      table all model.word) = true := by
  rw [one,List.all_cons,List.all_nil,Bool.and_true,AssetAlignment.review,pass]
  change (_ && (some ops).any _) = true
  rw [hit]
  exact same

theorem approvalReview {table : List Rule} (hit : rule ∈ table) :
    config.approvals.all (AssetAlignment.review config.network config.users AssetSignatures.all
      config.resolve table all model.word) = true := by
  have pass : AssetPermit.compile config.network config.users AssetSignatures.all
      config.resolve approval = some [payment.op] :=
    AssetPermit.compile_iff.mpr ⟨requested,_,typed,issue⟩
  exact singleton (d := config) rfl pass
    (List.any_eq_true.mpr ⟨rule,hit,by decide +kernel⟩) aligned

theorem checkedApproval :
    config.approvals.all (AssetAlignment.review config.network config.users AssetSignatures.all
      config.resolve model.table model.functions model.word) = true :=
  approvalReview (table := [rule]) List.mem_cons_self

-- Extend the same approval to a checked inventory of all source paths.
theorem reviewed {table : List Rule} (hit : rule ∈ table)
    (abi : AssetABI.Complete bundle AssetSignatures.all)
    (bindings : AssetBinding.Complete table AssetSignatures.all all)
    (inventory : AmountBindingCoverage.Checked table AssetSignatures.all all) :
    WriterAmounts.Review config {model with table} :=
  ⟨abi,bindings,inventory,approvalReview hit,rfl,rfl⟩

end CoverPayment
