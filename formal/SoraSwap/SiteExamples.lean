/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteAgreement
import SoraSwap.SiteBounds
import SoraSwap.SourceExamples

/-!
Use the synthetic browser request for seed_bin, its three-account
resolver and the projected seed_bin body. The branch abstraction keeps
the optional zero transfer. A second synthetic request funds cover.
Each example uses one rule. The signing tools are fixtures. Predictions
do not establish host admission or feasibility of a contract branch.
-/
namespace SoraSwap.SiteExamples
open DlmmAuditExamples (policy approval accepted deposit picked)
open LiquidityPostedExamples (unit)
open WriterExample (site op)
open SiteCandidates (candidates search forget)
open SiteAgreement (recover reconstruct)
open SiteBounds (peak within)
open Ledger (debit)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

def rule : AssetPath.Rule :=
  ⟨deposit.inv.entry,AssetRoutes.«dlmm.dlmm_pool.seed_bin»⟩

def context := forget (SourceExamples.poolInput [rule.entry] [rule])

def key : RequestBook.Ticket := (0,accepted.val)

def base : Ledger.Op 3 := ⟨10,.transfer 0 1 0⟩

theorem paths :
    SiteMachine.words rule.entry.name rule.body =
      [[site 0,site 1],[site 0],[site 1],[]] := by
  decide +kernel

private def direct (i : Nat) (src : AssetPrincipal.Source) :=
  match src with
  | .signer => some (AssetOperands.Operand.account (0 : Fin 3))
  | other => AssetPrincipal.read policy.resolve approval.ticket i other

private theorem four {α β : Type} {f : α → Option β} {a b c d : α} {u v w z : β}
    (p : f a = some u) (q : f b = some v) (r : f c = some w) (s : f d = some z) :
    [a,b,c,d].filterMap f = [u,v,w,z] := by
  simp only [List.filterMap_cons,p,q,r,s,List.filterMap_nil]

theorem prices :
    search context approval.ticket rule = [[base,op],[base],[op],[]] := by
  obtain ⟨_,_,_,_,old⟩ := PostedHistory.lookup_iff.mp picked
  have who : (approval.ticket.fields "authority").bind policy.resolve.account = some 0 := by
    rw [old.valid.authority]
    rfl
  have signer (i : Nat) : AssetPrincipal.read policy.resolve approval.ticket i =
      direct i := by
    funext src
    cases src <;> try rfl
    simp only [direct,AssetPrincipal.read,who,Option.map_some]
  let model := WriterExample.model [rule.entry] [rule]
  have lines :
      SourceBatch.line model policy.resolve approval.ticket 0 (site 0) = some base ∧
      SourceBatch.line model policy.resolve approval.ticket 0 (site 1) = some op ∧
      SourceBatch.line model policy.resolve approval.ticket 1 (site 1) = some op := by
    refine ⟨?_,?_,?_⟩
    all_goals
      rw [SourceBatch.line]
      conv =>
        lhs
        arg 2
        ext b
        simp only [SourceWrite.emit,SourceWrite.account,SourceWrite.principal,signer]
      dsimp only [model]
      decide +kernel
  have ordinary : SourceWrite.Ordinary approval.ticket := ⟨by decide +kernel,rfl,rfl⟩
  have price (w : List AssetPath.Site) : SiteCandidates.price context approval.ticket w =
      SourceBatch.build model policy.resolve approval.ticket 0 w := by
    simp only [SiteCandidates.price,SourceBatch.quote,ordinary.1,ordinary.2.1,ordinary.2.2,ite_false]
    exact SiteCandidates.build_eq (a := (context.atWord w).model) (b := model) rfl _ _ _ _
  have both :
      AssetAlignment.align AssetBindings.all policy.resolve approval.ticket [site 0,site 1] [base,op] = true ∧
      AssetAlignment.align AssetBindings.all policy.resolve approval.ticket [site 0] [base] = true := by
    simp only [AssetAlignment.align,AssetAlignment.alignFrom,AssetOperands.check,
      AssetOperands.accountCheck,AssetPrincipal.check,signer,who]
    decide +kernel
  have empty : AssetAlignment.align AssetBindings.all policy.resolve approval.ticket [] [] = true := by
    decide +kernel
  let branch := fun w => (SiteCandidates.price context approval.ticket w).filter
    (AssetAlignment.align context.functions context.resolve approval.ticket w)
  have survives {w : List AssetPath.Site} {ops : List (Ledger.Op 3)}
      (aligned : AssetAlignment.align AssetBindings.all policy.resolve approval.ticket w ops = true)
      (built : SourceBatch.build model policy.resolve approval.ticket 0 w = some ops) :
      branch w = some ops := Option.filter_eq_some_iff.mpr ⟨(price w).trans built,aligned⟩
  have pair := survives both.1 (by
    simp only [SourceBatch.build,lines.1,lines.2.2,Option.bind_eq_bind,Option.bind_some]; rfl)
  have first := survives both.2 (by rw [SourceBatch.build,lines.1]; rfl)
  have second := survives WriterExample.aligned.1 (by rw [SourceBatch.build,lines.2.1]; rfl)
  have none := survives empty rfl
  rw [search,ite_eq_right ordinary.1,paths]
  exact four pair first second none

private theorem enumerate {e : SiteCandidates.Context 3} {k : Nat} {req : CanonicalRequest.Request}
    {t : AssetIntent.Ticket} {r : AssetPath.Rule} {xs : List (List (Ledger.Op 3))}
    (restored : WriterBody.restore e.users k req = some t)
    (valid : t.check e.network e.users AssetSignatures.all = true)
    (same : r.entry.name = t.signature.root) (table : e.table = [r]) (priced : search e t r = xs) :
    candidates e k req = xs.eraseDups := by
  simp only [candidates,restored,valid,ite_true,table,List.flatMap_cons,List.flatMap_nil,same,
    priced,List.append_nil]

theorem alternatives :
    candidates context 0 accepted.val = [[base,op],[base],[op],[]] := by
  have issued := PostedHistory.lookup_iff.mp picked
  have restored : WriterBody.restore context.users 0 accepted.val = some approval.ticket :=
    WriterBody.restored (req := accepted) issued rfl
  obtain ⟨_,_,_,_,grant⟩ := issued
  have valid : approval.ticket.check context.network context.users AssetSignatures.all = true := by
    simp only [context,forget,SourceExamples.poolInput,SourceAudit.fromModel]
    exact AssetIntent.check_iff.mpr grant.valid
  have same : rule.entry.name = approval.ticket.signature.root := rfl
  have table : context.table = [rule] := rfl
  rw [enumerate restored valid same table prices]
  decide +kernel

/-- One transfer can be either leg before checking ledger admission.
    A known empty word is different from absence of a prediction. -/
theorem noGuess :
    recover context 0 accepted.val = none ∧
    reconstruct context 0 accepted.val [.transfer] = none ∧
    reconstruct context 0 accepted.val [] = some [] ∧
    reconstruct context 0 accepted.val [.transfer,.transfer] = some [base,op] ∧
    reconstruct context 0 accepted.val [.mint] = none ∧
    SiteAgreement.disputed rule.entry.name [.transfer] = true := by
  simp only [recover,reconstruct,SiteAgreement.matching,alternatives]
  decide +kernel

theorem alternativesExist :
    (∃ env, forget env = context ∧ SourceBatch.predict env 0 accepted.val = some [base]) ∧
    (∃ env, forget env = context ∧ SourceBatch.predict env 0 accepted.val = some [op]) ∧
    AssetPath.kinds [base] = AssetPath.kinds [op] ∧ base ≠ op := by
  refine ⟨SiteCandidates.range.mp ?_,SiteCandidates.range.mp ?_,rfl,by decide⟩ <;>
    rw [alternatives] <;> simp

theorem limits :
    peak context 11 (debit 0) key = some (6 * unit) ∧
    peak context 10 (debit 0) key = some 0 ∧
    within context 11 (debit 0) key (6 * unit) = true ∧
    within context 11 (debit 0) key (6 * unit - 1) = false := by
  simp only [within,peak,key,alternatives]
  decide +kernel

/-- The debit from the synthetic posted history attains the bound
    computed independently of the path and of the approval lines. -/
theorem attained :
    peak context 11 (debit 0) key = some
      (WalletBounds.spent LiquidityPostedExamples.opening 0 11 DlmmAuditExamples.history) := by
  rw [DlmmAuditExamples.audited.2.2.2.2.2.1]
  exact limits.1

theorem admitted {ops : List (Ledger.Op 3)} {auth : Ledger.Admit 3} {s t : Ledger.State 3}
    (seen : ops ∈ candidates context 0 accepted.val) (run : Ledger.run auth s ops = some t)
    (nonempty : ops ≠ []) : ops = [op] := by
  rw [alternatives] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · simp [Ledger.run,Ledger.step,base,Ledger.allowed] at run
  · simp [Ledger.run,Ledger.step,base,Ledger.allowed] at run
  · rfl
  contradiction

theorem paid :
    [op] ∈ candidates context 0 accepted.val ∧
    Ledger.run PostedExamples.allow LiquidityPostedExamples.opening [op] =
      some LiquidityPostedExamples.funded.ledger := by
  rw [alternatives]
  exact ⟨by simp,rfl⟩

open AssetPermitExamples (fund)

def coverRule : AssetPath.Rule :=
  ⟨⟨"cover.policy_manager.fund_reserve",true,.assetOps,.write .transfer⟩,
    AssetRoutes.«cover.policy_manager.fund_reserve»⟩

def cover : SiteCandidates.Context 3 :=
  {context with
    network := AssetPermitExamples.network
    entries := [coverRule.entry]
    table := [coverRule]}

def request := (fund "1").ticket.request

/-- A mandatory transfer can be recovered without being told its kinds. -/
theorem reserve :
    recover cover 0 request = some [⟨10,.transfer 0 1 unit⟩] := by
  let a : PostedExamples.Item :=
    ⟨fund "1",[⟨10,.transfer 0 1 unit⟩],⟨rfl,by decide,by decide⟩,AssetPermitExamples.canonical.2.1⟩
  have hit := PostedHistory.lookup_iff.mp
    (PostedExamples.selected (items := [a]) (i := a) (by simp [PostedExamples.policy])
      List.mem_cons_self)
  have decoded : WriterBody.restore cover.users 0 request = some (fund "1").ticket :=
    WriterBody.restored (req := ⟨request,a.accepted⟩) hit rfl
  obtain ⟨_,_,_,_,issued⟩ := hit
  have checked : (fund "1").ticket.check cover.network cover.users AssetSignatures.all = true :=
    AssetIntent.check_iff.mpr issued.valid
  have priced : search cover (fund "1").ticket coverRule = [[⟨10,.transfer 0 1 unit⟩]] := by
    decide +kernel
  rw [recover,enumerate decoded checked rfl rfl priced]
  rfl

theorem unreadable :
    let bad := {request with body := []}
    candidates cover 0 bad = [] ∧ recover cover 0 bad = none ∧
    peak cover 10 (debit 0) (0,bad) = none ∧ within cover 10 (debit 0) (0,bad) 0 = false := by
  intro bad
  have missing : WriterBody.restore cover.users 0 bad = none := by decide +kernel
  simp only [recover,within,peak,candidates,missing]
  decide +kernel

end SoraSwap.SiteExamples
