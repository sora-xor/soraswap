/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanRelease
import SoraSwap.CodePlanFrame
import SoraSwap.CodePlanRealization

/-!
For each successful nonempty invocation in the audited journal, join
the same pool image, source trace, heap, settlement and gated output.
-/
namespace SoraSwap.CodePlanEvidence
open CodePolicy (Loaded)
open CodeRouteAttribution (History Source Audited)
open CodePoolSettlement (Result venue)
open CodePoolBundle (Checked)
open CodeFillBatch (Payment Protected)
open CodeFillRelease (trade)
open CodePlanRelease (release)
open CodeFillEvidence (Context receipt)
open CodePoolPrivacy (Chunks)
open MultiSigner (Step Call ledger)
open FillRoute (commit observe)
open SignerTimeline (Population)

variable {p : Population} {n : Nat} {h : History p n} {host : CodeBinEval.Host}

def Verified (a : Payment) :=
  let v := venue a.h a.s
  let action := CodePlanSettlement.stage a
  ((∃ h, CodePlanLoaded.Bound h v) ∧ ∀ h, CodePlanLoaded.Bound h v →
    CodePlanRealization.stage a h = action) ∧
  CodePlanHelper.Semantics a.x.file ∧ CodePlanReceipt.Matched a ∧
  (∃ draft, action = some draft ∧ draft.ops = a.s.call.inv.ops ∧
    draft.used = a.s.amounts.used ∧ draft.paid = a.s.amounts.paid) ∧
  commit a.h.pool.market.auth (observe v.base a.u) action = observe v.base a.z ∧
  (∀ auth, Ledger.run auth a.u.ledger a.s.call.inv.ops = none →
    commit auth (observe v.base a.u) action = observe v.base a.u) ∧
  (trade a).ops = a.s.call.inv.ops ∧
  ∀ (prior later files : Chunks),
    (release [a] prior later = some files ↔
      files = prior ++ (trade a).render ++ later ∧ a.scan files = true) ∧
    (release [a] prior later = some files → Protected a (files.map Prod.snd).flatten)

theorem verified (a : Payment) : Verified a := by
  obtain ⟨draft,committed,failed⟩ := CodePlanSettlement.settled a
  refine ⟨CodePlanRealization.realized a,CodePlanHelper.verified a.image,CodePlanReceipt.matched a,draft,committed,failed,
    (CodeFillRelease.receipt a).2,?_⟩
  intro prior later files
  constructor
  · rw [CodePlanRelease.exact]
    simp [CodeFillRelease.publish]
  · intro passed
    exact ((CodePlanRelease.protectedOutput passed).2 a (by simp)).2

theorem each {files : List Loaded} {roles : List AssetAccess.Entry}
    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
    (pools : CodePoolBundle.Bundle files roles) (routes : CodeRouteBundle.Bundle files roles hash dir)
    (bins : CodeBinBundle.Bundle files roles) (sc : CodeBinOffer.Scales host h.pool.terms)
    (ok : Audited h)
    (pool : ∀ k, (h.policy.users k).resolve h.pool.poolAddress = some CodePoolABI.owner)
    {l r : List (Step p n)} {y : Call n} {after : Ledger.State n}
    (split : h.steps = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger h.start.ledger l) y.inv.ops = some after)
    (active : y.inv.ops ≠ []) :
    ∃ x ∈ files, ∃ router ∈ files, ∃ s u z t rows, s.before = l ∧ s.call = y ∧
      s.after = r ∧ s.settled = after ∧ ∃ (image : Checked x)
        (paid : Result x router host h s u z t rows), ∀ c : Context n,
        Verified (receipt image paid c) ∧
        (CodeFillPublic.fields h s c.names c.scope).ops = y.inv.ops := by
  obtain ⟨x,inside,router,member,image,_,_,s,u,z,t,rows,before,call,tail,last,paid⟩ :=
    CodePoolDisclosure.bundled pools routes bins sc ok pool split ran active
  refine ⟨x,inside,router,member,s,u,z,t,rows,before,call,tail,last,image,paid,fun c =>
    ⟨verified _,?_⟩⟩
  rw [CodeFillPublic.movements paid,call]

end SoraSwap.CodePlanEvidence
