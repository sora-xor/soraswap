/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinHistory
import SoraSwap.CodeRouteAttribution

/-!
For each changed mirror answer, reprice the identified request with
the compiled router view. Recover the step from the opening cache and
the exact pre-payment book from the signed history. The recomputation
uses all visited bins even when the last bin has spare output.
-/
namespace SoraSwap.CodeBinReceipt
open CodeBinOffer (Scales)
open CodeBinEval (Host)
open CodeBinHistory (Replayed)
open CodeBinReplay (Confirmed)
open CodeRouteAttribution (History Source Audited Origin read data)
open CodeBinBundle (Checked)
open CodePolicy (Loaded)
open CodeTargets (Hash Directory)
open PostedHistory (Approved batch)
open CodeBinWalk (Trace)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n} {x : Loaded}
  {s : Source p n} {id : Int} {e : Host} {hash : Hash} {dir : Directory}

theorem approved (source : Origin x h id s) :
    Approved h.policy (batch s.call) s.approval := by
  obtain ⟨_,_,release⟩ := source.release
  refine ⟨s.approval.ticket.key,s.request.val,?_,release.paid.applied.entry,?_⟩
  · simp [batch,release.paid.tag]
  · rw [← release.paid.request]
    exact release.paid.applied.issued

theorem identified (image : Checked x.file) (ok : Audited h) (sc : Scales e h.pool.terms)
    (source : Origin x h id s) :
    ∃ u v, Replayed x.file e h.pool h.start h.policy u v s.approval s.route s.amounts
      s.call s.before s.settled := by
  obtain ⟨z,scan⟩ := ok.scan
  obtain ⟨u,v,a,r,q,hit⟩ := CodeBinHistory.each image sc ok.initial scan source.split
    source.ran source.active
  have one := PostedHistory.lookup_iff.mpr hit.approved
  have two := PostedHistory.lookup_iff.mpr (approved source)
  have same : a = s.approval := Option.some.inj (one.symm.trans two)
  subst a
  have name : s.call.inv.entry.name = r.name := hit.applied.name
  have route := congrArg SwapIntent.route (name.symm.trans source.name)
  rw [SwapIntent.named,SwapIntent.named] at route
  have eq := Option.some.inj route
  subst r
  obtain ⟨_,_,release⟩ := source.release
  have quoteEq : q = s.amounts :=
    Option.some.inj (hit.applied.quote.symm.trans release.paid.applied.quote)
  subst q
  exact ⟨u,v,hit⟩

structure Repriced (x : Loaded) (e : Host) (h : History p n) (id : Int)
    (s : Source p n) (trace : Trace) : Prop where
  source : Origin x h id s
  computed : Confirmed x.file e (h.pool.snapshot s.approval.ticket).pool h.start.cache.step
    s.amounts.amount s.amounts.minimum s.amounts.amount s.amounts.paid true trace
  input : trace.plan.reserves + trace.plan.fees = s.amounts.amount
  consumed : trace.plan.remaining = 0
  visible : read x h id = some (.returned [s.amounts.trader.val,
    CodeRoutePrograms.code (h.pool.snapshot s.approval.ticket).base,
    trace.plan.reserves + trace.plan.fees,trace.plan.output,s.amounts.minimum,h.height (batch s.call)])
  secure : SharedSafety.Protected h.steps s.approval.ticket.key
  unique : ∀ other, Origin x h id other → other = s

theorem reprice (image : Checked x.file) (ok : Audited h) (sc : Scales e h.pool.terms)
    (source : Origin x h id s) : ∃ trace, Repriced x e h id s trace := by
  obtain ⟨_,_,replayed⟩ := identified image ok sc source
  have full := (CodeRouteBinding.routed source.via).2.1
  have used := replayed.applied.priced.debit.2.2 full
  obtain ⟨trace,result⟩ := replayed.replay
  rw [full,used] at result
  have eq := result.balance
  refine ⟨trace,source,result,result.split,by omega,?_,?_,fun _ h => h.unique source⟩
  · rw [result.split,result.output]
    exact source.payment.1
  · obtain ⟨_,_,release⟩ := source.release
    exact release.secure.privateKey

theorem changed (router : CodeRouteBundle.Checked x hash dir) (image : Checked x.file)
    (ok : Audited h) (sc : Scales e h.pool.terms)
    (different : read x h id ≠ CodeRouteMirror.readRow x.file h.base id) :
    ∃ s trace, Repriced x e h id s trace := by
  obtain ⟨s,source,_⟩ := CodeRouteAttribution.changed router ok different
  exact ⟨s,reprice image ok sc source⟩

theorem unique {other : Source p n} {a b : Trace}
    (one : Repriced x e h id s a) (two : Repriced x e h id other b) : s = other ∧ a = b := by
  have eq := one.source.unique two.source
  subst other
  exact ⟨rfl,Option.some.inj (one.computed.replayed.symm.trans two.computed.replayed)⟩

end SoraSwap.CodeBinReceipt
