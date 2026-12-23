/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolPrivacy
import SoraSwap.CodeBinTranscript
import SoraSwap.CodeBinHistory

/-!
Use the same authorized invocation for the pool trace, the router's
per-bin quotes and, when routed, the enclosing four asset movements.
-/
namespace SoraSwap.CodePoolSettlement
open CodePolicy (Loaded)
open CodeBinEval (Host)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row collect rebuild)
open CodePoolWalk (trace simulate)
open CodePoolHistory (Payment)
open CodeRouteAttribution (History Source Audited)
open CodePoolExecution (Snapshot)
open CodeQuoteEval (Inputs)
open MultiSigner (Step Call ledger)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n}
  {x router : Loaded} {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
  {s : Source p n} {u z : SwapHistory.State n} {host : Host}

def venue (h : History p n) (s : Source p n) := h.pool.snapshot s.approval.ticket

structure Result (x router : Loaded) (host : Host) (h : History p n) (s : Source p n)
    (u z : SwapHistory.State n) (t : Trace) (rows : List Row) : Prop extends Payment x h s u z where
  cursor : simulate x.file (venue h s).pool s.amounts.amount = some t
  replayed : CodeBinReplay.Confirmed router.file host (venue h s).pool h.start.cache.step
    s.amounts.amount s.amounts.minimum s.amounts.used s.amounts.paid s.route.full t
  collected : collect router.file host (venue h s).pool h.start.cache.step t.visits
    s.amounts.amount = some rows
  order : rows.map Row.key = t.visits
  reconstructed : rebuild (venue h s).pool rows s.amounts.amount = t
  debited : s.settled.balance (venue h s).input s.amounts.trader + (t.plan.reserves + t.plan.fees) =
    (ledger h.start.ledger s.before).balance (venue h s).input s.amounts.trader
  credited : s.settled.balance (venue h s).output s.amounts.trader =
    (ledger h.start.ledger s.before).balance (venue h s).output s.amounts.trader + t.plan.output
  outer : s.route.via = true →
    CodeRouteApproval.Replay router (venue h s) s.route s.amounts s.call.inv.ops

theorem combined (image : CodePoolBundle.Checked x)
    (routes : CodeRouteBundle.Checked router hash dir) (bins : CodeBinBundle.Checked router.file)
    (sc : CodeBinOffer.Scales host h.pool.terms) (paid : Payment x h s u z) :
    ∃ t rows, Result x router host h s u z t rows := by
  have matching := CodeBinHistory.matching (a := s.approval) sc paid.before paid.fixed
    paid.applied.fresh
  have execution := paid.applied.priced.executed
  change SwapExecution.execute (h.pool.snapshot s.approval.ticket).pool _ _ _ = _ at execution
  rw [← CodeBinForward.executed matching.links] at execution
  obtain ⟨t,forward,confirmed⟩ := CodeBinForward.paid bins matching execution
  obtain ⟨rows,read,order,rebuilt⟩ := CodeBinTranscript.transcript confirmed.replayed
  refine ⟨t,rows,paid,?_,confirmed,read,order,rebuilt,?_,?_,?_⟩
  · rw [CodePoolWalk.simulated image.arithmetic]
    exact forward
  · rw [confirmed.split]
    exact paid.settled.traderPaid
  · rw [confirmed.output]
    exact paid.settled.traderReceived
  · intro via
    exact CodeRouteApproval.replay routes.routes routes.history via paid.applied.quote
      paid.applied.ordered

theorem each (image : CodePoolBundle.Checked x)
    (routes : CodeRouteBundle.Checked router hash dir) (bins : CodeBinBundle.Checked router.file)
    (sc : CodeBinOffer.Scales host h.pool.terms) (ok : Audited h)
    (pool : ∀ k, (h.policy.users k).resolve h.pool.poolAddress = some CodePoolABI.owner)
    {l r : List (Step p n)} {y : Call n} {after : Ledger.State n}
    (split : h.steps = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger h.start.ledger l) y.inv.ops = some after)
    (active : y.inv.ops ≠ []) :
    ∃ s u z t rows, s.before = l ∧ s.call = y ∧ s.after = r ∧ s.settled = after ∧
      Result x router host h s u z t rows := by
  obtain ⟨s,u,z,b,c,a,d,payment⟩ := CodePoolHistory.each image ok pool split ran active
  obtain ⟨t,rows,result⟩ := combined image routes bins sc payment
  exact ⟨s,u,z,t,rows,b,c,a,d,result⟩

variable {t : Trace} {rows : List Row} {e parent : Inputs} {address : Nat}

theorem routed (image : CodePoolBundle.Checked x)
    (result : Result x router host h s u z t rows) (via : s.route.via = true)
    (child : Snapshot (venue h s) e (venue h s).router) (handle : Trace → Nat)
    (caller : CodeRoutePool.Snapshot (venue h s) parent s.amounts.trader address)
    (ready : CodeRoutePool.Ready (venue h s) parent)
    (store : CodeRouteRecord.Store) (height depth : Nat) :
    let v := venue h s
    let plan := CodeRouteApproval.expected v s.amounts store height
    CodeRouteApproval.proposal router v s.route s.amounts parent
      (CodePoolRouter.answer x.file e v handle address) store height depth = some plan ∧
    plan.ops = s.call.inv.ops ∧
    CodePoolApproval.enclose v s.route s.amounts (CodePoolApproval.expected v s.route s.amounts) =
      plan.ops := by
  have outer := result.outer via
  exact ⟨CodePoolRouter.linked image child outer handle caller ready _ _ _,
    outer.ordered _ _,CodePoolRouter.legs via outer.full _ _⟩

end SoraSwap.CodePoolSettlement
