/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolRouter
import SoraSwap.CodeRouteAttribution

/-!
Specialize a posted history at any successful, nonempty payment.
Both direct and routed swaps identify the earliest releasing profile,
one approved byte request, the exact pool instructions, the pre-payment
book and the resulting ledger. No success is inferred from a tag alone.
-/
namespace SoraSwap.CodePoolHistory
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolApproval (Replay caller)
open CodeRouteAttribution (History Source Audited)
open MultiSigner (Step Call ledger events)
open PostedHistory (batch posted)
open SwapPosted (At Fixed item)
open SignerTimeline (Population)
open AssetPermit (Approval)

variable {p : Population} {n : Nat} {h : History p n} {x : Loaded}
  {l r : List (Step p n)} {y : Call n} {t : Ledger.State n} {s : Source p n}

structure Payment (x : Loaded) (h : History p n) (s : Source p n)
    (u v : SwapHistory.State n) : Prop where
  split : h.steps = s.before ++ .invoke s.call :: s.after
  before : At h.pool h.start u (ledger h.start.ledger s.before)
  after : At h.pool h.start v s.settled
  fixed : Fixed h.pool s.route s.approval.ticket
  applied : SwapContinuity.Applied (h.pool.policy h.policy) u
    (item (batch s.call) s.approval) v s.approval s.route s.amounts
  replay : Replay x (h.pool.snapshot s.approval.ticket) s.route s.amounts s.call.inv.ops
  tag : s.call.tag = some (s.approval.ticket.key,s.request)
  permit : h.allow s.approval.ticket.key s.request.val = some s.call.inv.ops
  request : s.approval.ticket.request = s.request.val
  unique : ∀ b ∈ h.policy.approvals, b.ticket.key = s.approval.ticket.key →
    b.ticket.request = s.request.val → b = s.approval
  secure : SharedSafety.Secure h.steps s.before s.after s.settled s.approval.ticket.key s.request
  earliest : SharedSafety.Earliest s.before s.approval.ticket.key s.request s.profile s.delivery
  signed : WriterKey.Signed (p := p) h.policy.users s.approval.ticket.key s.request
    (WriterBody.input s.approval.ticket) s.profile s.delivery
  direct : s.route.via = false → CodePoolBinding.Payload (h.pool.snapshot s.approval.ticket)
    s.route s.approval.ticket s.amounts h.policy.resolve
  routed : s.route.via = true → CodeRouteBinding.Payload (h.pool.snapshot s.approval.ticket)
    s.route s.approval.ticket s.amounts h.policy.resolve
  settled : SwapIntent.Settlement (h.pool.snapshot s.approval.ticket) s.route s.amounts
    (ledger h.start.ledger s.before) s.settled

theorem each (image : Checked x) (ok : Audited h)
    (pool : ∀ k, (h.policy.users k).resolve h.pool.poolAddress = some CodePoolABI.owner)
    (split : h.steps = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger h.start.ledger l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) :
    ∃ s u v, s.before = l ∧ s.call = y ∧ s.after = r ∧ s.settled = t ∧ Payment x h s u v := by
  obtain ⟨_,scan⟩ := ok.scan
  obtain ⟨u,v,a,route,q,_,_,_,prior,next,approved,fixed,ap⟩ :=
    (SwapPosted.verified ok.initial scan).each l y r t split ran active
  obtain ⟨req,tag,request,_,decoded⟩ := WriterBody.recovered approved
  obtain ⟨k,msg,seen,permit,_,secure⟩ :=
    SharedSafety.atCall ok.directory ok.audit split ran active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans tag))
  obtain ⟨who,delivery,early⟩ := secure.first
  have resolution : (h.policy.users a.ticket.key).resolve a.ticket.address = some a.ticket.contract :=
    ap.issued.valid.resolver
  rw [fixed.1] at resolution
  refine ⟨⟨l,y,r,t,route,a,q,msg,who,delivery⟩,u,v,rfl,rfl,rfl,rfl,split,prior,next,
    fixed,ap,CodePoolApproval.replay image ap.priced ap.ordered,seen,permit,request,?_,
    secure,early,WriterKey.signedBy decoded early.1 (ok.codec who),?_,?_,?_⟩
  · intro b mem key input
    exact ap.issued.unique mem key (input.trans request.symm)
  · intro direct
    change route.via = false at direct
    simp only [direct,Bool.false_eq_true,ite_false,pool] at resolution
    exact CodePoolBinding.payload direct ap.quote ap.issued.valid (Option.some.inj resolution).symm
      (ap.entry.trans ap.name)
  · intro via
    change route.via = true at via
    rw [ite_eq_left via,ok.router] at resolution
    exact CodeRouteBinding.payload via ap.quote ap.issued.valid (Option.some.inj resolution).symm
      (ap.entry.trans ap.name)
  · have settled := ap.settled
    rw [prior.2.2,next.2.2] at settled
    exact settled

variable {u v : SwapHistory.State n}

theorem Payment.used (payment : Payment x h s u v) :
    CredentialBinding.Uses (events h.steps) s.profile := by
  obtain ⟨first,last,position,_⟩ := payment.earliest.2
  left
  refine ⟨.browser s.delivery,?_⟩
  rw [payment.split,show events (s.before ++ .invoke s.call :: s.after) =
    events s.before ++ events s.after by simp [events],position]
  simp

end SoraSwap.CodePoolHistory
