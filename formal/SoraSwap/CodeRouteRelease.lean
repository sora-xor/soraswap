/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRoutePosted
import SoraSwap.CodeRoutePrivacy

/-!
The final public reading and both signed messages refer to one posted
payment. Allow multiple profiles to share a signing seed. The audit
supplies the earliest releasing profile and excludes later reuse under
any profile with the same verification key.
-/
namespace SoraSwap.CodeRouteRelease
open PostedHistory (Policy Batch batch posted)
open CodeRouteMirror (Snapshot readRow words)
open CodeRoutePosted (routed result)
open CodeRouteRecord (head)
open SwapPosted (Pool)
open SwapHistory (State Sound)
open SwapIntent (Route Quote)
open CodeRouteApproval (record Bound)
open CodeRouteBundle (Checked)
open CodePolicy (Loaded)
open MultiSigner (Step Call ledger events)
open AssetPermit (Approval)
open CanonicalRequest (Accepted)
open BrowserSubmission (Delivery)

variable {n : Nat} {p : SignerTimeline.Population} {d : Policy n} {pool : Pool n}
  {u v start z : State n} {t : Ledger.State n} {x : Loaded} {a : Approval n}
  {xs l r : List (Step p n)} {y : Call n} {allow : EffectAudit.Permits n}
  {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
  {route : Route} {q : Quote n} {req : Accepted} {who : Nat} {delivery : Delivery (p.context who)}

structure Released (x : Loaded) (d : Policy n) (pool : Pool n) (height : Batch n → Nat)
    (base : Snapshot) (start u v : State n) (t : Ledger.State n)
    (xs l r : List (Step p n)) (y : Call n) (allow : EffectAudit.Permits n)
    (route : Route) (a : Approval n) (q : Quote n) (req : Accepted)
    (who : Nat) (delivery : Delivery (p.context who)) : Prop where
  paid : CodeRouteHistory.Payment x d pool u v y route a q req allow xs l
  secure : SharedSafety.Secure xs l r t a.ticket.key req
  earliest : SharedSafety.Earliest l a.ticket.key req who delivery
  used : CredentialBinding.Uses (events xs) who
  signed : Bound x (pool.snapshot a.ticket) route q d.users d.resolve d.approvals
    a.ticket.key req y.inv.ops a p who delivery
  readback : (result x d pool height base start xs).bind (fun final =>
    readRow x.file final (.ofNat (base.state head + (posted start.ledger l).countP routed + 1))) =
    some (.returned (words (record (pool.snapshot a.ticket) q (height (batch y)))))

theorem released (image : Checked x hash dir) (height : Batch n → Nat) (base : Snapshot)
    (initial : Sound pool.market start)
    (ok : PostedHistory.scan (SwapPosted.step d pool) start (posted start.ledger xs) = some z)
    (directory : SharedSafety.Coherent (events xs))
    (audit : SharedSafety.accept d.users start.ledger xs allow = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (router : ∀ key, (d.users key).resolve pool.routerAddress = some CodeSwap.owner)
    (split : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger start.ledger l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) (name : y.inv.entry.name = route.name) (via : route.via = true) :
    ∃ u v a q req who delivery, Released x d pool height base start u v t xs l r y allow route
      a q req who delivery := by
  obtain ⟨shared,accepted⟩ := Bool.and_eq_true_iff.mp audit
  obtain ⟨u,v,a,q,req,_,_,paid,readback⟩ :=
    CodeRoutePosted.payment image height base initial ok accepted split ran active name via
  have secure := SharedSafety.secure directory shared split ran active paid.tag paid.origin
  obtain ⟨who,delivery,early⟩ := secure.first
  have used : CredentialBinding.Uses (events xs) who := by
    obtain ⟨first,last,position,_⟩ := early.2
    left
    refine ⟨.browser delivery,?_⟩
    rw [split,show events (l ++ .invoke y :: r) = events l ++ events r by simp [events],position]
    simp
  have issued := paid.applied.issued
  have address : a.ticket.address = pool.routerAddress := by
    have fixed := paid.fixed
    unfold SwapPosted.Fixed at fixed
    simpa [via] using fixed.1
  have resolution : (d.users a.ticket.key).resolve a.ticket.address = some a.ticket.contract :=
    issued.valid.resolver
  rw [address,router] at resolution
  have owner := (Option.some.inj resolution).symm
  have payload := CodeRouteBinding.payload via paid.applied.quote issued.valid owner
    (paid.applied.entry.trans paid.applied.name)
  refine ⟨u,v,a,q,req,who,delivery,paid,secure,early,used,?_,readback⟩
  refine ⟨paid.replayed,?_,WriterKey.signedBy paid.decoded early.1 (codec who),payload,
    paid.applied.priced⟩
  intro b mem key request
  exact issued.unique mem key (request.trans paid.request.symm)

end SoraSwap.CodeRouteRelease
