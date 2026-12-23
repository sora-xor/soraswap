/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteApproval
import SoraSwap.SwapPosted

/-!
Instantiate the image result at each successful routed payment in an
audited swap history. Preserve the ledger and bin cursor on either side
of the payment, the position of the releasing message and the permits.
-/
namespace SoraSwap.CodeRouteHistory
open PostedHistory (Policy batch scan posted)
open SwapPosted (Pool Fixed At item step)
open SwapHistory (State Sound)
open SwapIntent (Route Quote)
open CodeRouteApproval (Replay replay proposal expected record)
open CodeRoutePool (Snapshot Ready Child)
open CodePolicy (Loaded)
open MultiSigner (Step Call ledger)
open SignerTimeline (Before)
open AssetPermit (Approval)

variable {n : Nat} {p : SignerTimeline.Population} {d : Policy n} {pool : Pool n}
  {u v start z : State n} {t : Ledger.State n} {x : Loaded}
  {xs l r : List (Step p n)} {y : Call n} {allow : EffectAudit.Permits n}
  {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}

structure Payment (x : Loaded) (d : Policy n) (pool : Pool n) (u v : State n)
    (y : Call n) (route : Route) (a : Approval n) (q : Quote n) (req : CanonicalRequest.Accepted)
    (allow : EffectAudit.Permits n) (xs l : List (Step p n)) : Prop where
  fixed : Fixed pool route a.ticket
  applied : SwapContinuity.Applied (pool.policy d) u (item (batch y) a) v a route q
  tag : y.tag = some (a.ticket.key,req)
  request : a.ticket.request = req.val
  decoded : WriterBody.decode d.users a.ticket.key req.val.body = some (WriterBody.input a.ticket)
  replayed : Replay x (pool.snapshot a.ticket) route q y.inv.ops
  permitted : allow a.ticket.key req.val = some y.inv.ops
  origin : SpendAudit.Origin a.ticket.key l req
  protectedKey : ∀ j, ¬Before (MultiSigner.events xs) j (.key a.ticket.key)
  committed : ∀ e child address, Snapshot (pool.snapshot a.ticket) e q.trader address →
    Ready (pool.snapshot a.ticket) e → Child (pool.snapshot a.ticket) address child →
    ∀ s height depth,
      CodeRouteLedger.commit y.inv.auth u.ledger s
        (proposal x (pool.snapshot a.ticket) route q e child s height depth) =
          (v.ledger, CodeRouteRecord.commit s (record (pool.snapshot a.ticket) q height))

structure Checked (x : Loaded) (d : Policy n) (pool : Pool n) (start : State n)
    (xs : List (Step p n)) (z : State n) (allow : EffectAudit.Permits n) : Prop where
  continuity : SwapPosted.Checked d pool start xs z
  each : ∀ l y r t, xs = l ++ .invoke y :: r →
    Ledger.run y.inv.auth (ledger start.ledger l) y.inv.ops = some t → y.inv.ops ≠ [] →
    ∀ route : Route, y.inv.entry.name = route.name → route.via = true →
    ∃ u v a q req, scan (step d pool) start (posted start.ledger l) = some u ∧
      step d pool u (batch y) = some v ∧ scan (step d pool) v (posted t r) = some z ∧
      At pool start u (ledger start.ledger l) ∧ At pool start v t ∧
      Payment x d pool u v y route a q req allow xs l
  distinct : ∀ front middle back y w,
    EffectAudit.batches start.ledger (SignerAudit.inputs xs) = front ++ y :: middle ++ w :: back →
    EffectAudit.message p.sha y ≠ EffectAudit.message p.sha w

theorem verified (image : CodeRouteTable.Checked x hash dir) (history : CodeRouteRecord.Checked x.file)
    (initial : Sound pool.market start)
    (ok : scan (step d pool) start (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true) :
    Checked x d pool start xs z allow := by
  have continuity := SwapPosted.verified initial ok
  refine ⟨continuity,?_,fun _ _ _ _ _ split => EffectAudit.distinct audit split⟩
  intro l y r t split ran active route name via
  obtain ⟨u,v,a,r',q,first,one,last,before,after,approved,fixed,app⟩ :=
    continuity.each l y r t split ran active
  have other : y.inv.entry.name = r'.name := app.name
  have eq := (SwapIntent.named route).symm.trans
    ((congrArg SwapIntent.route (name.symm.trans other)).trans (SwapIntent.named r'))
  cases eq
  obtain ⟨req,tag,request,_,decoded⟩ := WriterBody.recovered approved
  obtain ⟨k,msg,seen,permit,origin,protectedKey⟩ := EffectAudit.atCall audit split ran active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans tag))
  have code : Replay x (pool.snapshot a.ticket) route q y.inv.ops :=
    replay image history via app.quote app.ordered
  refine ⟨u,v,a,q,msg,first,one,last,before,after,fixed,app,seen,request,decoded,code,permit,
    origin,protectedKey,?_⟩
  intro e child address snap ready link s height depth
  rw [CodeRouteLedger.commit,code.execution snap ready link,before.2.2,after.2.2,ran]
  rfl

end SoraSwap.CodeRouteHistory
