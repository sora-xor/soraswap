/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteBundle
import SoraSwap.CodeRouteHistory
import SoraSwap.CodeRouteMirrorHistory

/-!
Read a routed payment back from the end of a checked interval. Count
only posted router calls in the prefix. Direct pool swaps may change
the bin and ledger snapshots but never occupy a router history slot.
-/
namespace SoraSwap.CodeRoutePosted
open PostedHistory (Policy Batch batch scan posted lookup Approved)
open SwapPosted (Pool At step)
open SwapHistory (State Sound)
open SwapIntent (Route Quote)
open CodeRouteApproval (record)
open CodeRouteMirror (Snapshot readHead readRow written words)
open CodeRouteRecord (Input head)
open CodeRouteBundle (Checked)
open CodePolicy (Loaded)
open MultiSigner (Step Call ledger)
open AssetPermit (Approval)

variable {n : Nat} {p : SignerTimeline.Population} {d : Policy n} {pool : Pool n}
  {u v start z : State n} {t : Ledger.State n} {x : Loaded} {a : Approval n}
  {xs l r : List (Step p n)} {y : Call n} {allow : EffectAudit.Permits n}
  {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
  {b : Batch n} {bs : List (Batch n)} {route : Route} {q : Quote n}

def routed (b : Batch n) := (SwapIntent.route b.name).any Route.via

def line (d : Policy n) (pool : Pool n) (height : Batch n → Nat) (b : Batch n) :
    Option Input := do
  let a ← lookup d b
  let r ← SwapIntent.route b.name
  guard r.via
  let venue := pool.snapshot a.ticket
  let q ← SwapIntent.price venue r d.users d.resolve a.ticket
  return record venue q (height b)

def rows (d : Policy n) (pool : Pool n) (height : Batch n → Nat) (bs : List (Batch n)) :=
  bs.filterMap (line d pool height)

theorem selected (height : Batch n → Nat) (approval : Approved d b a) (name : b.name = route.name)
    (priced : SwapIntent.price (pool.snapshot a.ticket) route d.users d.resolve a.ticket = some q) :
    line d pool height b = if route.via then some (record (pool.snapshot a.ticket) q (height b))
      else none := by
  simp only [line,PostedHistory.lookup_iff.mpr approval,name,SwapIntent.named,Option.bind_eq_bind,
    Option.bind_some,priced]
  cases route <;> rfl

theorem length (height : Batch n → Nat) (initial : Sound pool.market start)
    (ok : scan (step d pool) start bs = some z) :
    (rows d pool height bs).length = bs.countP routed := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨next,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,r,q,approved,_,applied⟩ := SwapPosted.applied initial first
    have after := (SwapHistory.preserved initial (applied.extend initial .first)).1
    have name : b.name = r.name := applied.name
    have hit := selected (q := q) height approved name applied.quote
    have via : routed b = r.via := by simp [routed,name,SwapIntent.named]
    have tail := ih after rest
    unfold rows at *
    cases h : r.via <;> simp [hit,via,h,tail]

def result (x : Loaded) (d : Policy n) (pool : Pool n) (height : Batch n → Nat)
    (base : Snapshot) (start : State n) (xs : List (Step p n)) :=
  written x.file base (rows d pool height (posted start.ledger xs))

theorem counter (image : Checked x hash dir) (height : Batch n → Nat) (base : Snapshot)
    (initial : Sound pool.market start)
    (ok : scan (step d pool) start (posted start.ledger xs) = some z) :
    (result x d pool height base start xs).bind (readHead x.file) =
      some [base.state head + (posted start.ledger xs).countP routed] := by
  rw [result,image.mirrors.bound.headAfter image.history,length height initial ok]

theorem payment (image : Checked x hash dir) (height : Batch n → Nat) (base : Snapshot)
    (initial : Sound pool.market start)
    (ok : scan (step d pool) start (posted start.ledger xs) = some z)
    (audit : EffectAudit.accept d.users start.ledger xs allow = true)
    (split : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger start.ledger l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) (name : y.inv.entry.name = route.name) (via : route.via = true) :
    ∃ u v a q req, At pool start u (ledger start.ledger l) ∧ At pool start v t ∧
      CodeRouteHistory.Payment x d pool u v y route a q req allow xs l ∧
      (result x d pool height base start xs).bind (fun final =>
        readRow x.file final (.ofNat (base.state head + (posted start.ledger l).countP routed + 1))) =
        some (.returned (words (record (pool.snapshot a.ticket) q (height (batch y))))) := by
  have history := CodeRouteHistory.verified image.routes image.history initial ok audit
  obtain ⟨u,v,a,q,req,first,_,_,before,after,paid⟩ := history.each l y r t split ran active route name via
  refine ⟨u,v,a,q,req,before,after,paid,?_⟩
  have approved : Approved d (batch y) a := by
    refine ⟨a.ticket.key,req.val,?_,paid.applied.entry,?_⟩
    · simp [batch,paid.tag]
    have raw := paid.request
    rw [← raw]
    exact paid.applied.issued
  have hit := selected (q := q) height approved (show (batch y).name = route.name from name)
    paid.applied.quote
  rw [ite_eq_left via] at hit
  rw [result,PostedHistory.occurrence split ran active,← length height initial first]
  unfold rows
  rw [List.filterMap_append,List.filterMap_cons,hit]
  exact image.mirrors.bound.readBack image.history base _ _ _

end SoraSwap.CodeRoutePosted
