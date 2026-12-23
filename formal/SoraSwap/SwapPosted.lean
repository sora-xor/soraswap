/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory
import SoraSwap.SwapContinuity

/-!
An interval of direct and routed swaps for one pool. Compare the actual
admitted ledger with replay under the market admission function. That
function need not be the same for the two runs, or on consecutive calls.
-/
namespace SoraSwap.SwapPosted
open PostedHistory (Policy Batch Approved lookup lookup_iff batch scan posted)
open SwapHistory (State Market Sound History)
open SwapIntent (Venue Route)
open SwapContinuity (Item Applied)
open AssetPermit (Approval)
open AssetIntent (Ticket)
open MultiSigner (Step Call ledger)

deriving instance DecidableEq for SwapArithmetic.Config

structure Pool (n : Nat) where
  market : Market n
  poolAddress : String
  routerAddress : String
  router : Fin n
  terms : SwapArithmetic.Config
  impact : Nat
  limit : Nat
  snapshot : Ticket → Venue n

variable {n : Nat} {pop : SignerTimeline.Population} {d : Policy n} {pool : Pool n}
  {u v start z : State n} {s t : Ledger.State n}
  {x : Call n} {xs : List (Step pop n)} {b : Batch n}

def Pool.policy (pool : Pool n) (d : Policy n) : SwapContinuity.Policy n :=
  ⟨d.network,d.users,AssetSignatures.all,d.resolve,pool.snapshot,d.approvals,pool.market⟩

/-- Only the side of the trade can change in the config. Compare the
    fee, both scales and minimums, liquidity cap, impact and step budget. -/
def Fixed (pool : Pool n) (r : Route) (t : Ticket) : Prop :=
  let v := pool.snapshot t
  t.address = (if r.via then pool.routerAddress else pool.poolAddress) ∧
  v.router = pool.router ∧ v.pool.cfg = {pool.terms with baseInput := v.base} ∧
  v.pool.impactCap = pool.impact ∧ v.pool.limit = pool.limit

instance (pool : Pool n) (r : Route) (t : Ticket) : Decidable (Fixed pool r t) := by
  unfold Fixed
  infer_instance

def item (b : Batch n) (a : Approval n) : Item n :=
  ⟨b.name,a.ticket.key,a.ticket.request,b.ops⟩

def step (d : Policy n) (pool : Pool n) (u : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← SwapIntent.route b.name
  if Fixed pool r a.ticket then
    SwapContinuity.step (pool.policy d) u (item b a)
  else none

theorem same_run {ops : List (Ledger.Op n)} {auth other : Ledger.Admit n} {t' : Ledger.State n}
    (left : Ledger.run auth s ops = some t) (right : Ledger.run other s ops = some t') :
    t = t' := by
  induction ops generalizing s with
  | nil => cases left; cases right; rfl
  | cons o ops ih =>
    obtain ⟨m,one,rest⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨m',one',rest'⟩ := Option.bind_eq_some_iff.mp right
    have first := (Ledger.exact_step one).1
    have second := (Ledger.exact_step one').1
    unfold Ledger.step at one one'
    rw [first] at one
    rw [second] at one'
    cases Option.some.inj (one.symm.trans one')
    exact ih rest rest'

theorem applied (initial : Sound pool.market u) (ok : step d pool u b = some v) :
    ∃ a r q, Approved d b a ∧ Fixed pool r a.ticket ∧
      Applied (pool.policy d) u (item b a) v a r q := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,route,pass⟩ := Option.bind_eq_some_iff.mp rest
  split at pass
  · rename_i fixed
    obtain ⟨a',r',q,ap⟩ := SwapContinuity.applied initial pass
    have approved := lookup_iff.mp look
    obtain ⟨k,req,_,_,issued⟩ := approved
    obtain ⟨mem,key,request⟩ := ap.issued.record
    have eq := issued.unique mem (key.trans issued.record.2.1) (request.trans issued.record.2.2)
    subst a'
    have name : b.name = r'.name := ap.name
    rw [name,SwapIntent.named] at route
    cases route
    exact ⟨a,r,q,lookup_iff.mp look,fixed,ap⟩
  · contradiction

def At (pool : Pool n) (start u : State n) (s : Ledger.State n) : Prop :=
  History pool.market start u ∧ Sound pool.market u ∧ u.ledger = s

theorem advance (d : Policy n) (pool : Pool n) (start : State n) (initial : Sound pool.market start)
    (u v : State n) (x : Call n) (s t : Ledger.State n)
    (prior : At pool start u s) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth s x.inv.ops = some t)
    (ok : step d pool u (batch x) = some v) : At pool start v t := by
  obtain ⟨hist,sound,rfl⟩ := prior
  obtain ⟨_,_,_,_,_,ap⟩ := applied sound ok
  have next := ap.extend sound hist
  exact ⟨next,(SwapHistory.preserved initial next).1,same_run ap.ledger ran⟩

structure Checked (d : Policy n) (pool : Pool n) (start : State n)
    (xs : List (Step pop n)) (z : State n) : Prop where
  closing : At pool start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d pool) start (posted start.ledger l) = some v ∧
      scan (step d pool) v (posted (ledger start.ledger l) r) = some z ∧
      At pool start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route q, scan (step d pool) start (posted start.ledger l) = some u ∧
      step d pool u (batch x) = some v ∧ scan (step d pool) v (posted t r) = some z ∧
      At pool start u (ledger start.ledger l) ∧ At pool start v t ∧
      Approved d (batch x) a ∧ Fixed pool route a.ticket ∧
      Applied (pool.policy d) u (item (batch x) a) v a route q

theorem verified (initial : Sound pool.market start)
    (ok : scan (step d pool) start (posted start.ledger xs) = some z) :
    Checked d pool start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d pool) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At pool start) (advance d pool start initial)
      ⟨.first,initial,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    obtain ⟨a,route,q,issued,fixed,ap⟩ := applied (keep first).2.1 one
    exact ⟨u,v,a,route,q,first,one,last,keep first,
      advance d pool start initial _ _ _ _ _ (keep first) active ran one,issued,fixed,ap⟩

end SoraSwap.SwapPosted
