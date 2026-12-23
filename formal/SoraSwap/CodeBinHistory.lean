/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinReplay
import SoraSwap.SwapPosted

/-!
Derive the prices for every live bin from the accepted pool cache,
including bins skipped by a particular swap. Prices use physical bin
IDs. Cursor and trading direction may change between payments.
-/
namespace SoraSwap.CodeBinHistory
open CodeBinOffer (Scales Prices physical)
open CodeBinEval (Host)
open CodeBinReplay (Matching Confirmed)
open CodeBinBundle (Checked)
open CodeImage (File)
open MultiSigner (Step Call ledger)
open PostedHistory (Policy batch posted)
open SwapHistory (State Market Sound)
open SwapIntent (Venue Route Quote)
open SwapPosted (Pool At Fixed item)
open BinCache (orient keysFor)

variable {n : Nat} {e : Host} {m : Market n} {s start u v : State n}
  {x : Venue n} {d : Policy n} {pool : Pool n} {p : SignerTimeline.Population}
  {xs l r : List (Step p n)} {y : Call n} {t : Ledger.State n}
  {route : Route} {a : AssetPermit.Approval n} {q : Quote n} {f : File}

theorem stable (hist : SwapHistory.History m start s) : s.cache.step = start.cache.step := by
  induction hist with
  | first => rfl
  | outside _ _ _ _ _ ih | move _ _ ih | swap _ _ _ _ _ _ ih => exact ih

theorem oriented (base : Bool) (k : Int) (ids : List Int) :
    k ∈ keysFor base ids ↔ orient base k ∈ ids := by
  cases base <;> simp [keysFor,BinIndex.reflect,orient] <;> grind

theorem prices (sound : Sound m s) (agree : SwapContinuity.Fresh m s x) :
    Prices x.pool s.cache.step := by
  intro k live
  have view := agree.market.snapshot.view
  have ids : x.pool.ids = keysFor x.base m.live := view.ids
  have present : orient x.base k ∈ m.live := (oriented _ _ _).mp (ids ▸ live)
  obtain ⟨price,hit⟩ := Option.isSome_iff_exists.mp
    ((sound.index.members (orient x.base k)).mpr present)
  have stored : (x.pool.read (orient x.base (orient x.base k))).price = price :=
    view.snapshot _ _ hit
  have twice : orient x.base (orient x.base k) = k := by cases x.base <;> simp [orient]
  rw [twice] at stored
  rw [stored]
  exact sound.index.prices _ _ hit

theorem matching (sc : Scales e pool.terms)
    (prior : At pool start u t) (fixed : Fixed pool route a.ticket)
    (fresh : SwapContinuity.Fresh pool.market u (pool.snapshot a.ticket)) :
    Matching e (pool.snapshot a.ticket).pool start.cache.step := by
  refine ⟨?_,?_,fresh.valid prior.2.1⟩
  · rw [fixed.2.2.1]
    exact sc
  · rw [← stable prior.1]
    exact prices prior.2.1 fresh

structure Replayed (f : File) (e : Host) (pool : Pool n) (start : State n)
    (d : Policy n) (u v : State n) (a : AssetPermit.Approval n) (route : Route)
    (q : Quote n) (y : Call n) (l : List (Step p n)) (t : Ledger.State n) : Prop where
  before : At pool start u (ledger start.ledger l)
  after : At pool start v t
  fixed : Fixed pool route a.ticket
  approved : PostedHistory.Approved d (batch y) a
  applied : SwapContinuity.Applied (pool.policy d) u (item (batch y) a) v a route q
  ready : Matching e (pool.snapshot a.ticket).pool start.cache.step
  replay : ∃ trace, Confirmed f e (pool.snapshot a.ticket).pool start.cache.step
    q.amount q.minimum q.used q.paid route.full trace
  settled : SwapIntent.Settlement (pool.snapshot a.ticket) route q (ledger start.ledger l) t

theorem each (image : Checked f) (sc : Scales e pool.terms) {z : State n}
    (initial : Sound pool.market start)
    (scan : PostedHistory.scan (SwapPosted.step d pool) start (posted start.ledger xs) = some z)
    (split : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger start.ledger l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) :
    ∃ u v a route q, Replayed f e pool start d u v a route q y l t := by
  obtain ⟨u,v,a,route,q,_,_,_,prior,after,approved,fixed,ap⟩ :=
    (SwapPosted.verified initial scan).each l y r t split ran active
  have ready := matching sc prior fixed ap.fresh
  refine ⟨u,v,a,route,q,prior,after,fixed,approved,ap,ready,
    (CodeBinReplay.equivalent image ready).mpr ap.priced.executed,?_⟩
  rw [← prior.2.2,← after.2.2]
  exact ap.settled

end SoraSwap.CodeBinHistory
