/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgePosted
import SoraSwap.BridgeRestart

/-!
Return a retired book to a fixed bridge manager using a separately
verified balance view. The posting model stores inbound message IDs
in cash. Keep the retirement burn list alongside the posting model so
that the next retirement review can check both identifiers.
-/
namespace SoraSwap.BridgeResume
open BridgePosted (Manager State Applied At Checked step)
open BridgeRetirement (Book Trace Permit Item burned messages total)
open BridgeRestart (install)
open PostedHistory (Policy scan posted)
open MultiSigner (Step ledger)

variable {n : Nat} {c : Manager n} {s v z : State n} {b t : Book n}
  {view : Ledger.State n} {d : Policy n} {pop : SignerTimeline.Population}
  {xs : List (Step pop n)} {ps qs : List (Permit n)} {calls : List (Item n)}
  {coin : Ledger.Asset}

def resume (s : State n) (t : Book n) (view : Ledger.State n) : State n :=
  ⟨(install t view).cash,s.entries⟩

def carry (t : Book n) (z : State n) : Book n := {t with cash := z.cash}

theorem opening (same : b.cash = s.cash) :
    BridgeRestart.Ready c.registry c.locals b ↔ BridgePosted.Ready c s := by
  unfold BridgeRestart.Ready
  rw [same]
  rfl

theorem closing :
    BridgeRestart.Ready c.registry c.locals (install t view) ↔
      BridgePosted.Ready c (resume s t view) :=
  opening rfl

theorem handoff (same : b.cash = s.cash) (h : Trace c.registry coin b ps calls t)
    (view : Ledger.State n) :
    let z := resume s t view
    z.entries = s.entries ∧ z.ledger = view ∧ carry t z = install t view ∧
    z.cash.outbound = s.cash.outbound ∧ z.cash.nextNonce = s.cash.nextNonce ∧
    (∀ k, z.cash.locked k + total ps k = s.cash.locked k) ∧
    (∀ i, z.cash.consumed i = true ↔ i ∈ messages ps ∨ s.cash.consumed i = true) ∧
    (carry t z).burns = (burned ps).reverse ++ b.burns := by
  dsimp only
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,h.burns.1⟩ <;> rw [← same]
  · exact h.cash.2.1
  · exact h.cash.2.2.1
  · exact h.cash.2.2.2
  · exact h.consumed.1

/-- The supplied inventory still covers every positive lock. New
    postings can consume fresh messages or advance outbound nonces. -/
structure Preserved (c : Manager n) (t : Book n) (z : State n) : Prop where
  ready : BridgeRestart.Ready c.registry c.locals (carry t z)
  burns : (carry t z).burns = t.burns
  consumed : ∀ i, t.cash.consumed i = true → z.cash.consumed i = true
  outbound : ∀ i r, t.cash.outbound i = some r → z.cash.outbound i = some r
  nonce : ∀ path, t.cash.nextNonce path ≤ z.cash.nextNonce path

theorem start (ready : BridgeRestart.Ready c.registry c.locals (install t view)) :
    Preserved c t (resume s t view) :=
  ⟨ready,rfl,fun _ h => h,fun _ _ h => h,fun _ => Nat.le_refl _⟩

theorem advance {x : MultiSigner.Call n} {a : AssetPermit.Approval n}
    {r : BridgePosted.Route} {actor : Fin n} {i : BridgePosted.Action n}
    (prior : Preserved c t s) (app : Applied d c s x v a r actor i) :
    Preserved c t v := by
  have ready : BridgePosted.Ready c v := app.preserved ((opening rfl).mp prior.ready)
  have next : BridgeRestart.Ready c.registry c.locals (carry t v) := (opening rfl).mpr ready
  cases i with
  | register =>
    rw [app.result] at next ⊢
    exact ⟨next,rfl,prior.consumed,prior.outbound,prior.nonce⟩
  | relay call =>
    have run : Settlement.Run c.registry s.cash [call] v.cash :=
      .cons app.routed.2.2.2.2 (.nil _)
    exact ⟨next,rfl,
      fun j used => (Settlement.monotone run j call.route).1 (prior.consumed j used),
      fun j y found => (Settlement.monotone run j call.route).2.1 y (prior.outbound j y found),
      fun path => Nat.le_trans (prior.nonce path) (Settlement.monotone run call.id path).2.2⟩

theorem preserved (prior : Preserved c t s)
    (ok : scan (step d c) s (posted s.ledger xs) = some z) : Preserved c t z := by
  have result := PostedHistory.preserves (fun u l => Preserved c t u ∧ u.ledger = l)
    (fun _ _ _ _ _ last _ ran one => by
      rw [← last.2] at ran
      obtain ⟨eq,_,_,_,_,app⟩ := BridgePosted.applied ran one
      exact ⟨advance last.1 app,eq⟩) ⟨prior,rfl⟩ ok
  exact result.1

/-- Every prefix of the accepted posting history can be handed back
    to retirement review with the same burn list. Checked also gives
    the approval and ledger effect of each successful nonempty call. -/
theorem verified (initial : BridgeRestart.Ready c.registry c.locals (install t view))
    (ok : scan (step d c) (resume s t view) (posted view xs) = some z) :
    Checked d c (resume s t view) xs z ∧ Preserved c t z ∧
    ∀ l r, xs = l ++ r →
      ∃ v, scan (step d c) (resume s t view) (posted view l) = some v ∧
        scan (step d c) v (posted (ledger view l) r) = some z ∧
        At c (resume s t view) v (ledger view l) ∧ Preserved c t v := by
  have ready : BridgePosted.Ready c (resume s t view) := closing.mp initial
  have checked := BridgePosted.verified (xs := xs) ready ok
  refine ⟨checked,preserved (xs := xs) (start initial) ok,?_⟩
  intro l r split
  obtain ⟨v,left,right,atCut⟩ := checked.every l r split
  exact ⟨v,left,right,atCut,preserved (start initial) left⟩

theorem Preserved.noFinalize (h : Preserved c t z) {i : Nat} (used : t.cash.consumed i = true)
    (other : Settlement.Registry n) (controls : Settlement.Controls n) (auth : Ledger.Admit n)
    (route amount : Nat) (who target : Fin n) :
    Settlement.settle other controls auth z.cash ⟨route,i,amount,.receive who target⟩ = none := by
  simp [Settlement.settle,Settlement.permitted,h.consumed i used]

theorem Preserved.noReissue (h : Preserved c t z) {i : Nat} {out : Settlement.Outbound n}
    (sent : t.cash.outbound i = some out) (other : Settlement.Registry n)
    (controls : Settlement.Controls n) (auth : Ledger.Admit n) (route amount : Nat)
    (who : Fin n) (target : Nat) :
    Settlement.settle other controls auth z.cash ⟨route,i,amount,.send who target⟩ = none := by
  simp [Settlement.settle,Settlement.permitted,h.outbound i out sent]

theorem Preserved.refused (h : Preserved c t z) (other : Settlement.Registry n)
    (asset : Ledger.Asset) (later : List (Item n))
    (duplicate : (∃ i ∈ t.burns, i ∈ burned qs) ∨
      (∃ i, t.cash.consumed i = true ∧ i ∈ messages qs)) :
    BridgeRetirement.review (Settlement.settle other) other asset (carry t z) qs later =
      (carry t z,false) := by
  apply BridgeRetirement.refused.mpr
  refine ⟨rfl,Option.eq_none_iff_forall_not_mem.mpr ?_⟩
  intro result pass
  have fresh := BridgeRetirement.trace pass
  rcases duplicate with ⟨i,old,new⟩|⟨i,used,new⟩
  · exact fresh.burns.2.2 i new (h.burns.symm ▸ old)
  · exact Bool.false_ne_true ((fresh.consumed.2.2 i new).symm.trans (h.consumed i used))

/-- A prior retirement cannot be repeated under another route or
    registry, even after intervening signed postings. -/
theorem Preserved.noReplay {first : Settlement.Registry n} (h : Preserved c t z)
    (trace : Trace first coin b ps calls t) (other : Settlement.Registry n)
    (asset : Ledger.Asset) (later : List (Item n))
    (duplicate : (∃ i ∈ burned ps, i ∈ burned qs) ∨ (∃ i ∈ messages ps, i ∈ messages qs)) :
    BridgeRetirement.review (Settlement.settle other) other asset (carry t z) qs later =
      (carry t z,false) := by
  apply h.refused
  rcases duplicate with ⟨i,old,new⟩|⟨i,old,new⟩
  · left
    refine ⟨i,?_,new⟩
    rw [trace.burns.1]
    exact List.mem_append_left _ (List.mem_reverse.mpr old)
  · exact .inr ⟨i,(trace.consumed.1 i).mpr (.inl old),new⟩

end SoraSwap.BridgeResume
