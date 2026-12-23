/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRoutePosted
import SoraSwap.PrivateCount

/-!
A zero-based router record ordinal identifies exactly one successful
nonempty invocation in the complete execution. Observations, failed
calls, empty batches and direct swaps do not advance this counter.
The result holds before imposing the swap and signer audit premises.
-/
namespace SoraSwap.CodeRouteOrigin
open PostedHistory (posted batch)
open CodeRoutePosted (routed)
open MultiSigner (Step Call ledger)
open SwapIntent (Route)
open Ledger (State)

variable {n : Nat} {p : SignerTimeline.Population} {s t t' : State n}
  {xs l r l' r' : List (Step p n)} {y y' : Call n} {route route' : Route} {k : Nat}

theorem routed_iff (y : Call n) :
    routed (batch y) = true ↔ ∃ route : Route, y.inv.entry.name = route.name ∧ route.via = true := by
  rw [routed,Option.any_eq_true]
  constructor
  · rintro ⟨a,found,via⟩
    unfold SwapIntent.route at found
    have hit := List.find?_some found
    exact ⟨a,(of_decide_eq_true hit).symm,via⟩
  · rintro ⟨a,name,via⟩
    exact ⟨a,by rw [batch]; simp only [name,SwapIntent.named],via⟩

theorem exists_at (inside : k < (posted s xs).countP routed) :
    ∃ l y r t, ∃ route : Route, xs = l ++ .invoke y :: r ∧
      Ledger.run y.inv.auth (ledger s l) y.inv.ops = some t ∧ y.inv.ops ≠ [] ∧
      y.inv.entry.name = route.name ∧ route.via = true ∧ (posted s l).countP routed = k := by
  induction xs generalizing s k with
  | nil => exact False.elim (Nat.not_lt_zero k inside)
  | cons x tail ih =>
    rw [show x :: tail = [x] ++ tail from rfl,PostedHistory.append,List.countP_append] at inside
    by_cases first : k < (posted s [x]).countP routed
    · rcases PrivateCount.single s x with empty | ⟨call,t,rfl,ran,active,one⟩
      · rw [empty,List.countP_nil] at first; omega
      rw [one,List.countP_cons,List.countP_nil] at first
      split at first
      · rename_i hit
        obtain ⟨a,name,via⟩ := (routed_iff call).mp hit
        exact ⟨[],call,tail,t,a,rfl,ran,active,name,via,show 0 = k by omega⟩
      · omega
    · have later : k - (posted s [x]).countP routed <
          (posted (ledger s [x]) tail).countP routed := by omega
      obtain ⟨l,y,r,t,a,cut,ran,active,name,via,index⟩ := ih later
      refine ⟨[x] ++ l,y,r,t,a,by simp [cut],?_,active,name,via,?_⟩
      · rw [SharedSeries.ledger_append]; exact ran
      · rw [PostedHistory.append,List.countP_append,index]; omega

theorem index_lt (cut : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger s l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) (name : y.inv.entry.name = route.name) (via : route.via = true) :
    (posted s l).countP routed < (posted s xs).countP routed := by
  have hit := (routed_iff y).mpr ⟨route,name,via⟩
  rw [PostedHistory.occurrence cut ran active,List.countP_append,List.countP_cons,ite_eq_left hit]
  omega

/-- Extending the prefix past this invocation strictly increases the
    ordinal, even if the next invocation has the same operands and tag. -/
theorem earlier (cut : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger s l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) (name : y.inv.entry.name = route.name) (via : route.via = true)
    (cut' : xs = l' ++ .invoke y' :: r') (lt : l.length < l'.length) :
    (posted s l).countP routed < (posted s l').countP routed := by
  rcases List.append_eq_append_iff.mp (cut.symm.trans cut') with
    ⟨extra,more,rest⟩ | ⟨extra,more,_⟩
  · cases extra with
    | nil => simp [more] at lt
    | cons first tail =>
      have same := (List.cons.inj rest).1
      subst first
      exact index_lt more ran active name via
  · rw [more,List.length_append] at lt
    omega

theorem unique (cut : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger s l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) (name : y.inv.entry.name = route.name) (via : route.via = true)
    (index : (posted s l).countP routed = k)
    (cut' : xs = l' ++ .invoke y' :: r')
    (ran' : Ledger.run y'.inv.auth (ledger s l') y'.inv.ops = some t')
    (active' : y'.inv.ops ≠ []) (name' : y'.inv.entry.name = route'.name) (via' : route'.via = true)
    (index' : (posted s l').countP routed = k) :
    l = l' ∧ y = y' ∧ r = r' ∧ t = t' ∧ route = route' := by
  have left := earlier cut ran active name via cut'
  have right := earlier cut' ran' active' name' via' cut
  have position : l.length = l'.length := by omega
  obtain ⟨rfl,steps⟩ := List.append_inj (cut.symm.trans cut') position
  obtain ⟨same,tail⟩ := List.cons.inj steps
  cases Step.invoke.inj same
  have named := congrArg SwapIntent.route (name.symm.trans name')
  rw [SwapIntent.named,SwapIntent.named] at named
  exact ⟨rfl,rfl,tail,Option.some.inj (ran.symm.trans ran'),Option.some.inj named⟩

end SoraSwap.CodeRouteOrigin
