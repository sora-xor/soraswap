/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeHistory

/-!
Exact signed queued supply and reserves across all bridge writes, with
no ledger application assumption. Totals are grouped by the final catalog.
-/
namespace SoraSwap.BridgePublic
open Settlement (localFlow foreignFlow)

variable {n : Nat} {s t u : View n} {e : Event n} {es : List (Event n)}
  {r i j : Nat} {a x : Fin n} {q z : Int}

structure Totals (s t u : View n) (es : List (Event n)) : Prop where
  localBalance : ∀ k,
    t.locked k + ((es.filterMap Event.call).map (localFlow u.catalog k false)).sum =
    s.locked k + ((es.filterMap Event.call).map (localFlow u.catalog k true)).sum
  supply : ∀ c,
    t.supply c + ((es.filterMap Event.call).map (foreignFlow u.catalog c true)).sum =
    s.supply c + ((es.filterMap Event.call).map (foreignFlow u.catalog c false)).sum

theorem Send.totals (h : Send s t a r i j q z) (ready : Ready s) (later : Permanent t u) :
    Totals s t u [.send a r i j q z] := by
  have now := ready.resolve h.active.1 h.toPermanent
  have endRow := ((Step.send h).ready ready).resolve now.present later
  have amount := h.safe.2
  constructor
  · intro k
    have key : u.catalog.key r = t.key r := endRow.key
    simp [Event.call,localFlow,Settlement.Call.outgoing,key]
    by_cases same : k = t.key r
    · subst k
      have home := endRow.localKey
      rw [endRow.key] at home
      rw [h.lock,now.key]
      rw [now.key] at home
      simp only [home,true_and]
      split <;> omega
    simp [same,h.reserves _ same]
  · intro c
    have asset : u.catalog.asset (u.catalog.key r) = t.coin r := endRow.asset
    have home : u.catalog.homeDomain (u.catalog.key r) = 0 ↔ t.home (t.key r) = 0 :=
      endRow.localKey
    simp [Event.call,foreignFlow,Settlement.Call.outgoing,asset,home,h.supplies]
    split <;> omega

theorem Receive.totals (h : Receive s t a r i x q) (ready : Ready s) (later : Permanent t u) :
    Totals s t u [.receive a r i x q] := by
  have now := ready.resolve h.active.1 h.toPermanent
  have endRow := ((Step.receive h).ready ready).resolve now.present later
  have amount := h.safe.2
  constructor
  · intro k
    have key : u.catalog.key r = t.key r := endRow.key
    simp [Event.call,localFlow,Settlement.Call.outgoing,key]
    by_cases same : k = t.key r
    · subst k
      have home := endRow.localKey
      rw [endRow.key] at home
      rw [h.lock,now.key]
      rw [now.key] at home
      simp only [home,true_and]
      split <;> omega
    simp [same,h.reserves _ same]
  · intro c
    have asset : u.catalog.asset (u.catalog.key r) = t.coin r := endRow.asset
    have home : u.catalog.homeDomain (u.catalog.key r) = 0 ↔ t.home (t.key r) = 0 :=
      endRow.localKey
    simp [Event.call,foreignFlow,Settlement.Call.outgoing,asset,home,h.supplies]
    split <;> omega

theorem Step.totals (step : Step s t e) (ready : Ready s) (later : Permanent t u) :
    Totals s t u [e] := by
  cases step <;> rename_i h
  all_goals first | exact h.totals ready later | constructor <;> simp [List.filterMap_cons,Event.call,h.reserves,h.supplies]

theorem Trace.totals (h : Trace s es t) (ready : Ready s) (later : Permanent t u) :
    Totals s t u es := by
  induction h with
  | nil => constructor <;> simp
  | @cons s m t e es head tail ih =>
    have step := head.totals ready (tail.permanent.trans later)
    have rest := ih (head.ready ready) later
    rw [show e :: es = [e] ++ es from rfl]
    constructor
    · intro k
      have one := step.localBalance k
      have many := rest.localBalance k
      rw [List.filterMap_append,List.map_append,List.map_append,List.sum_append,List.sum_append]
      omega
    · intro c
      have one := step.supply c
      have many := rest.supply c
      rw [List.filterMap_append,List.map_append,List.map_append,List.sum_append,List.sum_append]
      omega

theorem Init.limit {v : View n} {b g : Fin n} {c : Ledger.Asset}
    (init : Init v s a c b q x g) (h : Trace s es t) (k : Nat) :
    ((es.filterMap Event.call).map (localFlow t.catalog k false)).sum ≤
      ((es.filterMap Event.call).map (localFlow t.catalog k true)).sum := by
  have eq := (h.totals init.ready (Trace.nil.permanent)).localBalance k
  rw [(init.reserve k).1] at eq
  have floor := (h.ready init.ready).locked k
  omega

end SoraSwap.BridgePublic
