/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingRoute

/-! Reconstruct the entire journey through a specified transfer unit.
This gives both a unique introduction and a unique final disposition. -/
namespace SoraSwap.FundingPassage
open FundingPorts (Port Start Finish Cross Local Outlet Inlet)
open FundingRoute (Travel Journey route root forward reverse)
open FundingJournal (Journal)
open FundingPath (walk)
open Ledger (Asset State Op)

variable {n : Nat} {s t : State n} {a : Asset} {xs : List (Op n)}
  {x x' u v y y' : Port n} {i j : Fin n} {b k q : Nat}

theorem join (first : Travel s t xs a x u) (link : Cross xs a u v)
    (second : Travel s t xs a v y) : Travel s t xs a x y := by
  induction first with
  | one edge => exact .more edge link second
  | more edge via _ ih => exact .more edge via (ih link)

structure Through (s t : State n) (xs : List (Op n)) (a : Asset)
    (u v x y : Port n) : Prop where
  first : Start s xs a x
  before : Travel s t xs a x u
  transfer : Cross xs a u v
  after : Travel s t xs a v y
  last : Finish t xs a y

theorem Through.journey (h : Through s t xs a u v x y) : Journey s t xs a x y :=
  ⟨h.first,join h.before h.transfer h.after,h.last⟩

theorem Through.unique (hist : Journal s t xs)
    (one : Through s t xs a u v x y) (two : Through s t xs a u v x' y') :
    x = x' ∧ y = y' :=
  ⟨(reverse hist a).unique one.before.reverse one.first two.before.reverse two.first,
    (forward hist a).unique one.after one.last two.after two.last⟩

def inspect (s t : State n) (xs : List (Op n)) (a : Asset) (u v : Port n) :
    Option (Port n × Port n) := do
  guard (FundingRoute.across xs a false u = some v)
  let x ← walk (FundingRoute.traceBack s xs a) (FundingRoute.across xs a true) (xs.length+2) u
  let y ← walk (FundingRoute.spend s t xs a) (FundingRoute.across xs a false) (xs.length+2) v
  return (x,y)

theorem through (hist : Journal s t xs) (edge : Cross xs a u v) :
    ∃ x y, Through s t xs a u v x y ∧ inspect s t xs a u v = some (x,y) ∧
      route s t xs a x = some y ∧ root s t xs a y = some x := by
  obtain ⟨debit,credit⟩ := edge.valid (s := s) (t := t)
  obtain ⟨x,early,first⟩ := (reverse hist a).existsPath debit (Nat.lt_succ_self _)
  obtain ⟨y,late,last⟩ := (forward hist a).existsPath credit (Nat.lt_succ_self _)
  have routeOK : Through s t xs a u v x y := ⟨first,early.reverse,edge,late,last⟩
  refine ⟨x,y,routeOK,?_,routeOK.journey.computed hist⟩
  simp [inspect,guard,(FundingRoute.transfer edge).1,(reverse hist a).replay early first (Nat.lt_succ_of_le debit.bound),
    (forward hist a).replay late last (show xs.length+1-FundingPorts.time 0 v < xs.length+2 by omega)]

theorem transfer (hist : Journal s t xs)
    (posted : xs[b]? = some (⟨a,.transfer i j q⟩ : Op n)) (small : k < q) :
    let u : Port n := (i,.row b k)
    let v : Port n := (j,.row b k)
    ∃ x y, Through s t xs a u v x y ∧ inspect s t xs a u v = some (x,y) ∧
      route s t xs a x = some y ∧ root s t xs a y = some x :=
  through hist (.move posted small)

theorem bijective (hist : Journal s t xs) :
    (route s t xs a x = some y ↔ root s t xs a y = some x) ∧
    ((∃ z, route s t xs a x = some z) ↔ Start s xs a x) ∧
    ((∃ z, root s t xs a y = some z) ↔ Finish t xs a y) := by
  refine ⟨(FundingRoute.routed hist).trans (FundingRoute.rooted hist).symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨z,h⟩; exact ((FundingRoute.routed hist).mp h).initial
  · intro h
    obtain ⟨z,j⟩ := FundingRoute.traversed hist h
    exact ⟨z,(j.computed hist).1⟩
  · rintro ⟨z,h⟩; exact ((FundingRoute.rooted hist).mp h).last
  · intro h
    obtain ⟨z,j⟩ := FundingRoute.traced hist h
    exact ⟨z,(j.computed hist).2⟩

theorem linked (ok : FundingRoute.across xs a false u = some v) : Cross xs a u v := by
  obtain ⟨who,p⟩ := u
  cases p with
  | boundary => contradiction
  | row i k =>
    cases hit : xs[i]? with
    | none => simp [FundingRoute.across,hit] at ok
    | some item =>
      obtain ⟨coin,act⟩ := item
      cases act <;> simp [FundingRoute.across,hit,Option.bind_eq_some_iff] at ok
      simp [guard] at ok
      obtain ⟨⟨rfl,bound,rfl⟩,rfl⟩ := ok
      exact .move hit bound

theorem inspected (hist : Journal s t xs) :
    inspect s t xs a u v = some (x,y) ↔ Through s t xs a u v x y := by
  constructor
  · intro found
    have link : FundingRoute.across xs a false u = some v := by
      by_cases eq : FundingRoute.across xs a false u = some v
      · exact eq
      · simp [inspect,Option.bind_eq_some_iff,guard,eq] at found
    obtain ⟨_,_,story,ok,_⟩ := through hist (linked link)
    cases Option.some.inj (ok.symm.trans found)
    exact story
  · intro story
    obtain ⟨_,_,other,ok,_⟩ := through hist story.transfer
    obtain ⟨rfl,rfl⟩ := Through.unique hist story other
    exact ok

end SoraSwap.FundingPassage
