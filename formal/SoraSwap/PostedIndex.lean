/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedLeg

/-!
An index in the committed journal identifies a step and an operation
inside it. Earlier successful calls contribute every one of their legs,
regardless of repeated values, observations or intervening failed calls.
-/
namespace SoraSwap.PostedIndex
open Ledger (State Op)
open SignerTimeline (Population)
open MultiSigner (Step Call ledger)
open PostedLeg (log)

variable {n : Nat} {p : Population} {s : State n} {xs l r l' r' : List (Step p n)}
  {call call' : Call n} {z z' : State n} {before after before' after' : List (Op n)}
  {op op' : Op n}

private theorem earlier (cut : xs = l ++ .invoke call :: r)
    (ran : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z)
    (leg : call.inv.ops = before ++ op :: after)
    (cut' : xs = l' ++ .invoke call' :: r') (lt : l.length < l'.length) :
    (log s l).length + before.length < (log s l').length := by
  rcases List.append_eq_append_iff.mp (cut.symm.trans cut') with
    ⟨extra,more,rest⟩ | ⟨extra,more,_⟩
  · cases extra with
    | nil => simp [more] at lt
    | cons head tail =>
      have same := (List.cons.inj rest).1
      subst head
      rw [PostedLeg.cut more leg ran]
      simp only [List.length_append,List.length_map,List.length_cons]
      omega
  · rw [more,List.length_append] at lt
    omega

theorem before_iff (cut : xs = l ++ .invoke call :: r)
    (ran : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z)
    (leg : call.inv.ops = before ++ op :: after)
    (cut' : xs = l' ++ .invoke call' :: r')
    (ran' : Ledger.run call'.inv.auth (ledger s l') call'.inv.ops = some z')
    (leg' : call'.inv.ops = before' ++ op' :: after') :
    (log s l).length + before.length < (log s l').length + before'.length ↔
      l.length < l'.length ∨ (l.length = l'.length ∧ before.length < before'.length) := by
  rcases Nat.lt_trichotomy l.length l'.length with lt | eq | gt
  · have := earlier cut ran leg cut' lt
    omega
  · have same := List.append_inj_left (cut.symm.trans cut') eq
    simp [same]
  · have := earlier cut' ran' leg' cut gt
    omega

theorem unique (cut : xs = l ++ .invoke call :: r)
    (ran : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z)
    (leg : call.inv.ops = before ++ op :: after)
    (cut' : xs = l' ++ .invoke call' :: r')
    (ran' : Ledger.run call'.inv.auth (ledger s l') call'.inv.ops = some z')
    (leg' : call'.inv.ops = before' ++ op' :: after')
    (rank : (log s l).length + before.length = (log s l').length + before'.length) :
    l = l' ∧ call = call' ∧ r = r' ∧ z = z' ∧ before = before' ∧ op = op' ∧ after = after' := by
  have left := before_iff cut ran leg cut' ran' leg'
  have right := before_iff cut' ran' leg' cut ran leg
  have position : l.length = l'.length := by omega
  have index : before.length = before'.length := by omega
  obtain ⟨rfl,steps⟩ := List.append_inj (cut.symm.trans cut') position
  obtain ⟨head,tail⟩ := List.cons.inj steps
  cases Step.invoke.inj head
  obtain ⟨first,rest⟩ := List.append_inj (leg.symm.trans leg') index
  exact ⟨rfl,rfl,tail,Option.some.inj (ran.symm.trans ran'),first,List.cons.inj rest⟩

end SoraSwap.PostedIndex
