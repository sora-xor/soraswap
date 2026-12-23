/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmStorage
import SoraSwap.CodeFarmRead
import SoraSwap.CodeFarmHistory

/-! An observation scope is a restriction on the plan being analyzed.
The contract's views remain public. Agreement ignores the order and
contents of unqueried rows, past payments, and contributions by payer. -/
namespace SoraSwap.CodeFarmScope
open CodeFarmStorage (entry)
open CodeFarmViews (Query position)
open FarmCalls (Site Snapshot Store)
open FarmCustody (Venue)
open Staking.Farm (Position)
open CodePolicy (Loaded)

variable {n : Nat}

structure Scope (n : Nat) where
  named : String → Prop
  payer : Fin n → Prop

def Rows (b : Scope n) (ps qs : Store n) :=
  ∀ k, b.named k → entry ps k = entry qs k

structure Book (b : Scope n) (s t : Snapshot n) : Prop where
  clock : s.farm = t.farm
  stake : s.totals.stake = t.totals.stake
  distributed : s.totals.distributed = t.totals.distributed
  rows : Rows b s.positions t.positions

def visible (b : Scope n) : Query → Prop
  | .mirror k | .debt k => b.named k
  | _ => True

structure Matched (b : Scope n) (key : String) (c d : Site n) : Prop where
  position : c.position = d.position
  write : ∀ actor p, Rows b (c.write key actor p) (d.write key actor p)

variable {b : Scope n} {s t : Snapshot n} {k : String} {c d : Site n}

theorem updated {ps : Store n} {who : Fin n}
    (hit : FarmCalls.find k ps = some (who,c)) (actor : Fin n) (p : Position) :
    entry (c.write k actor p) k = some (actor,p) := by
  induction ps generalizing c with
  | nil => contradiction
  | cons a ps ih =>
    obtain ⟨name,w,q⟩ := a
    by_cases same : k = name
    · simp [FarmCalls.find,same] at hit
      obtain ⟨_,rfl⟩ := hit
      simp [entry,Site.write,FarmCalls.find]
    simp only [FarmCalls.find,ite_eq_right same,Option.map_eq_some_iff] at hit
    obtain ⟨⟨o,site⟩,tail,eq⟩ := hit
    cases eq
    exact (CodeFarmStorage.cons name w q (site.write k actor p) same).trans (ih tail)

theorem found (same : Book b s t) (access : b.named k) {who other : Fin n}
    (left : FarmCalls.find k s.positions = some (who,c))
    (right : FarmCalls.find k t.positions = some (other,d)) :
    who = other ∧ Matched b k c d := by
  have eq := same.rows k access
  simp [entry,left,right] at eq
  refine ⟨eq.1,eq.2,?_⟩
  intro actor p name allowed
  by_cases matchKey : name = k
  · subst name
    rw [updated left,updated right]
  rw [CodeFarmStorage.updated matchKey left,CodeFarmStorage.updated matchKey right]
  exact same.rows name allowed

theorem fresh (same : Book b s t) (key : String) (i : Staking.Farm.Index) :
    Matched b key (FarmProgram.register s i) (FarmProgram.register t i) := by
  refine ⟨rfl,?_⟩
  intro actor p name allowed
  by_cases matchKey : name = key
  · simp [FarmProgram.register,Site.write,entry,FarmCalls.find,matchKey]
  simp only [FarmProgram.register,Site.write,List.nil_append,CodeFarmStorage.cons _ _ _ _ matchKey]
  exact same.rows name allowed

theorem position_eq (same : Book b s t) (access : b.named k) :
    position s k = position t k := by
  have eq := congrArg (Option.map Prod.snd) (same.rows k access)
  simpa [entry,position,Function.comp_def] using eq

theorem read {x y : Loaded} (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y)
    (same : Book b s t) (v : Venue n) (u w : CodeFarmViews.Stored)
    (q : Query) (allowed : visible b q) :
    CodeFarmViews.read x.file v s u q = CodeFarmViews.read y.file v t w q := by
  apply (CodeFarmRead.exactView left right q).mpr
  cases q with
  | main | config | state => simp [CodeFarmRead.Same,same.clock,same.stake]
  | mirror k | debt k =>
    exact by simp [CodeFarmRead.Same,position_eq same (k := k) allowed,same.clock,same.stake,same.distributed]

end SoraSwap.CodeFarmScope
