/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmFunds

/-! Pair source transitions without exposing unrelated positions, payer
journals, treasury history, credential formats, or unobserved balances. -/
namespace SoraSwap.CodeFarmCoupling
open CodeFarmScope (Scope Matched)
open CodeFarmFunds (Same Coupled Agreement transfer)
open FarmCalls (Site Snapshot Request)
open FarmProgram (Outcome advance owned)
open FarmCustody (Venue)
open Ledger (Admit)
open Staking.Farm (Farm)

variable {n : Nat} {b : Scope n} {v : Venue n} {s t : Snapshot n} {u w : Admit n}
  {actor : Fin n} {height q : Nat} {action : FarmCalls.Action} {k : String} {c d : Site n}

def request (h : Nat) (a : Fin n) (i : FarmCalls.Action) (auth : Admit n) : Request n :=
  ⟨h,a,auth,i⟩

theorem advanced (same : Same b v s t) {p z : Farm → Nat → Outcome n}
    (next : ∀ f q, Coupled b v s t (p f q) (z f q)) :
    Coupled b v s t (advance v s (request height actor action u) p)
      (advance v t (request height actor action w) z) := by
  simp only [advance,request,same.book.stake,same.book.clock]
  cases FarmArithmetic.slot t.farm height v.rate t.totals.stake with
  | none => exact .failed _
  | some pair => exact next pair.1 pair.2

theorem locate (same : Same b v s t) (access : b.named k)
    {p z : Option (Fin n × Site n) → Outcome n}
    (missing : Coupled b v s t (p none) (z none))
    (paired : ∀ who c d, Matched b k c d → Coupled b v s t (p (some (who,c))) (z (some (who,d)))) :
    Coupled b v s t (p (FarmCalls.find k s.positions)) (z (FarmCalls.find k t.positions)) := by
  have eq := same.book.rows k access
  cases left : FarmCalls.find k s.positions <;> cases right : FarmCalls.find k t.positions
  · exact missing
  · simp [CodeFarmStorage.entry,left,right] at eq
  · simp [CodeFarmStorage.entry,left,right] at eq
  rename_i a e
  obtain ⟨who,c⟩ := a
  obtain ⟨other,d⟩ := e
  obtain ⟨rfl,mat⟩ := CodeFarmScope.found same.book access left right
  exact paired who c d mat

def guardOwner (actor : Fin n) (p : Site n → Outcome n) : Option (Fin n × Site n) → Outcome n
  | none => .failed .positionMissing
  | some (who,c) => if who = actor then p c else .failed .stakerMismatch

theorem checked (same : Same b v s t) (access : b.named k) {p z : Site n → Outcome n}
    (next : ∀ c d, Matched b k c d → Coupled b v s t (p c) (z d)) :
    Coupled b v s t (owned s (request height actor action u) k p)
      (owned t (request height actor action w) k z) := by
  change Coupled b v s t (guardOwner actor p (FarmCalls.find k s.positions))
    (guardOwner actor z (FarmCalls.find k t.positions))
  apply locate same access
  · exact .failed _
  intro who c d mat
  by_cases eq : who = actor
  · simp only [guardOwner,eq,ite_true]
    exact next c d mat
  simp only [guardOwner,eq,ite_false]
  exact .failed _

theorem deposit (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    (paid : b.payer actor) (f : Farm) (mat : Matched b k c d) :
    Coupled b v s t (FarmProgram.deposit v s (request height actor action u) f k q c)
      (FarmProgram.deposit v t (request height actor action w) f k q d) := by
  simp only [FarmProgram.deposit,request,mat.position,same.book.stake]
  apply transfer same auth
  · exact paid
  exact ⟨rfl,rfl,same.book.distributed,mat.write _ _⟩

theorem withdraw (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    (vault : b.payer v.treasury) (f : Farm) (mat : Matched b k c d) :
    Coupled b v s t (FarmProgram.withdraw v s (request height actor action u) f k q c)
      (FarmProgram.withdraw v t (request height actor action w) f k q d) := by
  simp only [FarmProgram.withdraw,request,mat.position,same.book.stake]
  split
  · exact .failed _
  apply transfer same auth
  · exact vault
  exact ⟨rfl,rfl,same.book.distributed,mat.write _ _⟩

theorem harvest (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    (vault : b.payer v.treasury) (f : Farm) (mat : Matched b k c d) :
    Coupled b v s t (FarmProgram.harvest v s (request height actor action u) f k c)
      (FarmProgram.harvest v t (request height actor action w) f k d) := by
  simp only [FarmProgram.harvest,request,mat.position,same.book.stake]
  split
  · exact .failed _
  apply transfer same auth
  · exact vault
  exact ⟨rfl,rfl,by simp [same.book.distributed],mat.write _ _⟩

end SoraSwap.CodeFarmCoupling
