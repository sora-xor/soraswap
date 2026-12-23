/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmCoupling

/-! A step exposes success or the exact error and the newly committed
transfers. Different storage choices, grants and checked images can be
paired. A rejected call preserves the relation on the original states. -/
namespace SoraSwap.CodeFarmSession
open CodeFarmScope (Scope)
open CodeFarmFunds (Same Coupled Agreement payments)
open CodeFarmCoupling (request)
open CodeFarmClaim (Host Accurate)
open FarmCalls (Snapshot Action)
open FarmProgram (Outcome)
open FarmCustody (Venue)
open Ledger (Admit)
open CodePolicy (Loaded)

variable {n : Nat} {b : Scope n} {v : Venue n} {s t : Snapshot n} {u w : Admit n}
  {actor : Fin n} {height : Nat}

def allowed (b : Scope n) (actor : Fin n) : Action → Prop
  | .fundRewards _ => b.payer actor
  | .stake key _ => b.payer actor ∧ b.named key
  | .unstake key _ | .claim key => b.named key
  | .syncSlot => True

theorem coupled (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    (vault : b.payer v.treasury) (action : Action) (access : allowed b actor action) :
    Coupled b v s t (FarmProgram.invoke v s (request height actor action u))
      (FarmProgram.invoke v t (request height actor action w)) := by
  cases action with
  | syncSlot =>
    simp only [FarmProgram.invoke,request]
    apply CodeFarmCoupling.advanced same
    intro f q
    exact .accepted (some q) ⟨⟨rfl,same.book.stake,same.book.distributed,same.book.rows⟩,
      same.funds⟩ (by simp [payments])
  | fundRewards q =>
    simp only [FarmProgram.invoke,request]
    split
    · exact .failed _
    apply CodeFarmCoupling.advanced same
    intro f _
    unfold FarmProgram.collectFunds
    split
    · apply CodeFarmFunds.transfer same auth
      · exact access
      exact ⟨rfl,same.book.stake,same.book.distributed,same.book.rows⟩
    exact .failed _
  | stake k q =>
    obtain ⟨payer,named⟩ := access
    simp only [FarmProgram.invoke,request]
    split
    · exact .failed _
    apply CodeFarmCoupling.advanced same
    intro f _
    have eq := same.book.rows k named
    cases left : FarmCalls.find k s.positions <;> cases right : FarmCalls.find k t.positions
    · exact CodeFarmCoupling.deposit same auth payer f (CodeFarmScope.fresh same.book k f.index)
    · simp [CodeFarmStorage.entry,left,right] at eq
    · simp [CodeFarmStorage.entry,left,right] at eq
    rename_i a e
    obtain ⟨who,c⟩ := a
    obtain ⟨other,d⟩ := e
    obtain ⟨rfl,mat⟩ := CodeFarmScope.found same.book named left right
    by_cases matchOwner : who = actor <;> simp only [matchOwner,ite_true,ite_false]
    · exact CodeFarmCoupling.deposit same auth payer f mat
    exact .failed _
  | unstake k q =>
    simp only [FarmProgram.invoke,request]
    apply CodeFarmCoupling.checked same (k := k) access
    intro c d mat
    split
    · exact .failed _
    apply CodeFarmCoupling.advanced same
    exact fun f _ => CodeFarmCoupling.withdraw same auth vault f mat
  | claim k =>
    simp only [FarmProgram.invoke,request]
    apply CodeFarmCoupling.checked same (k := k) access
    intro c d mat
    apply CodeFarmCoupling.advanced same
    exact fun f _ => CodeFarmCoupling.harvest same auth vault f mat

inductive Receipt (n : Nat) where
  | unavailable
  | rejected (why : FarmProgram.Failure)
  | accepted (out : Option Nat) (posted : List (Ledger.Op n))

def response (v : Venue n) (s : Snapshot n) : Option (Outcome n) → Receipt n
  | none => .unavailable
  | some (.failed e) => .rejected e
  | some (.accepted z out) => .accepted out (payments v s z)

structure Call (n : Nat) where
  height : Nat
  actor : Fin n
  action : Action

def step (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n) (a : Call n)
    (u : Admit n) : Receipt n × Snapshot n :=
  let r := request a.height a.actor a.action u
  let result := CodeFarmRuntime.execute file g v s r
  (response v s result,((result.bind FarmProgram.report).map Prod.fst).getD s)

theorem preserve {x y : Loaded} (left : CodeFarmImage.Checked x) (right : CodeFarmImage.Checked y)
    {g j : Host} (first : Accurate g v) (second : Accurate j v)
    (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    (vault : b.payer v.treasury) (a : Call n) (access : allowed b a.actor a.action) :
    let l := step x.file g v s a u
    let r := step y.file j v t a w
    l.1 = r.1 ∧ Same b v l.2 r.2 := by
  simp only [step,CodeFarmCommit.exactCall left first,CodeFarmCommit.exactCall right second]
  have result := coupled (height := a.height) same auth vault a.action access
  generalize FarmProgram.invoke v s (request a.height a.actor a.action u) = l at *
  generalize FarmProgram.invoke v t (request a.height a.actor a.action w) = r at *
  cases result with
  | failed => exact ⟨rfl,same⟩
  | accepted out next paid => exact ⟨congrArg (Receipt.accepted out) paid,next⟩

end SoraSwap.CodeFarmSession
