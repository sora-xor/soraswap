/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmScope

/-! Only the two asset registrations, possible debit balances, and grants
for relevant transfers need to agree. These assets may alias. -/
namespace SoraSwap.CodeFarmFunds
open CodeFarmScope (Scope Book)
open FarmCalls (Snapshot)
open FarmProgram (Outcome)
open FarmCustody (Venue)
open FarmJournal (operation Method)
open Ledger (Admit State Op)

variable {n : Nat}

def used (v : Venue n) (coin : Nat) := coin = v.principal ∨ coin = v.reward

structure Balances (b : Scope n) (v : Venue n) (l r : State n) : Prop where
  registered : ∀ coin, used v coin → (l.policy coin = .absent ↔ r.policy coin = .absent)
  funds : ∀ coin, used v coin → ∀ who, b.payer who → l.balance coin who = r.balance coin who

structure Same (b : Scope n) (v : Venue n) (s t : Snapshot n) : Prop where
  book : Book b s t
  funds : Balances b v s.ledger t.ledger

def Agreement (b : Scope n) (v : Venue n) (l r : State n) (u w : Admit n) :=
  ∀ coin, used v coin → ∀ src dst q, b.payer src →
    u l ⟨coin,.transfer src dst q⟩ = w r ⟨coin,.transfer src dst q⟩

variable {b : Scope n} {v : Venue n} {s t : Snapshot n} {l r : State n}
  {u w : Admit n} {coin q : Nat} {src dst : Fin n}

theorem paired (same : Balances b v l r) (auth : Agreement b v l r u w)
    (asset : used v coin) (payer : b.payer src) :
    let op : Op n := ⟨coin,.transfer src dst q⟩
    (Ledger.step u l op).isSome = (Ledger.step w r op).isSome ∧
      ∀ a d, Ledger.step u l op = some a → Ledger.step w r op = some d → Balances b v a d := by
  dsimp
  constructor
  · simp [Ledger.step,Ledger.allowed,auth coin asset src dst q payer,
      same.registered coin asset,same.funds coin asset src payer]
    split <;> rfl
  intro a d left right
  constructor
  · intro c hc
    by_cases eq : c = coin
    · subst c
      rw [Ledger.transfer_policy left,Ledger.transfer_policy right,same.registered coin hc]
    rw [(Ledger.frame left c eq).1,(Ledger.frame right c eq).1,same.registered c hc]
  · intro c hc who live
    by_cases eq : c = coin
    · subst c
      have h := ((Ledger.exact_step left).2.1 who).2
      have g := ((Ledger.exact_step right).2.1 who).2
      rw [same.funds coin hc who live] at h
      exact Nat.add_right_cancel (h.trans g.symm)
    rw [(Ledger.frame left c eq).2.2,(Ledger.frame right c eq).2.2,same.funds c hc who live]

def payments (v : Venue n) (s z : Snapshot n) :=
  (z.payments.drop s.payments.length).map (operation v)

inductive Coupled (b : Scope n) (v : Venue n) (s t : Snapshot n) : Outcome n → Outcome n → Prop
  | failed (reason) : Coupled b v s t (.failed reason) (.failed reason)
  | accepted {a d} (out : Option Nat) (next : Same b v a d)
      (paid : payments v s a = payments v t d) : Coupled b v s t (.accepted a out) (.accepted d out)

def debit (v : Venue n) (actor : Fin n) : Method → Fin n
  | .stake | .fund => actor
  | .claim | .unstake => v.treasury

theorem charged (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    {actor : Fin n} {m : Method} (paid : b.payer (debit v actor m)) (amount : Nat) :
    let op := operation v ⟨m,actor,amount,u⟩
    (Ledger.step u s.ledger op).isSome = (Ledger.step w t.ledger op).isSome ∧
      ∀ a d, Ledger.step u s.ledger op = some a → Ledger.step w t.ledger op = some d →
        Balances b v a d := by
  cases m <;> apply paired same.funds auth _ paid <;> simp [used]

theorem transfer (same : Same b v s t) (auth : Agreement b v s.ledger t.ledger u w)
    {actor : Fin n} {m : Method} {amount : Nat} {out : Option Nat}
    {left right : Unit → Snapshot n}
    (paid : b.payer (debit v actor m)) (update : Book b (left ()) (right ())) :
    Coupled b v s t (FarmProgram.transfer v s ⟨m,actor,amount,u⟩ out left)
      (FarmProgram.transfer v t ⟨m,actor,amount,w⟩ out right) := by
  by_cases self : actor = v.treasury
  · simp only [FarmProgram.transfer,self,ite_true]
    exact .failed _
  have op : operation v ⟨m,actor,amount,w⟩ = operation v ⟨m,actor,amount,u⟩ := by cases m <;> rfl
  simp only [FarmProgram.transfer,self,ite_false,op]
  obtain ⟨decision,pair⟩ := charged same auth paid amount
  cases h : Ledger.step u s.ledger (operation v ⟨m,actor,amount,u⟩) <;>
    cases g : Ledger.step w t.ledger (operation v ⟨m,actor,amount,u⟩) <;>
    simp only [h,g,Option.isSome_none,Option.isSome_some] at decision
  · exact .failed _
  · contradiction
  · contradiction
  exact .accepted out ⟨⟨update.clock,update.stake,update.distributed,update.rows⟩,
    pair _ _ h g⟩ (by simp [payments,op])

end SoraSwap.CodeFarmFunds
