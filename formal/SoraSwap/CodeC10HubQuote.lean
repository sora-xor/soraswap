/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubBacking
import SoraSwap.CodeC10HubPrivacy

/-! Reprice the three n3x writers independently of the submitted
operation templates. Check the full ordered list, raw result units
and all closing fields, including the configuration that must persist. -/
namespace SoraSwap.CodeC10HubQuote
open CodeC10HubBook (Data Access snapshot parse values)
open CodeC10HubBacking (consistent paid Ready)
open CodeC10HubPrivacy (Matches)
open N3xIntent (Route route price Snapshot Priced Settlement)
open N3xExecution.Projection (Input Plan)
open N3xExecution (Invariant collected)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetValues (Value)
open MultiSigner (Directory)
open Ledger (Admit State Op Backed)

structure Quote (n : Nat) where
  request : Route
  previous : Data
  venue : Snapshot n
  input : Input n
  plan : Plan n

variable {n : Nat} {ρ : Resolution n} {users : Directory} {t : Ticket}
    {access : Access n} {auth : Admit n} {l z : State n} {xs ys : List Value}
    {ops : List (Op n)} {q : Nat} {x : Quote n}

def closing (x : Quote n) :=
  values x.previous.names x.previous.terms x.plan.book

def calculate (ρ : Resolution n) (users : Directory) (t : Ticket)
    (access : Access n) (auth : Admit n) (l : State n) (xs : List Value) :
    Option (Quote n) := do
  let r ← route t.root
  guard (Matches t r)
  let d ← parse xs
  let s ← snapshot ρ users t access auth l d
  guard (consistent s.cfg.hub s.state l)
  let (i,p) ← price s r users ρ t
  return ⟨r,d,s,i,p⟩

def agrees (x : Quote n) (ops : List (Op n)) (q : Nat) (ys : List Value) :=
  decide (x.plan.ops = ops ∧ x.plan.result = some q ∧ 0 < q ∧ closing x = ys)

def check (ρ : Resolution n) (users : Directory) (t : Ticket)
    (access : Access n) (auth : Admit n) (l : State n)
    (xs : List Value) (ops : List (Op n)) (q : Nat) (ys : List Value) :=
  (calculate ρ users t access auth l xs).filter (fun x => agrees x ops q ys)

structure Matched (ρ : Resolution n) (users : Directory) (t : Ticket)
    (access : Access n) (auth : Admit n) (l : State n)
    (xs : List Value) (ops : List (Op n)) (q : Nat) (ys : List Value) (x : Quote n) : Prop where
  route : Matches t x.request
  opening : parse xs = some x.previous
  initial : xs = values x.previous.names x.previous.terms x.previous.book
  configured : Ready ρ users t access auth l x.previous x.venue
  priced : Priced x.venue x.request users ρ t x.input x.plan
  operations : x.plan.ops = ops
  amount : x.plan.result = some q
  positive : 0 < q
  complete : closing x = ys

theorem matched (ok : check ρ users t access auth l xs ops q ys = some x) :
    Matched ρ users t access auth l xs ops q ys x := by
  obtain ⟨built,agree⟩ := Option.filter_eq_some_iff.mp ok
  simp only [calculate,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at built
  obtain ⟨r,_,_,name,d,data,s,loaded,_,ready,⟨i,p⟩,prepared,rfl⟩ := built
  simp [guard] at name ready
  obtain ⟨cmd,amount,pos,all⟩ := of_decide_eq_true agree
  exact ⟨name,data,(CodeC10HubBook.decoded data).1,CodeC10HubBacking.ready loaded ready,
    N3xIntent.priced prepared,cmd,amount,pos,all⟩

structure Posted (x : Quote n) (l z : State n) (ys : List Value) : Prop where
  settled : Settlement x.venue x.input x.plan l z
  maintained : Invariant x.venue.cfg x.plan.book z (paid x.venue.state + collected x.input x.plan)
  fees : paid x.plan.book = paid x.venue.state + collected x.input x.plan
  next : parse ys = some ⟨x.previous.names,x.previous.terms,x.plan.book⟩
  backed : Backed l → Backed z

theorem posted (m : Matched ρ users t access auth l xs ops q ys x)
    (success : Ledger.run auth l ops = some z) : Posted x l z ys := by
  have ran : Ledger.run x.venue.ctx.auth l x.plan.ops = some z := by
    rw [m.configured.grant,m.operations,success]
  have settled := m.priced.settled ran
  have inv := settled.advances _ m.configured.custody
  refine ⟨settled,inv,?_,?_,?_⟩
  · unfold paid
    have h := inv.fees
    unfold paid at h
    omega
  · rw [← m.complete]
    exact CodeC10HubBook.restored _ _ _ inv.custody.valid inv.tolerance
  · intro h
    simpa [Ledger.commit,success] using Ledger.batch_preserves auth ops h

theorem atomic (m : Matched ρ users t access auth l xs ops q ys x)
    (bad : Ledger.run auth l ops = none) :
    N3xExecution.Projection.commit x.venue.cfg x.venue.ctx x.venue.state l x.input =
      (⟨x.previous.book,[],none⟩,l) := by
  rw [← m.configured.current]
  simp only [N3xExecution.Projection.commit,N3xExecution.Projection.execute,m.priced.prepared,
    bind,Option.bind_some,m.configured.grant,m.operations,bad,Option.bind_none,
    Option.getD_none]

end SoraSwap.CodeC10HubQuote
