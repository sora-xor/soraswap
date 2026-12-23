/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReserveStore
import SoraSwap.CodeC10IntervalOutput

/-! Single-invocation funding. Check the decoded amount against the
posted ticket, the published sender against that user's account and
the two identifiers against the same authenticated state root. -/
namespace SoraSwap.CodeC10ReserveFunding
open CodeC10PrincipalBatch (Policy)
open CodeC10PrincipalValue (context)
open CodeC10ReservePacket (Packet Issued capture)
open CodeC10ReserveStore (Bound snapshot call)
open CodeC10IntervalOutput (signed)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run ops)
open CodeC10Policy (Loaded)
open CodeC10GuestCalls (Invocation)
open IdSyntax (Profile)
open AssetIntent (Ticket)
open StatePoint (commitment Proof Store)
open Ledger (State Admit Op Backed)
open MultiSigner (ledger)
open AssetValues (Values)

variable {n : Nat} {files : List Loaded} {f : Profile} {d : UInt16} {j : Invocation} {m : Policy}
  {t : Ticket} {p : Packet} {r : Run n Word} {db : Store} {ps : List Proof}
  {root : StateRoot.Word} {a q : Nat} {src dst : Fin n} {auth : Admit n} {u v : State n}

def matchesSender (f : Profile) (d : UInt16) (r : Run n Word) (t : Ticket)
    (src : Fin n) (p : Packet) :=
  let text := (r.d.users t.key).account
  ((IdentifierFrame.parse f p.source).map (Identifier.text d) == some text) &&
    r.d.resolve.account text == some src

def inspect (f : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (m : Policy) (root : StateRoot.Word) (ps : List Proof)
    (t : Ticket) (vs : Values) (os : List (Op n)) : Option Packet := do
  let [⟨a,.transfer src dst q⟩] := os | none
  guard (vs = [("amount",.quantity q)] ∧ 0 < q ∧ src ≠ dst)
  let c := context f d r.d.resolve
  let p ← capture j m c ⟨a,.transfer src dst q⟩
  guard (matchesSender f d r t src p)
  guard (CodeC10ReserveStore.check c t p dst a root ps)
  return p

def check (f : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (m : Policy) (root : StateRoot.Word) (ps : List Proof) := do
  let (t,vs) ← signed r
  inspect f d j r m root ps t vs (ops r)

structure Payment (f : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (m : Policy) (db : Store) (ps : List Proof) (t : Ticket) (p : Packet)
    (src dst : Fin n) (a q : Nat) : Prop where
  amount : signed r = some (t,[("amount",.quantity q)])
  single : ops r = [⟨a,.transfer src dst q⟩]
  positive : 0 < q
  different : src ≠ dst
  sender : (IdentifierFrame.parse f p.source).map (Identifier.text d) =
    some (r.d.users t.key).account
  actor : r.d.resolve.account (r.d.users t.key).account = some src
  issued : Issued j m (context f d r.d.resolve) p src dst a q
  store : Bound (context f d r.d.resolve) t p dst a db ps

theorem payment {vs : Values} (fits : StatePoint.size db < 2^64)
    (safe : ¬ StateJournal.ConflictAt db ps)
    (request : signed r = some (t,vs))
    (pass : check f d j r m (commitment db) ps = some p) :
    ∃ src dst a q, Payment f d j r m db ps t p src dst a q := by
  rw [check,request] at pass
  change inspect _ _ _ _ _ _ _ _ _ _ = some p at pass
  unfold inspect at pass
  split at pass
  · rename_i a src dst q operation
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at pass
    obtain ⟨_,shape,_,packet,_,who,_,positive,rfl⟩ := pass
    simp [guard] at shape positive
    simp [guard,matchesSender] at who
    obtain ⟨id,parsed,text,actor⟩ := who
    rw [shape.1] at request
    exact ⟨src,dst,a,q,request,operation,shape.2.1,shape.2.2,by rw [parsed]; exact congrArg some text,actor,
      CodeC10ReservePacket.issued packet,CodeC10ReserveStore.bound fits safe positive⟩
  · contradiction

structure Ensures (auth : Admit n) (u v : State n) (src dst : Fin n) (a q : Nat) : Prop where
  authorized : auth u ⟨a,.transfer src dst q⟩ = true
  registered : u.policy a ≠ .absent
  funds : q ≤ u.balance a src
  balances : ∀ (who : Fin n) coin,
    v.balance coin who = u.balance coin who -
      (if who = src ∧ coin = a then q else 0) + (if who = dst ∧ coin = a then q else 0)
  supply : ∀ coin, v.supply coin = u.supply coin
  policies : ∀ coin, v.policy coin = u.policy coin
  backed : Backed u → Backed v

theorem ensures (paid : Ledger.step auth u ⟨a,.transfer src dst q⟩ = some v) :
    Ensures auth u v src dst a q := by
  have permitted := paid
  simp [Ledger.step,Ledger.allowed] at permitted
  obtain ⟨grant,delta,total⟩ := Ledger.exact_step paid
  refine ⟨grant,permitted.1.2.1,permitted.1.2.2.2,?_,?_,?_,Ledger.preserves paid⟩
  · intro who coin
    by_cases same : coin = a
    · subst coin
      obtain ⟨limit,net⟩ := delta who
      change (if who = src then q else 0) ≤ u.balance a who at limit
      change v.balance a who + (if who = src then q else 0) =
        u.balance a who + (if who = dst then q else 0) at net
      simp only [and_true]
      omega
    · simp [same,(Ledger.frame paid coin same).2.2]
  · intro coin
    by_cases same : coin = a
    · subst coin; exact total
    · exact (Ledger.frame paid coin same).2.1
  · intro coin
    by_cases same : coin = a
    · subst coin; exact Ledger.transfer_policy paid
    · exact (Ledger.frame paid coin same).1

structure Result (files : List Loaded) (f : Profile) (d : UInt16) (j : Invocation)
    (r : Run n Word) (m : Policy) (db : Store) (ps : List Proof) (t : Ticket) (p : Packet)
    (auth : Admit n) (src dst : Fin n) (a q : Nat) : Prop where
  bound : Payment f d j r m db ps t p src dst a q
  guarantees : Ensures auth r.s (ledger r.s r.xs) src dst a q
  opening : CodeC10MoveOpening.verify files (snapshot (context f d r.d.resolve) t db)
    (call src dst a q) = true
  command : CodeC10Moves.dispatch files
    (CodeMoveStorage.host (snapshot (context f d r.d.resolve) t db)) (call src dst a q) =
      some [⟨a,.transfer src dst q⟩]
  execution : CodeC10Moves.run files auth
    (CodeMoveStorage.host (snapshot (context f d r.d.resolve) t db)) r.s [call src dst a q] =
      some (ledger r.s r.xs)

theorem result {vs : Values} (images : CodeC10Moves.Bundle files)
    (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (request : signed r = some (t,vs))
    (pass : check f d j r m (commitment db) ps = some p)
    (paid : Ledger.run auth r.s (ops r) = some (ledger r.s r.xs)) :
    ∃ src dst a q, Result files f d j r m db ps t p auth src dst a q := by
  obtain ⟨src,dst,a,q,good⟩ := payment fits safe request pass
  rw [good.single,Ledger.run] at paid
  have one : Ledger.step auth r.s ⟨a,.transfer src dst q⟩ = some (ledger r.s r.xs) := by
    obtain ⟨_,step,last⟩ := Option.bind_eq_some_iff.mp paid
    cases Option.some.inj last
    exact step
  obtain ⟨sent,ran⟩ := CodeC10ReserveStore.replay good.store good.positive good.different images one
  exact ⟨src,dst,a,q,good,ensures one,
    CodeC10ReserveStore.supported good.store good.positive good.different images,sent,ran⟩

end SoraSwap.CodeC10ReserveFunding
