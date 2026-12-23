/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentSelection

/-! Compare both acceptance and refusal for a whole posted payment.
The name check can include an independently computed receipt predicate.
Output equality is restricted to observations available to the guest. -/
namespace SoraSwap.CodeC10ArgumentIsolation
open CodeC10ArgumentBrowser (Seed launch unpack)
open CodeC10ArgumentSelection (select start)
open CodeC10ArgumentPrivacy (Allowed Agree Replaced)
open CodeC10ArgumentStart (install results)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestIsolation (Same Children)
open CodeC10GuestTree (Closed)
open CodeC10Region (Memory)
open CodeC10MemoryPort (Mirrors)
open IdSyntax (Profile)
open MultiSigner (Directory Step events)
open PostedHistory (posted)
open SignerTimeline (Population)

variable {n : Nat} {pop : Population} {p : Profile} {d : UInt16} {users : Directory}
  {e : Seed} {s : Ledger.State n} {xs : List (Step pop n)} {m : Memory}

theorem selection (p : Profile) (d : UInt16) (users : Directory) (e : Seed)
    (s : Ledger.State n) (xs : List (Step pop n)) (m : Memory) :
    select p d users {e with mem := m} (posted s xs) (events xs) =
      select p d users e (posted s xs) (events xs) := by
  rfl

theorem reverse {arg} (ok : Allowed e arg m) :
    Allowed {e with mem := m} arg e.mem := by
  intro shape out lookup inst
  obtain ⟨valid,go,fits⟩ := CodeC10ArgumentStart.accepted.mp inst
  obtain ⟨prev,placed,words,cursor,_⟩ := CodeC10ArgumentHeap.replace go e.mem
  have before : install e.cursor e.mem (CodeC10ArgumentRecord.rows arg) shape.results =
      some prev := by
    apply CodeC10ArgumentStart.accepted.mpr
    exact ⟨valid,placed,by simpa only [CodeC10ArgumentStart.room,results,words,cursor] using fits⟩
  have agree := ok shape prev lookup before
  simp only [Agree,Replaced,results,CodeC10ArgumentStart.start,words,cursor] at agree ⊢
  exact fun i lt gap fresh => (agree i lt gap fresh).symm

def Safe (p : Profile) (d : UInt16) (users : Directory) (e : Seed)
    (s : Ledger.State n) (xs : List (Step pop n)) (m : Memory) :=
  ∀ payload call, select p d users e (posted s xs) (events xs) = some payload →
    unpack payload = some call → Allowed e call.arguments m

theorem Safe.symm (safe : Safe p d users e s xs m) :
    Safe p d users {e with mem := m} s xs e.mem := by
  intro payload call picked parsed
  rw [selection] at picked
  exact reverse (safe payload call picked parsed)

theorem paired (safe : Safe p d users e s xs m) :
    Mirrors Same (start p d users e s xs) (start p d users {e with mem := m} s xs) := by
  intro j go
  obtain ⟨payload,picked,rest⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨call,parsed,ok⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨k,ran,same⟩ := CodeC10ArgumentPrivacy.launched ok (safe payload call picked parsed)
  refine ⟨k,?_,same⟩
  simp only [start,selection,picked,Option.bind_eq_bind,Option.bind_some,parsed,ran]

def filter (accept : String → Bool) (v : Option Invocation) : Option Invocation := do
  let j ← v
  guard (accept j.source.name)
  return j

def Equivalent (a b : Option Invocation) :=
  a.isSome = b.isSome ∧
  a.bind Invocation.done = b.bind Invocation.done ∧
  a.bind Invocation.calls = b.bind Invocation.calls ∧
  ∀ j k, a = some j → b = some k → Same j k ∧
    ∀ {files bundle table ps left right}, Children left right →
      (Closed files bundle table j left ps ↔ Closed files bundle table k right ps)

theorem observations {a b : Option Invocation} (fwd : Mirrors Same a b)
    (bwd : Mirrors Same b a) (accept : String → Bool) :
    Equivalent (filter accept a) (filter accept b) := by
  cases a with
  | none =>
    cases b with
    | none => simp [Equivalent,filter]
    | some k => obtain ⟨_,absurd,_⟩ := bwd k rfl; contradiction
  | some j =>
    obtain ⟨k,rfl,h⟩ := fwd j rfl
    have eq : k.source.name = j.source.name := by cases h; rfl
    obtain ⟨done,calls⟩ := CodeC10GuestIsolation.outputs h
    cases test : accept j.source.name with
    | false => simp [Equivalent,filter,guard,eq,test,show (failure : Option Unit) = none from rfl]
    | true =>
      have aok : filter accept (some j) = some j := by simp [filter,guard,test]
      have bok : filter accept (some k) = some k := by simp [filter,guard,eq,test]
      rw [aok,bok]
      refine ⟨rfl,done,calls,?_⟩
      intro x y hx hy
      cases Option.some.inj hx
      cases Option.some.inj hy
      exact ⟨h,fun child => CodeC10GuestIsolation.journal h child⟩

theorem isolated (safe : Safe p d users e s xs m) (accept : String → Bool) :
    Equivalent (filter accept (start p d users e s xs))
      (filter accept (start p d users {e with mem := m} s xs)) :=
  observations (paired safe) (paired safe.symm) accept

end SoraSwap.CodeC10ArgumentIsolation
