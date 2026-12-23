/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherCleanup

/-! The EXIT trap is best effort on an already failing command. Its own
return code is consumed by explicit cleanup, separate from the process exit
code. All tracked paths are attempted even if an earlier helper failed.
Read-only strings stand for public pathnames and fixed cleanup samples. -/
namespace SoraSwap.PublisherExit

open PublisherCleanup (Target Plan Probe visits result ack call sample)
open PublisherDecision (Outcome accepted attempts)

structure Pending where
  target : Target
  plan : Plan

structure State where
  key : Option Pending
  token : Option Pending
  diagnostic : Option Pending
  tokenValue : String

def files (s : State) := s.key.toList ++ s.token.toList ++ s.diagnostic.toList

def log (u : Nat) (f : Pending) :=
  (visits u f.target f.plan).map (fun x => (f.target,x))

def invoke (u : Nat) (f : Option Pending) :=
  f.map (fun file => result u file.target file.plan)

def count : Option Outcome → Nat
  | none => 0
  | some o => attempts o

def ok : Option Outcome → Bool
  | none => true
  | some o => accepted o

structure Status where
  keyAttempts : Nat
  tokenAttempts : Nat
  diagnosticAttempts : Nat
  success : Bool

def finish (key token diagnostic : Option Outcome) (reportOK : Bool) : Status :=
  ⟨count key,count token,count diagnostic,ok key && ok token && ok diagnostic && reportOK⟩

def cleanup (u : Nat) (s : State) :=
  finish (invoke u s.key) (invoke u s.token) (invoke u s.diagnostic)

def cleared : State := ⟨none,none,none,""⟩

def run (u : Nat) (s : State) (reportOK : Bool) :=
  ((files s).flatMap (log u),cleanup u s reportOK,cleared)

variable {u : Nat} {s : State} {reportOK : Bool}

theorem attempted (f : Option Pending) :
    (f.toList.flatMap (log u)).length = count (invoke u f) := by
  cases f with
  | none => rfl
  | some x => simp [log,invoke,count,PublisherCleanup.visit_count.1]

theorem order :
    (run u s reportOK).1 = s.key.toList.flatMap (log u) ++
      s.token.toList.flatMap (log u) ++ s.diagnostic.toList.flatMap (log u) := by
  simp [run,files,List.flatMap_append]

theorem bounded (f : Option Outcome) : count f ≤ 2 := by
  cases f with
  | none => decide
  | some x => cases x <;> decide

theorem total :
    (run u s reportOK).1.length ≤ 6 := by
  rw [order,List.length_append,List.length_append,attempted,attempted,attempted]
  have a := bounded (invoke u s.key)
  have b := bounded (invoke u s.token)
  have c := bounded (invoke u s.diagnostic)
  omega

theorem successful (f : Option Pending) :
    ok (invoke u f) = true ↔
      ∀ file ∈ f.toList, ack u file.target file.plan.first = true := by
  cases f <;> simp [ok,invoke,result,PublisherDecision.first_only]

theorem success_iff :
    (run u s reportOK).2.1.success = true ↔
      reportOK = true ∧ ∀ f ∈ files s, ack u f.target f.plan.first = true := by
  simp only [run,cleanup,finish,Bool.and_eq_true,successful,files,List.mem_append]
  grind

theorem protected_call {t : Target} {x : Probe} (seen : (t,x) ∈ (run u s reportOK).1)
    (allowed : call u t x = true) :
    ∃ f ∈ files s, f.target = t ∧ x ∈ visits u t f.plan ∧
      ∃ a, x = .observed a ∧ ClientCleanup.Projection.single u (sample f.target a) = true := by
  obtain ⟨f,mem,inside⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,selected,eq⟩ := List.mem_map.mp inside
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨a,rfl,_⟩ := PublisherCleanup.authorized allowed
  exact ⟨_,mem,rfl,selected,a,rfl,allowed⟩

theorem twice (later : Bool) :
    (run u s reportOK).2.2.tokenValue = "" ∧
    (run u (run u s reportOK).2.2 later).1 = [] := by
  exact ⟨rfl,rfl⟩

theorem independent (v : String) :
    run u {s with tokenValue := v} reportOK = run u s reportOK := by
  rfl

end SoraSwap.PublisherExit
