/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaDeterminism

/-!
A concrete comparison and storage oracle determines a unique compiled
execution for each request, even on rejection. The market for terminal
actions is selected using the stored redemption binding.
-/
namespace SoraSwap.CodeRwaHost
open CodeRwaMachine (Path Event Cell Result interpret target)
open CodeRwaDeterminism (Responses Consistent answer unique)
open CodeRwaPresence (Inputs conforms available current choice)
open CodeRwaGuards (concrete issuance)
open CodeRwaDirectory (Directory Valid config view)
open CodeRwaSelect (Encoding method)
open CodeRwaSpec (spec)
open CodePolicy (Loaded)
open Redemption (Action)

variable {n m v : Nat}

def replies (u : Inputs) (test : Nat → Cell → Cell → Option Bool) : Responses
  | .lookup key => (target key).map (available u)
  | .definition _ => some u.scale
  | .test code lhs rhs => test code lhs rhs
  | _ => none

def host (z : Encoding) (d : Directory n m v) (k : Fin v) (a : Fin n) (slot : Nat)
    (op : Action m) : Responses :=
  replies (current z d k op) (fun code lhs rhs => do
    let w ← d.markets (CodeRwaDirectory.target d k op)
    concrete z (config d w) (view d w) a slot op code lhs rhs)

def registration (taken : Bool) (price total : Nat) : Responses :=
  replies ⟨taken,false,false,false⟩ (issuance price total)

private theorem consistent {p : Path} {u : Inputs} {test : Nat → Cell → Cell → Option Bool}
    (lookups : conforms u p = true)
    (tests : ∀ code lhs rhs, Event.test code lhs rhs ∈ (spec p).log →
      CodeRwaMachine.comparison p code lhs rhs = test code lhs rhs) :
    Consistent (replies u test) p (spec p).log := by
  intro e hit
  have checked := List.all_eq_true.mp lookups _ hit
  cases e with
  | lookup key =>
    simp only [CodeRwaPresence.matchesHost] at checked
    cases found : target key <;> simp [found] at checked
    simp [answer,replies,found,checked]
  | definition asset =>
    simp [CodeRwaPresence.matchesHost] at checked
    simp [answer,replies,checked.1.2,checked.2]
  | test code lhs rhs => exact tests _ _ _ hit
  | _ => rfl

variable {x : Loaded} {d : Directory n m v} {p : Path} {r : Result}

theorem issued (ok : CodeRwaImage.Checked x) (taken : Bool) (price total : Nat)
    (methodName : p.action = .issue) (seen : interpret x.file p = some r) :
    Consistent (registration taken price total) p r.log ↔
    p = CodeRwaSelect.issue taken price total := by
  have same : (CodeRwaSelect.issue taken price total).action = .issue := by
    unfold CodeRwaSelect.issue
    repeat' first | rfl | split
  have witness : Consistent (registration taken price total)
      (CodeRwaSelect.issue taken price total) (spec (CodeRwaSelect.issue taken price total)).log := by
    apply consistent (CodeRwaPresence.issued taken price total)
    intro _ _ _ hit
    obtain ⟨_,yes,res⟩ := CodeRwaGuards.issued hit
    exact yes.trans res.symm
  refine ⟨fun h => (unique ok (methodName.trans same.symm) seen
    (CodeRwaTrace.image ok _) h witness).1,?_⟩
  rintro rfl
  rw [CodeRwaTrace.image ok] at seen
  cases Option.some.inj seen
  exact witness

theorem selected (valid : Valid d) (z : Encoding) (k : Fin v) (a : Fin n)
    (slot : Nat) (op : Action m) :
    let p := choice z d k a slot op
    p.action = method op ∧ Consistent (host z d k a slot op) p (spec p).log := by
  constructor
  · simp only [choice]
    split
    · cases op <;> simp only [CodeRwaShared.missing] <;> (try split) <;> rfl
    · exact CodeRwaSelect.entrypoint ..
  apply consistent (CodeRwaPresence.directory valid z k a slot op)
  intro code lhs rhs hit
  cases found : d.markets (CodeRwaDirectory.target d k op) with
  | some w =>
    simp only [choice,found] at hit ⊢
    obtain ⟨_,yes,res⟩ := CodeRwaGuards.selected hit
    exact yes.trans res.symm
  | none =>
    simp only [choice,found] at hit
    cases op <;> simp only [CodeRwaShared.missing] at hit <;> (try split at hit) <;>
      simp [spec,CodeRwaSpec.abort,CodeRwaSpec.report,CodeRwaSpec.window,CodeRwaSpec.request,
        CodeRwaSpec.settle,CodeRwaSpec.cancel,CodeRwaSpec.controller,CodeRwaSpec.locate] at hit

theorem determined (ok : CodeRwaImage.Checked x) (valid : Valid d)
    (z : Encoding) (k : Fin v) (a : Fin n) (slot : Nat) (op : Action m) :
    (p.action = method op ∧ interpret x.file p = some r ∧
      Consistent (host z d k a slot op) p r.log) ↔
      p = choice z d k a slot op ∧ CodeRwaShared.trace x.file z d k a slot op = some r := by
  obtain ⟨entry,agree⟩ := selected valid z k a slot op
  have run := CodeRwaTrace.image ok (choice z d k a slot op)
  have trace : CodeRwaShared.trace x.file z d k a slot op =
      interpret x.file (choice z d k a slot op) := by
    simp only [CodeRwaShared.trace,choice]
    cases d.markets (CodeRwaDirectory.target d k op) <;> rfl
  rw [trace,run]
  constructor
  · rintro ⟨name,seen,left⟩
    obtain ⟨eq,same⟩ := unique ok (name.trans entry.symm) seen run left agree
    exact ⟨eq,congrArg some same.symm⟩
  · rintro ⟨rfl,eq⟩
    cases Option.some.inj eq
    exact ⟨entry,run,agree⟩

end SoraSwap.CodeRwaHost
