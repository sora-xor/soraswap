/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestJournal
import SoraSwap.CodeC10GuestSequence

/-! Vary unused stack and result bytes independently at the root and
every externally dispatched child. The public host behavior and child
choices are fixed. No agreement of branch outcomes, service windows
or completed journals is required. -/
namespace SoraSwap.CodeC10GuestIsolation
open CodeC10GuestCalls (Invocation Origin place)
open CodeC10GuestTree (Tree Weave Closed Principal)
open CodeC10Guest (setup result)
open CodeC10GuestPrivacy (Fresh)
open CodeC10GuestJournal (windows)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Region (Memory)
open CodeC10GuestHistory (Occurrence)

inductive Same : Invocation → Invocation → Prop where
  | replace {j : Invocation} {m : Memory} :
      (∀ d, setup j.ctx j.root j.regs = some d → Fresh d j.mem m) →
      Same j {j with mem := m}

inductive Children : List Tree → List Tree → Prop where
  | nil : Children [] []
  | cons {j k a b xs ys} :
      Same j k → Children a b → Children xs ys →
      Children (.node j a::xs) (.node k b::ys)

variable {j k : Invocation} {xs ys : List Tree} {vs : List Occurrence}
  {ps qs : List Principal} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {table : Table}

theorem Same.symm (eq : Same j k) : Same k j := by
  cases eq with
  | replace h =>
    refine .replace (fun d init => ?_)
    obtain ⟨out,args⟩ := h d init
    exact ⟨fun i bound other => (out i bound other).symm,fun i hit => (args i hit).symm⟩

theorem Children.symm (eq : Children xs ys) : Children ys xs := by
  induction eq with
  | nil => exact .nil
  | cons h _ _ a b => exact .cons h.symm a b

theorem outputs (same : Same j k) : j.done = k.done ∧ j.calls = k.calls := by
  cases same with
  | @replace m h =>
    cases init : setup j.ctx j.root j.regs with
    | none =>
      simp only [Invocation.calls,Invocation.done,result,init,Option.bind_eq_bind,Option.bind_none]
      trivial
    | some d =>
      exact ⟨CodeC10GuestPrivacy.returned init (h d init) j.steps,
        CodeC10GuestCalls.hidden init (h d init)⟩

theorem weave (old : Weave files bundle table j vs xs ps)
    (same : Same j k) (rest : Children xs ys) : Weave files bundle table k vs ys ps := by
  induction old generalizing k ys with
  | nil => cases rest; exact .nil
  | write op id _ ih =>
    have next := ih same rest
    cases same
    exact .write op id next
  | call id edge origin done _ _ left right =>
    cases rest with
    | cons eq sub tail =>
      have child := left eq sub
      have next := right same tail
      have pass := (outputs eq).2.symm.trans done
      cases same
      cases eq
      exact .call id edge (by exact ⟨origin.member,origin.location⟩) pass child next

theorem unchanged (same : Same j k) (rest : Children xs ys) (old : Closed files bundle table j xs ps) :
    Closed files bundle table k ys ps := by
  obtain ⟨origin,vs,done,record⟩ := old
  refine ⟨?_,vs,(outputs same).2.symm.trans done,weave record same rest⟩
  cases same
  exact ⟨origin.member,origin.location⟩

theorem journal (same : Same j k) (rest : Children xs ys) :
    Closed files bundle table j xs ps ↔ Closed files bundle table k ys ps := by
  exact ⟨unchanged same rest,unchanged same.symm rest.symm⟩

theorem equal (same : Same j k) (rest : Children xs ys)
    (old : Closed files bundle table j xs ps) (new : Closed files bundle table k ys qs) :
    ps = qs := by
  exact CodeC10GuestTree.unique (unchanged same rest old) new

/-- The queue comparison uses exactly the same decoder settings. Nothing
in this statement makes an arbitrary public register into a secret. -/
def Isolated (files : List Loaded) (bundle : List AssetAccess.Entry) (table : Table) :=
  ∀ {j k xs ys}, Same j k → Children xs ys →
    j.done = k.done ∧
    (∀ ps, Closed files bundle table j xs ps ↔ Closed files bundle table k ys ps) ∧
    ∀ ps qs, Closed files bundle table j xs ps → Closed files bundle table k ys qs →
      ps = qs ∧ ∀ {n} (params : List (CodeC10GuestQueue.Settings n)) query fees s,
        CodeC10GuestQueue.replay query fees s (windows ps) params =
        CodeC10GuestQueue.replay query fees s (windows qs) params

theorem isolated (files : List Loaded) (bundle : List AssetAccess.Entry) (table : Table) :
    Isolated files bundle table := by
  intro j k xs ys same rest
  refine ⟨(outputs same).1,fun _ => journal same rest,?_⟩
  intro ps qs old new
  obtain rfl := equal same rest old new
  exact ⟨rfl,fun _ _ _ _ => rfl⟩

end SoraSwap.CodeC10GuestIsolation
