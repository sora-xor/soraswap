/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Lifecycle

/-!
Marker projection of a root lifecycle invocation, including an empty
queue. The host stages one deletion before executing the hook. It drains
the overlay only on success, rechecking the pending record, active index,
and (for Kaizen) scalar initialization on both sides of the queue.
An aborted attempt retains its opening marker store.

All observations refer to one selected contract. Keys below are physical
marker paths. Distinct addresses need not be assumed to have distinct
digests. The reader supplies the actual key, decoded observations and
authenticated hook kind. Scalar names select paths within this contract.
-/
namespace SoraSwap.NativeC10Completion
open NativeC10Lifecycle (Marker permits unchanged)
open CodeC10Selectors (Kind)
open SigningFiles (Bytes)

abbrev Markers := String → Marker

structure Hook where
  key : String
  kind : Kind
  code : Nat
  expected : Marker

structure World (α : Type) where
  markers : Markers
  active : Option Nat
  stored : String → Option Bytes
  context : α

structure Scalar where
  name : String
  schema : Nat

inductive Outcome where
  | success
  | returnedError
  | trap
  | noOp
  deriving DecidableEq

/-- The overlay is fixed for this invocation. None means no write, and
some none is an explicit deletion. The marker deletion is modeled below.
The external adapter supplies the authorized overlay, upgrade plan from
both authenticated artifacts, and the value validator for each schema.
step is a tentative effect, including its ordinary executor checks.
publish requires durable writes and enclosing transaction commit to succeed. -/
structure Hooks (α β : Type) where
  root : World α → Bool
  durable : World α → Bool
  overlay : String → Option (Option Bytes)
  added : World α → Nat → Nat → Option (List Scalar)
  wellTyped : Nat → Bytes → Bool
  effectAuth : World α → β → Bool
  step : World α → β → Option (World α)
  publish : World α → Bool

variable {α β : Type} {s t : World α} {h : Hooks α β} {x : Hook}
  {xs : List β} {result : Outcome} {out : Markers} {key : String}

def eligible (x : Hook) :=
  decide (x.kind = .hajimari ∨ x.kind = .kaizen) && permits x.expected x.code x.kind

theorem branded : eligible x = true ↔
    (x.kind = .hajimari ∧ ∃ id, x.expected = .hajimari id x.code) ∨
    (x.kind = .kaizen ∧ ∃ id old, x.expected = .kaizen id old x.code) := by
  cases k : x.kind <;> simp [eligible,k,NativeC10Lifecycle.dispatch]

def value (h : Hooks α β) (s : World α) (name : String) :=
  (h.overlay name).getD (s.stored name)

def schema (h : Hooks α β) (x : Hook) (s : World α) :=
  match x.expected with
  | .kaizen _ old newCode =>
    (h.added s old newCode).any fun (fields : List Scalar) =>
      fields.all fun f => (value h s f.name).any (h.wellTyped f.schema)
  | .hajimari .. => true
  | _ => false

theorem initialized {id old newCode : Nat}
    (hook : x.expected = .kaizen id old newCode) :
    schema h x s = true ↔ ∃ fields, h.added s old newCode = some fields ∧
      ∀ f ∈ fields, ∃ bytes, value h s f.name = some bytes ∧ h.wellTyped f.schema bytes = true := by
  simp only [schema,hook,Option.any_eq_true,List.all_eq_true]

theorem deleted {id old newCode : Nat} {fields : List Scalar} {f : Scalar}
    (hook : x.expected = .kaizen id old newCode)
    (plan : h.added s old newCode = some fields) (needed : f ∈ fields)
    (removed : h.overlay f.name = some none) : schema h x s = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,found,valid⟩ := (initialized hook).mp ok
  cases Option.some.inj (found.symm.trans plan)
  obtain ⟨_,read,_⟩ := valid f needed
  simp [value,removed] at read

def ready (h : Hooks α β) (x : Hook) (s : World α) :=
  unchanged x.expected (s.markers x.key) x.code s.active &&
    h.root s && h.durable s && schema h x s

def queue (h : Hooks α β) : World α → List β → Option (World α)
  | s, [] => some s
  | s, e :: es => do
    guard (h.root s && h.effectAuth s e)
    let t ← h.step s e
    guard (h.root t && h.effectAuth t e)
    queue h t es

theorem cons {e : β} : queue h s (e :: xs) = some t ↔
    h.root s = true ∧ h.effectAuth s e = true ∧ ∃ u, h.step s e = some u ∧
      h.root u = true ∧ h.effectAuth u e = true ∧ queue h u xs = some t := by
  simp [queue,guard,Option.bind_eq_some_iff,and_assoc]

theorem position {pre post : List β} {e : β}
    (done : queue h s (pre ++ e :: post) = some t) :
    ∃ a b, queue h s pre = some a ∧ h.root a = true ∧ h.effectAuth a e = true ∧
      h.step a e = some b ∧ h.root b = true ∧ h.effectAuth b e = true ∧
      queue h b post = some t := by
  induction pre generalizing s with
  | nil =>
    obtain ⟨root,auth,b,step,rest⟩ := cons.mp done
    exact ⟨s,b,rfl,root,auth,step,rest⟩
  | cons first pre ih =>
    obtain ⟨root,auth,u,step,live,permit,rest⟩ := cons.mp done
    obtain ⟨a,b,prior,ok⟩ := ih rest
    exact ⟨a,b,cons.mpr ⟨root,auth,u,step,live,permit,prior⟩,ok⟩

def erase (x : Hook) (ms : Markers) : Markers :=
  fun k => if k = x.key then .absent else ms k

/-- None describes no committed completion. A returned error or a
validation-fee no-op can be a successful outer invocation with no writes. -/
def run (h : Hooks α β) (x : Hook) (result : Outcome) (s : World α) (xs : List β) :
    Option Markers := do
  guard (result = .success)
  guard (eligible x && ready h x s && xs.all (h.effectAuth s))
  let t ← queue h s xs
  guard (ready h x t && h.publish t)
  return erase x t.markers

def commit (h : Hooks α β) (x : Hook) (result : Outcome) (s : World α) (xs : List β) :=
  (run h x result s xs).getD s.markers

structure Checked (h : Hooks α β) (x : Hook) (s : World α) : Prop where
  marker : s.markers x.key = x.expected
  active : s.active = some x.code
  authority : h.root s = true
  overlay : h.durable s = true
  initialized : schema h x s = true

theorem checked : ready h x s = true ↔ Checked h x s := by
  simp only [ready,unchanged,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,fun ok =>
    ⟨⟨⟨⟨ok.marker,ok.active⟩,ok.authority⟩,ok.overlay⟩,ok.initialized⟩⟩

theorem permitted (selected : eligible x = true) (seen : Checked h x s) :
    permits (s.markers x.key) x.code x.kind = true := by
  have same : unchanged x.expected (s.markers x.key) x.code s.active = true := by
    simp [unchanged,seen.marker,seen.active]
  exact (NativeC10Lifecycle.completion (Bool.and_eq_true_iff.mp selected).2 same).2.2

theorem applied : run h x result s xs = some out ↔
    result = .success ∧ eligible x = true ∧ Checked h x s ∧
    (∀ e ∈ xs, h.effectAuth s e = true) ∧ ∃ t, queue h s xs = some t ∧
      Checked h x t ∧ h.publish t = true ∧ erase x t.markers = out := by
  simp [run,guard,Option.bind_eq_some_iff,checked,and_assoc]

theorem empty : run h x result s [] = some out ↔
    result = .success ∧ eligible x = true ∧ Checked h x s ∧
    h.publish s = true ∧ erase x s.markers = out := by
  simp [applied,queue]

theorem rollback (failed : run h x result s xs = none) :
    commit h x result s xs = s.markers := by
  rw [commit,failed,Option.getD_none]

theorem interrupted (failure : result ≠ .success) :
    commit h x result s xs = s.markers := by
  apply rollback
  simp [run,guard,failure]

theorem stale (changed : s.markers x.key ≠ x.expected ∨ s.active ≠ some x.code) :
    run h x result s xs = none := by
  cases eq : run h x result s xs with
  | none => rfl
  | some ms =>
    obtain ⟨_,_,seen,_⟩ := applied.mp eq
    exact False.elim (changed.elim (· seen.marker) (· seen.active))

theorem replaced (effects : queue h s xs = some t)
    (changed : t.markers x.key ≠ x.expected ∨ t.active ≠ some x.code) :
    commit h x result s xs = s.markers := by
  apply rollback
  cases eq : run h x result s xs with
  | none => rfl
  | some ms =>
    obtain ⟨_,_,_,_,_,actual,seen,_⟩ := applied.mp eq
    cases Option.some.inj (actual.symm.trans effects)
    exact False.elim (changed.elim (· seen.marker) (· seen.active))

theorem consumed (ok : run h x result s xs = some out) :
    out x.key = .absent ∧ s.markers x.key = x.expected ∧ x.expected ≠ .absent ∧
    ∀ k, k ≠ x.key → ∀ t, queue h s xs = some t → out k = t.markers k := by
  obtain ⟨_,allowed,before,_,u,steps,_,_,rfl⟩ := applied.mp ok
  refine ⟨by simp [erase],before.marker,?_,?_⟩
  · rcases branded.mp allowed with ⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ <;> simp [eq]
  · intro k ne t hit
    cases Option.some.inj (steps.symm.trans hit)
    simp [erase,ne]

theorem persisted (pending : s.markers x.key ≠ .absent) :
    commit h x result s xs x.key = .absent ↔ ∃ ms, run h x result s xs = some ms := by
  cases eq : run h x result s xs with
  | none => simp [rollback eq,pending]
  | some ms => simp [commit,eq,(consumed eq).1]

theorem emptyFrame (other : key ≠ x.key) :
    commit h x result s [] key = s.markers key := by
  cases eq : run h x result s [] with
  | none => rw [rollback eq]
  | some ms =>
    obtain ⟨_,_,_,_,rfl⟩ := empty.mp eq
    simp [commit,eq,erase,other]

theorem replay {δ : Type} {g : Hooks α δ} {ys : List δ} {later : Outcome}
    (ok : run h x result s xs = some out) (persisted : t.markers x.key = out x.key) :
    run g x later t ys = none := by
  obtain ⟨deleted,_,different,_⟩ := consumed ok
  exact stale (.inl (by rw [persisted,deleted]; exact Ne.symm different))

/-- A new successful hook at that physical key requires a newly present
marker, even if it changes the expected transition or hook kind. -/
theorem noReentry {δ : Type} {g : Hooks α δ} {ys : List δ} {later : Outcome} {y : Hook}
    (ok : run h x result s xs = some out) (persisted : t.markers x.key = out x.key)
    (same : y.key = x.key) : run g y later t ys = none := by
  cases eq : run g y later t ys with
  | none => rfl
  | some ms =>
    obtain ⟨_,seen,required,_⟩ := consumed eq
    rw [same,persisted,(consumed ok).1] at seen
    exact False.elim (required seen.symm)

theorem upgrade {id old : Nat} (hook : x.expected = .kaizen id old x.code)
    (ok : run h x result s xs = some out) (effects : queue h s xs = some t) :
    ∀ w, w = s ∨ w = t → ∃ fields, h.added w old x.code = some fields ∧
      ∀ f ∈ fields, ∃ bytes, value h w f.name = some bytes ∧ h.wellTyped f.schema bytes = true := by
  obtain ⟨_,_,first,_,_,actual,last,_⟩ := applied.mp ok
  cases Option.some.inj (actual.symm.trans effects)
  rintro _ (rfl | rfl)
  · exact (initialized hook).mp first.initialized
  · exact (initialized hook).mp last.initialized

theorem preserved (effects : queue h s xs = some t)
    (stable : ∀ a e b, e ∈ xs → h.step a e = some b → b.markers key = a.markers key) :
    t.markers key = s.markers key := by
  induction xs generalizing s with
  | nil =>
    cases Option.some.inj effects
    rfl
  | cons e es ih =>
    obtain ⟨_,_,u,step,_,_,tail⟩ := cons.mp effects
    exact (ih tail (fun a i b mem => stable a i b (List.mem_cons_of_mem e mem))).trans
      (stable s e u List.mem_cons_self step)

theorem unrelated (other : key ≠ x.key)
    (stable : ∀ a e b, e ∈ xs → h.step a e = some b → b.markers key = a.markers key) :
    commit h x result s xs key = s.markers key := by
  cases eq : run h x result s xs with
  | none => rw [rollback eq]
  | some ms =>
    obtain ⟨_,_,_,_,t,steps,_⟩ := applied.mp eq
    rw [commit,eq,Option.getD_some,(consumed eq).2.2.2 key other t steps]
    exact preserved steps stable

end SoraSwap.NativeC10Completion
