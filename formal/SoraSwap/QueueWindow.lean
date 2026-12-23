/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueAtomic

/-! Extract the first completed writer interval from any finite
execution ending with the lane unlocked. Pending cleanup and waits
may occur at every stage. Count journal sweeps, not key occurrences. -/
namespace SoraSwap.QueueWindow

open QueueSnapshot (Event View Cut next)
open QueueGate (Gate Machine Run Stage Step)
open QueueLifecycle (Result)
open QueueStore (Store)

variable {α : Type}

def due : Stage → Bool
  | .swept | .tip => false
  | _ => true

inductive Window (v : View α) (ids : List Nat) : Bool → List (Event α) → Prop
  | done : Window v ids false []
  | wait {b es} : Window v ids b es → Window v ids b (.silent :: es)
  | clean {b es i} : Window v ids b es → Window v ids b (.release i :: es)
  | sweep {es} : Window v ids false es → Window v ids true (.publish v ids :: es)

def journals (es : List (Event α)) :=
  es.filterMap fun e => match e with
    | .publish v ids => some (v,ids)
    | _ => none

def cleaned (es : List (Event α)) :=
  es.filterMap fun e => match e with
    | .release i => some i
    | _ => none

def idle : Gate α → Prop
  | .idle _ => True
  | _ => False

variable {m t : Machine α} {c : Cut α} {v : View α} {ids : List Nat} {b : Bool}
  {s : Store} {stage : Stage} {es : List (Event α)} {ys : List Result}

theorem once (win : Window v ids b es) : journals es = if b then [(v,ids)] else [] := by
  induction win with
  | done => rfl
  | wait _ ih | clean _ ih => exact ih
  | sweep _ ih => exact congrArg (List.cons _) ih

def Closes (m : Machine α) (c : Cut α) (v : View α) (ids : List Nat) (b : Bool)
    (es : List (Event α)) (ys : List Result) (t : Machine α) :=
  ∃ front back left right fees, es = front ++ back ∧ ys = left ++ right ∧
    Window v ids b front ∧ Run m front left ⟨.idle (next c v),fees⟩ ∧
    Run ⟨.idle (next c v),fees⟩ back right t

theorem prepend {p : Machine α} {a : Event α} {y : Result} {owed : Bool}
    (step : Step m a y p) (tail : Closes p c v ids b es ys t)
    (add : ∀ xs, Window v ids b xs → Window v ids owed (a :: xs)) :
    Closes m c v ids owed (a :: es) (y :: ys) t := by
  obtain ⟨l,r,h,k,f,rfl,rfl,win,first,rest⟩ := tail
  exact ⟨_,r,_,k,f,rfl,rfl,add _ win,.cons step first,rest⟩

theorem extract (run : Run m es ys t) (last : idle t.gate)
    (atWriter : m.gate = .writer c v ids stage) : Closes m c v ids (due stage) es ys t := by
  induction run generalizing stage with
  | nil => rw [atWriter] at last; contradiction
  | @cons m p t e es y ys step tail ih =>
    obtain ⟨g,s⟩ := m
    change g = _ at atWriter
    subst g
    cases step with
    | pause => exact prepend (.pause _) (ih last rfl) (fun _ h => .wait h)
    | cleanup allowed => exact prepend (.cleanup allowed) (ih last rfl) (fun _ h => .clean h)
    | refresh h => cases h
    | membership => exact prepend .membership (ih last rfl) (fun _ h => .wait h)
    | install => exact prepend .install (ih last rfl) (fun _ h => .wait h)
    | sweep => exact prepend .sweep (ih last rfl) (fun _ h => .sweep h)
    | tip => exact prepend .tip (ih last rfl) (fun _ h => .wait h)
    | close =>
      exact ⟨[.silent],es,[.skipped],ys,s,rfl,rfl,.wait .done,.cons .close (.nil _),tail⟩

end SoraSwap.QueueWindow
