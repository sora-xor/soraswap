/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueAtomic
import SoraSwap.QueuePrivacy

/-! Fee verdicts are compared after hiding waits, speculative steps and
State-only writes. This observer sees the outcomes of the fee checks.
Timing, writer progress and other channels are separate observations. -/
namespace SoraSwap.QueueInterference

open QueueSnapshot (Event action)
open QueueGate (Run Machine observe)
open QueueOwnership (Good)
open QueueLifecycle (Action Result run)
open QueueStore (Store Valid)
open QueueVisibility (Same)
open QueuePrivacy (Trace)

variable {α β : Type}

def operation : Action → Bool
  | .skip => false
  | _ => true

def completed (r : Result) := r != .skipped

def attempted : Result → Bool
  | .queued | .refused | .conflict => true
  | _ => false

def visible (es : List (Event α)) := (es.map action).filter operation

theorem compact (xs : List Action) (s : Store) :
    run s (xs.filter operation) = ((run s xs).1,(run s xs).2.filter completed) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | skip => exact ih s
    | retire is =>
      simp only [List.filter_cons,operation,ite_true,run,QueueLifecycle.step,ih]
      rfl
    | enqueue i q fifo =>
      simp only [List.filter_cons,operation,ite_true,run,ih]
      cases hold : QueueStore.reserve s i q <;> cases fifo <;>
        simp [QueueLifecycle.step,hold,completed]

theorem observations (ys : List Result) :
    (ys.filter completed).filter attempted = ys.filter attempted := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  cases x <;> rfl

variable {m u : Machine α} {n v : Machine β} {xs : List (Event α)} {ys : List (Event β)}
    {a b : List Result} {d : QueueRows.Resource → Prop} {targets : Nat → Prop}

theorem projection (ok : Good m) (steps : Run m xs a u) :
    run (observe m).fees (visible xs) = ((observe u).fees,a.filter completed) := by
  rw [visible,compact,QueueAtomic.store steps ok]

theorem decisions (left : Good m) (right : Good n)
    (first : Run m xs a u) (second : Run n ys b v)
    (prior : Same d targets (observe m).fees (observe n).fees)
    (pair : Trace d targets (visible xs) (visible ys)) :
    a.filter attempted = b.filter attempted ∧ Same d targets (observe u).fees (observe v).fees := by
  obtain ⟨eq,after⟩ := QueuePrivacy.noninterference (QueueOwnership.projection left).1
    (QueueOwnership.projection right).1 prior pair
  rw [projection left first,projection right second] at eq after
  exact ⟨by rw [← observations,← observations b]; exact congrArg (List.filter attempted) eq,after⟩

end SoraSwap.QueueInterference
