/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueAtomic
import SoraSwap.QueueVisibility

/-! No journaled write can overtake an admission that owns its view.
For other State writes, relate the exact quote projection at use time
to the earlier observation, without requiring equal whole ledgers. -/
namespace SoraSwap.QueueFresh

open QueueGate (Machine Gate Step Run observe)
open QueueSnapshot (Point Job Cut Event serial action)
open QueueLifecycle (Result)
open QueueOwnership (Good)
open QueueVisibility (Related)
open QueueStore (Store Valid reserve)

variable {α : Type}

def current : Gate α → Prop
  | .lane c r | .check c r _ | .hold c r _ _ => r = c
  | _ => True

def fenced : Event α → Prop
  | .refresh _ => False
  | _ => True

def latest (p : Point α) : Event α → Event α
  | .enqueue x _ fifo => .enqueue x p.cut fifo
  | e => e

def equivalent (p : Point α) : Event α → Prop
  | .enqueue x r _ => p.cut.value.committed x.id = false ∧
      Related (x.price r.value) (x.price p.cut.value)
  | _ => True

def compatible (p : Point α) : List (Event α) → Prop
  | [] => True
  | e :: es => equivalent p e ∧ compatible (serial p e).1 es

def replay (p : Point α) : List (Event α) → Point α × List Result
  | [] => (p,[])
  | e :: es =>
    let h := serial p (latest p e)
    let tail := replay h.1 es
    (tail.1,h.2 :: tail.2)

variable {m t : Machine α} {e : Event α} {y : Result} {es : List (Event α)} {ys : List Result}
  {x : Job α} {r : Cut α} {fifo : Bool}

theorem retained (step : Step m e y t) (held : current m.gate) (alone : fenced e) :
    current t.gate := by
  cases step with
  | view read => exact (QueueSnapshot.captured read).1
  | refresh => contradiction
  | _ => first | exact held | trivial

theorem observation (step : Step m (.enqueue x r fifo) y t) (ok : Good m) :
    r.value.committed x.id = false ∧
    (r = (observe m).cut ∨ r.generation < (observe m).cut.generation) := by
  cases step with
  | deny => exact ⟨ok.2.2,QueueOwnership.freshness ok.2.1⟩
  | insert | conflict => exact ⟨ok.2.2.1,QueueOwnership.freshness ok.2.1⟩

theorem at_use (step : Step m (.enqueue x r fifo) y t) (ok : Good m) (held : current m.gate) :
    r = (observe m).cut ∧ (observe m).cut.value.committed x.id = false := by
  have eq : r = (observe m).cut := by cases step <;> exact held
  exact ⟨eq,eq ▸ (observation step ok).1⟩

theorem relevant (step : Step m e y t) (ok : Good m) (held : current m.gate) :
    equivalent (observe m) e := by
  cases e with
  | enqueue =>
    obtain ⟨eq,mem⟩ := at_use step ok held
    exact ⟨mem,by rw [eq]; exact ⟨rfl,fun _ _ => rfl⟩⟩
  | _ => trivial

theorem isolated (run : Run m es ys t) (ok : Good m) (held : current m.gate)
    (alone : ∀ a ∈ es, fenced a) : compatible (observe m) es ∧ current t.gate := by
  induction run with
  | nil => exact ⟨trivial,held⟩
  | cons step _ ih =>
    obtain ⟨rest,last⟩ := ih (QueueOwnership.holds step ok)
      (retained step held (alone _ List.mem_cons_self))
      (fun _ mem => alone _ (List.mem_cons_of_mem _ mem))
    rw [compatible,QueueAtomic.one step ok]
    exact ⟨⟨relevant step ok held,rest⟩,last⟩

theorem unchanged {s : Store} (valid : Valid s) {q z : QueueStore.Quote}
    (same : Related q z) (j : Nat) : reserve s j q = reserve s j z := by
  have verdict := QueueVisibility.verdict (i := j) valid valid Iff.rfl
    (fun _ _ => .refl _) same
  rw [reserve,reserve,verdict,same.1]

theorem compare {p : Point α} (valid : Valid p.fees) (same : equivalent p e) :
    serial p (latest p e) = serial p e := by
  cases e with
  | enqueue x r fifo =>
    simp [serial,latest,QueueSnapshot.update,action,QueueLifecycle.step,unchanged valid same.2]
  | _ => rfl

theorem live (run : Run m es ys t) (ok : Good m) (safe : compatible (observe m) es) :
    replay (observe m) es = (observe t,ys) := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    rw [compatible] at safe
    have one := QueueAtomic.one step ok
    rw [one] at safe
    rw [replay,compare (QueueOwnership.projection ok).1 safe.1,one]
    simp only [ih (QueueOwnership.holds step ok) safe.2]

theorem serialized (run : Run m es ys t) (ok : Good m) (held : current m.gate)
    (alone : ∀ a ∈ es, fenced a) : replay (observe m) es = (observe t,ys) :=
  live run ok (isolated run ok held alone).1

end SoraSwap.QueueFresh
