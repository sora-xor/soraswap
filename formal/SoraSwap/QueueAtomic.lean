/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueOwnership

/-! The transaction store linearizes a successful reservation at FIFO
insertion, a failed insertion at rollback, and a State publication at
the fee sweep. The writer's intermediate State fields are unreadable
through a validated view. -/
namespace SoraSwap.QueueAtomic

open QueueClock (Path Tick)
open QueueSnapshot (Cut Captured Event Point action serial)
open QueueGate (Machine Step Run observe physical)
open QueueOwnership (Good)
open QueueLifecycle (Result)

variable {α : Type} {m t : Machine α} {e : Event α} {r : Result}
  {es : List (Event α)} {ys : List Result}

theorem progress (step : Step m e r t) (ok : Good m) :
    Path (physical m.gate) (physical t.gate) := by
  cases step with
  | start _ entered => exact .cons (.start entered) (.refl _)
  | membership | install | sweep | tip =>
    exact .cons (.install (QueueOwnership.writing ok).1) (.refl _)
  | close => exact .cons (.close (QueueOwnership.writing ok).1) (.refl _)
  | refresh replace =>
    cases replace with
    | idle h => exact QueueSnapshot.changed ok.2 h _
    | lane h => exact QueueSnapshot.changed (show QueueOwnership.Age _ _ from ok.2).current h _
    | check h | hold h => exact QueueSnapshot.changed ok.2.1.current h _
  | _ => exact .refl _

theorem path (run : Run m es ys t) (ok : Good m) :
    Path (physical m.gate) (physical t.gate) := by
  induction run with
  | nil => exact .refl _
  | cons step _ ih =>
    exact QueueClock.append (progress step ok) (ih (QueueOwnership.holds step ok))

theorem visible (ok : Good m) {c : Cut α} (read : Captured (physical m.gate) c) :
    c = (observe m).cut := by
  obtain ⟨same,ready⟩ := QueueSnapshot.captured read
  rw [same]
  obtain ⟨g,s⟩ := m
  cases g with
  | writer =>
    have busy := (QueueOwnership.writing ok).1
    have even := ready.2
    simp only [physical] at even busy
    omega
  | _ => rfl

theorem one (step : Step m e r t) (ok : Good m) : serial (observe m) e = (observe t,r) := by
  cases step with
  | refresh replace => cases replace <;> rfl
  | cleanup allowed =>
    rename_i g _
    cases g <;> first | rfl | contradiction
  | deny fail => simp [serial,action,observe,QueueLifecycle.step,fail,
      QueueGate.committed,QueueGate.published,QueueSnapshot.update]
  | insert | conflict =>
    have success := ok.2.2.2.2
    simp [serial,action,observe,QueueLifecycle.step,success,
      QueueGate.committed,QueueGate.published,QueueSnapshot.update]
  | _ => rfl

def replay (p : Point α) : List (Event α) → Point α × List Result
  | [] => (p,[])
  | e :: es =>
    let h := serial p e
    let tail := replay h.1 es
    (tail.1,h.2 :: tail.2)

theorem linear (run : Run m es ys t) (ok : Good m) :
    replay (observe m) es = (observe t,ys) := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    rw [replay,one step ok]
    simp only [ih (QueueOwnership.holds step ok)]

theorem store (run : Run m es ys t) (ok : Good m) :
    QueueLifecycle.run (observe m).fees (es.map action) = ((observe t).fees,ys) := by
  induction run with
  | nil => rfl
  | @cons m u t e es y ys step _ ih =>
    have first : QueueLifecycle.step (observe m).fees (action e) = ((observe u).fees,y) :=
      congrArg (fun z => (z.1.fees,z.2)) (one step ok)
    rw [List.map_cons,QueueLifecycle.run,first]
    simp only [ih (QueueOwnership.holds step ok)]

theorem every_prefix {front back : List (Event α)} (run : Run m (front ++ back) ys t) (ok : Good m) :
    ∃ mid left right, Run m front left mid ∧ Run mid back right t ∧ ys = left ++ right ∧
      replay (observe m) front = (observe mid,left) ∧ Good mid := by
  obtain ⟨mid,a,b,first,rest,rfl⟩ := QueueGate.split run
  exact ⟨mid,a,b,first,rest,rfl,linear first ok,QueueOwnership.history ok first⟩

end SoraSwap.QueueAtomic
