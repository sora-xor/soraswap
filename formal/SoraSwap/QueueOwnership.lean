/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueGate

/-! The provisional fee is visible only to the mutator. A captured
view can become old, but only by a real advance of the State clock. -/
namespace SoraSwap.QueueOwnership

open QueueClock (Path)
open QueueSnapshot (Cut Ready Captured Job Event next)
open QueueStore (Store Valid reserve)
open QueueGate (Machine Gate Step Run physical published committed observe)
open QueueLifecycle (Result)

variable {α : Type}

structure Age (c r : Cut α) : Prop where
  current : Ready c
  sampled : Ready r
  elapsed : Path r c

def Owns (s : Store) : Gate α → Prop
  | .idle c => Ready c
  | .lane c r => Age c r
  | .check c r x => Age c r ∧ r.value.committed x.id = false
  | .hold c r x old => Age c r ∧ r.value.committed x.id = false ∧ Valid old ∧
      reserve old x.id (x.price r.value) = some s
  | .writer c _ ids _ => Ready c ∧ c.generation + 2 < QueueClock.modulus ∧ ids ≠ []

def Good (m : Machine α) := Valid m.fees ∧ Owns m.fees m.gate

variable {m t : Machine α} {e : Event α} {result : Result}
  {es : List (Event α)} {ys : List Result} {c r : Cut α} {s : Store}

theorem from_read (ok : Captured c r) : Age c r := by
  obtain ⟨rfl,ready⟩ := QueueSnapshot.captured ok
  exact ⟨ready,ready,.refl _⟩

theorem later (age : Age c r) (bound : c.generation + 2 < QueueClock.modulus)
    (v : QueueSnapshot.View α) : Age (next c v) r :=
  ⟨QueueSnapshot.ready_next age.current bound v,age.sampled,
    QueueClock.append age.elapsed (QueueSnapshot.changed age.current bound v)⟩

theorem freshness (age : Age c r) : r = c ∨ r.generation < c.generation := by
  have le := (QueueClock.monotone age.elapsed age.sampled.1).2
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · exact .inl (QueueClock.unchanged age.elapsed age.sampled.1
      (QueueClock.accepted.mpr ⟨eq,age.current.2⟩))
  · exact .inr lt

theorem initial (ready : Ready c) (valid : Valid s) :
    Good (α := α) ⟨.idle c,s⟩ :=
  ⟨valid,ready⟩

theorem holds (h : Step m e result t) (ok : Good m) : Good t := by
  obtain ⟨valid,own⟩ := ok
  cases h with
  | pause => exact ⟨valid,own⟩
  | view read => exact ⟨valid,from_read read⟩
  | unlock => exact ⟨valid,(show Age _ _ from own).current⟩
  | lock mem => exact ⟨valid,own,mem⟩
  | cancel | deny => exact ⟨valid,own.1⟩
  | reserveFee reserved =>
    exact ⟨(QueueStore.posted valid reserved).1,own.1,own.2,valid,reserved⟩
  | insert => exact ⟨valid,own.1⟩
  | conflict => exact ⟨QueueStore.released valid _,own.1⟩
  | @cleanup s g i allowed =>
    refine ⟨QueueStore.released valid i,?_⟩
    cases g <;> first | exact own | contradiction
  | refresh update =>
    refine ⟨valid,?_⟩
    cases update with
    | idle bound => exact QueueSnapshot.ready_next own bound _
    | lane bound => exact later own bound _
    | check bound | hold bound => exact ⟨later own.1 bound _,own.2⟩
  | start nonempty begun => exact ⟨valid,own,(QueueClock.enter.mp begun).2.1,nonempty⟩
  | membership | install | tip => exact ⟨valid,own⟩
  | sweep => exact ⟨(QueueLifecycle.sweep valid _).1,own⟩
  | close => exact ⟨valid,QueueSnapshot.ready_next own.1 own.2.1 _⟩

theorem history (ok : Good m) (run : Run m es ys t) : Good t := by
  induction run with
  | nil => exact ok
  | cons step _ ih => exact ih (holds step ok)

theorem projection (ok : Good m) : Valid (observe m).fees ∧ Ready (observe m).cut := by
  obtain ⟨g,s⟩ := m
  obtain ⟨valid,own⟩ := ok
  cases g with
  | idle => exact ⟨valid,own⟩
  | lane => exact ⟨valid,(show Age _ _ from own).current⟩
  | check => exact ⟨valid,own.1.current⟩
  | hold => exact ⟨own.2.2.1,own.1.current⟩
  | writer _ _ _ stage =>
    constructor
    · exact valid
    · cases stage <;> first | exact own.1 | exact QueueSnapshot.ready_next own.1 own.2.1 _

theorem writing {v : QueueSnapshot.View α} {ids : List Nat} {stage : QueueGate.Stage}
    (ok : Good ⟨.writer c v ids stage,s⟩) :
    (physical (.writer c v ids stage)).generation % 2 = 1 ∧ ids ≠ [] := by
  have even : c.generation % 2 = 0 := ok.2.1.2
  exact ⟨by simp only [physical]; omega,ok.2.2.2⟩

end SoraSwap.QueueOwnership
