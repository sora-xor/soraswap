/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackState
import SoraSwap.CodeC10RollbackReads

/-! Combine the queue, durable journal and logged reads under one
nested outcome. The context represents the snapshotted authority,
entrypoint authorization, argument record, execution class and batch.
The log at child exit includes the caller's reads. -/
namespace SoraSwap.CodeC10RollbackFinish
open CodeC10RollbackCatalog (Mode)
open CodeC10RollbackHost (Outcome outcome finished)
open CodeC10RollbackState (State Script beginFrame run close)
open CodeC10Queue (Queue Change Valid lookup)
open CodeC10Retention (Counts Below Fits)

structure Frame (E K A W C : Type) where
  queue : Queue E
  durable : State K A W
  context : C
  log : CodeC10RollbackReads.State

variable {E K A W C : Type}

def logAfter (how : Outcome) (limit : Counts)
    (parent child : CodeC10RollbackReads.State) :=
  match how with
  | .commit => child
  | .preserveReads => CodeC10RollbackReads.finish limit parent.toSnapshot child
  | .rollbackAll => {parent with measurementFailed := child.measurementFailed}

variable [DecidableEq K]

structure Child (E K A W : Type) where
  queue : Queue E
  writes : Script K A W
  log : CodeC10RollbackReads.State

def restore (limit : Counts) (before : Frame E K A W C) (later : Child E K A W)
    (how : Outcome) : Frame E K A W C :=
  let (t,update) := run later.writes before.durable
  ⟨CodeC10RollbackHost.finish how before.queue.items.length later.queue,
    close how (update (beginFrame before.durable)) t, before.context,
    logAfter how limit before.log later.log⟩

variable {before : Frame E K A W C} {later : Child E K A W}
  {how : Outcome} {change : Change E} {limit : Counts}

structure Reverted (change : Change E) (before back : Frame E K A W C) : Prop where
  instructions : back.queue.items = before.queue.items
  valid : Valid change back.queue
  definitions : ∀ state, lookup change state back.queue = lookup change state before.queue
  durable : back.durable = before.durable
  context : back.context = before.context

theorem reverted (start : Valid change before.queue) (endOK : Valid change later.queue)
    (prior : List.IsPrefix before.queue.items later.queue.items) (stop : how ≠ .commit) :
    Reverted change before (restore limit before later how) := by
  obtain ⟨same,v,eq⟩ := CodeC10RollbackHost.rejected start endOK prior stop
  exact ⟨same,v,eq,CodeC10RollbackState.rollback _ _ stop,rfl⟩

theorem discarded (start : Valid change before.queue) (endOK : Valid change later.queue)
    (prior : List.IsPrefix before.queue.items later.queue.items)
    {m : Mode} {result : Option Bool} {custody : Bool}
    (fail : result = none ∨ custody = false) :
    let how := outcome m result custody
    let back := restore limit before later how
    finished how true = false ∧ Reverted change before back ∧
      back.log.toSnapshot = before.log.toSnapshot ∧ back.log.complete = before.log.complete := by
  have eq : outcome m result custody = .rollbackAll := by
    rcases fail with rfl|rfl
    · cases custody <;> rfl
    · rfl
  rw [eq]
  exact ⟨rfl,reverted start endOK prior (by decide),rfl,rfl⟩

theorem preserved (finite : Below limit) (start : Valid change before.queue)
    (endOK : Valid change later.queue) (prior : List.IsPrefix before.queue.items later.queue.items)
    {m : Mode} {err : Bool} (quiet : m = .view ∨ err) :
    let how := outcome m (some err) true
    let back := restore limit before later how
    finished how true ∧ Reverted change before back ∧ back.log.reads = later.log.reads ∧
      (back.log.status.refused = false ↔
        before.log.violation = none ∧ later.log.measurementFailed = false ∧
        Fits limit (CodeC10RollbackReads.total before.log.toSnapshot later.log) ∧
        (later.log.complete = true ∨ later.log.violation = none)) := by
  rw [CodeC10RollbackHost.published,ite_eq_left quiet]
  exact ⟨rfl,reverted start endOK prior (by decide),
    (CodeC10RollbackReads.retained limit before.log.toSnapshot later.log).1,
    CodeC10RollbackReads.exact finite⟩

theorem committed (before : Frame E K A W C) (later : Child E K A W) (limit : Counts) :
    let how := outcome .contract (some false) true
    let after := restore limit before later how
    finished how true ∧ after.queue = later.queue ∧ after.context = before.context ∧
      after.durable = (run later.writes before.durable).1 ∧ after.log = later.log :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.CodeC10RollbackFinish
