/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagOrdinary

/-! A reused VM comes either with its private-mode operations or with
an already untagged, ordinary snapshot and no historical operations. -/
namespace SoraSwap.CodeC10TagBoundary
open CodeC10TagStage (Stage start source Sound Pair)
open CodeC10TagMachine (Event)
open CodeC10TagIsolation (Same Parallel)
open CodeC10ScrubState (Image)
open CodeC10ScrubReplay (rebuild withinBounds)
open CodeC10ScrubRegisters (hasPrivate)

structure Past where
  snapshot : Image
  events : List Event

def idle (s : Image) :=
  s.labels.isEmpty && !hasPrivate s.regs && withinBounds s []

def finish (a : Past) : Option Stage :=
  if a.snapshot.zk then CodeC10TagMachine.replay a.snapshot a.events
  else if a.events.isEmpty && idle a.snapshot then some (start a.snapshot) else none

def restore (a : Past) := (finish a).map Stage.vm

def Derived (a : Past) (s : Image) :=
  ∃ p, finish a = some p ∧ p.vm = s ∧ Sound a.snapshot p ∧
    rebuild (source a.snapshot p) = some s ∧
    (a.snapshot.zk = false → a.events = [] ∧ s = a.snapshot ∧
      CodeC10TagOrdinary.Clear (CodeC10TagOrdinary.tags s))

def Alike (a b : Past) := Same a.snapshot b.snapshot ∧ Parallel a.events b.events

variable {s t : Image} {a b : Past} {p : Stage}

theorem still (ok : idle s) :
    Sound s (start s) ∧ CodeC10TagOrdinary.Clear (CodeC10TagOrdinary.tags s) := by
  obtain ⟨off,go⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',hasPrivate,
    List.any_eq_false,List.mem_range] at off
  simp only [withinBounds,Bool.and_eq_true,CodeC10ScrubState.accepted] at go
  exact ⟨CodeC10TagStage.initial go.1.1 ((CodeC10ScrubWalk.validated go.1.1.2.2.2.2).mp go.1.2),
    fun i lt => Bool.eq_false_iff.mpr (off.2 i lt),off.1⟩

theorem restored : restore a = some s ↔ Derived a s := by
  constructor
  · intro hit
    obtain ⟨st,go,rfl⟩ := Option.map_eq_some_iff.mp hit
    refine ⟨st,go,rfl,?_⟩
    unfold finish at go
    split at go
    · rename_i on
      have h := CodeC10TagMachine.sound go
      exact ⟨h.2.1,h.2.2,by simp [on]⟩
    · split at go
      · rename_i ok
        cases Option.some.inj go
        obtain ⟨empty,off⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨checked,clean⟩ := still off
        exact ⟨checked,CodeC10TagStage.sound checked,fun _ => ⟨List.isEmpty_iff.mp empty,rfl,clean⟩⟩
      · contradiction
  · rintro ⟨q,seen,rfl,_⟩
    exact Option.map_eq_some_iff.mpr ⟨q,seen,rfl⟩

theorem paired (eq : Alike a b) : Option.Rel Pair (finish a) (finish b) := by
  rw [finish,finish,← eq.1.1]
  split
  · exact CodeC10TagIsolation.isolated eq.1 eq.2
  · have empty : a.events.isEmpty = b.events.isEmpty := by
      have aux : ∀ {es fs}, Parallel es fs → List.isEmpty es = List.isEmpty fs := by
        intro es fs h
        cases h <;> rfl
      exact aux eq.2
    have off : idle a.snapshot = idle b.snapshot := by
      have bounds : withinBounds a.snapshot [] = withinBounds b.snapshot [] :=
        CodeC10ScrubReplay.rangeCheck
          (a := ⟨a.snapshot,[]⟩) (b := ⟨b.snapshot,[]⟩) ⟨eq.1.2,rfl,fun _ _ h => h⟩
      simp only [idle,eq.1.2.labels,hasPrivate,eq.1.2.tags,bounds]
    rw [← empty,← off]
    split
    · rename_i ok
      exact .some ⟨eq.1.2,CodeC10TagMachine.ordered (still (Bool.and_eq_true_iff.mp ok).2).1⟩
    · exact .none

theorem together (eq : Alike a b) :
    Option.Rel CodeC10ScrubIsolation.Same (restore a) (restore b) := by
  have go := paired eq
  unfold restore
  generalize finish a = x, finish b = y at *
  cases go with
  | none => exact .none
  | some ok => exact .some ok.same

end SoraSwap.CodeC10TagBoundary
