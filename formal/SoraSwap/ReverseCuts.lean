/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscapeRestarts

/-! When scanning from the right, remember the missing left sides of
matches that could end at a cut inside a later JSON escape. -/
namespace SoraSwap.ReverseCuts
open Privacy (Bytes)
open OutputCuts (candidates clear scan)
open OutputEscapes (decode next)

def needs (words : List Bytes) (cut : Bytes) :=
  ((words.flatMap candidates).filter fun p => decide (List.IsPrefix p.2 cut)).map Prod.fst

def avoid (pending : List Bytes) (prior : Bytes) :=
  ∀ w ∈ pending, ¬ List.IsSuffix w prior

def shift (piece : Bytes) (pending : List Bytes) :=
  pending.filterMap fun w =>
    if List.IsSuffix piece w then some (w.take (w.length - piece.length)) else none

def permitted (piece : Bytes) (pending : List Bytes) :=
  !pending.any (fun w => decide (List.IsSuffix w piece))

variable {words pending : List Bytes} {x y piece cut prior w : Bytes}

theorem need : avoid (needs words cut) prior ↔ clear words prior cut = true := by
  simp only [avoid,needs,clear,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Bool.not_eq_true',List.any_eq_false,OutputCuts.crosses]
  constructor
  · intro ok p mem
    exact fun h => ok _ ⟨p,⟨mem,h.2⟩,rfl⟩ h.1
  · rintro ok _ ⟨p,⟨mem,sub⟩,rfl⟩ hit
    exact ok _ mem ⟨hit,sub⟩

theorem empty : avoid (needs words cut) [] := by
  rintro a h sub
  obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨t,_,pair⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  exact (OutputCuts.candidate.mp pair).2.1 (by simpa using sub)

theorem accepts : permitted piece pending = true ↔ avoid pending piece := by
  simp [permitted,avoid]

theorem shifted : w ∈ shift piece pending ↔ w ++ piece ∈ pending := by
  rw [shift,List.mem_filterMap]
  constructor
  · rintro ⟨t,mem,eq⟩
    split at eq
    · rename_i sub
      cases Option.some.inj eq
      rwa [List.suffix_iff_eq_append.mp sub]
    · contradiction
  · intro mem
    refine ⟨_,mem,?_⟩
    simp [List.suffix_append]

theorem append : avoid pending (prior ++ piece) ↔
    permitted piece pending = true ∧ avoid (shift piece pending) prior := by
  rw [accepts]
  constructor
  · intro full
    refine ⟨fun _ mem h => full _ mem (h.trans (List.suffix_append ..)),?_⟩
    rintro w mem ⟨left,rfl⟩
    exact full _ (shifted.mp mem) ⟨left,(List.append_assoc ..).symm⟩
  · rintro ⟨localOK,earlier⟩ w mem ⟨front,eq⟩
    rcases List.append_eq_append_iff.mp eq with ⟨a,first,last⟩ | ⟨a,_,last⟩
    · exact earlier a (shifted.mpr (last ▸ mem)) ⟨front,first.symm⟩
    · exact localOK _ mem ⟨a,last.symm⟩

def push (words : List Bytes) (piece cut : Bytes) (pending : List Bytes) :=
  needs words cut ++ shift piece pending

theorem pushed (ok : permitted piece pending = true) :
    avoid (push words piece cut pending) prior ↔
      clear words prior cut = true ∧ avoid pending (prior ++ piece) := by
  rw [append,← need,and_iff_right ok]
  simp only [push,avoid,List.mem_append,or_imp,forall_and]

theorem pushedEmpty (ok : permitted piece pending = true) :
    avoid (push words piece cut pending) [] := by
  rw [pushed ok,List.nil_append,← need]
  exact ⟨empty,accepts.mp ok⟩

theorem unused : clear words prior [] = true := by
  apply OutputCuts.clear_iff.mpr
  intro w _ a z _ _ slash _ _ sub
  have eq : z = [] := by simpa using sub
  simp [eq] at slash

end SoraSwap.ReverseCuts
