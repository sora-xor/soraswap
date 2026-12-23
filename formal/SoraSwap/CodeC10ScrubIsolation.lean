/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubState

/-! The observable state for later programs excludes raw access diagnostics.
The comparison allows different captured bytes and different tagged words,
including in runs where either preflight refuses the entire cleanup. -/
namespace SoraSwap.CodeC10ScrubIsolation
open CodeC10Region (Region Memory)
open CodeC10ControlStep (Bank)
open CodeC10ScrubRanges (Covered)
open CodeC10ScrubRegisters (secret)
open CodeC10ScrubRecorder (Log Ready)
open CodeC10ScrubState (Image ValidImage Admitted clean done admitted cleaned)

def footprint (d : Log) := (d.started,d.capacity,d.ordinal,d.rows.length)

structure Same (s t : Image) : Prop where
  layout : s.layout = t.layout
  size : s.size = t.size
  labels : s.labels = t.labels
  tags : s.regs.tags = t.regs.tags
  live : ∀ i, ¬Covered s.labels i → s.mem i = t.mem i
  words : ∀ i, ¬secret s.regs i → s.regs.words i = t.regs.words i
  log : s.recorder.map footprint = t.recorder.map footprint

structure Reused where
  bytes : Memory
  bank : Bank

def reuse (s : Image) : Reused := ⟨s.mem,s.regs.words⟩

variable {s t u v : Image} {d e : Log} {xs : List Region} {size : Nat}

theorem Same.symm (h : Same s t) : Same t s := by
  refine ⟨h.layout.symm,h.size.symm,h.labels.symm,h.tags.symm,?_,?_,h.log.symm⟩
  · intro i miss
    exact (h.live i (by rwa [h.labels])).symm
  · intro i miss
    exact (h.words i (by simpa only [secret,h.tags] using miss)).symm

theorem valid (h : Same s t) : ValidImage s ↔ ValidImage t := by
  have zero := h.words 0 (by simp [secret])
  simp only [ValidImage,CodeC10ScrubRegisters.valid,h.layout,h.size,h.labels,h.tags,zero]

theorem enough (h : footprint d = footprint e) : Ready d size xs ↔ Ready e size xs := by
  simp only [footprint,Prod.mk.injEq] at h
  simp only [Ready,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem permits (h : Same s t) : Admitted s → Admitted t := by
  rintro ⟨ok,all,logs⟩
  refine ⟨(valid h).mp ok,by rwa [← h.labels,← h.size,← h.layout],?_⟩
  intro live d eq
  have found := h.log
  rw [eq,Option.map_some,Option.map_eq_some_iff] at found
  obtain ⟨e,record,shape⟩ := found
  rw [← h.size,← h.labels]
  exact (enough shape).mp (logs (by rwa [h.labels]) e record)

theorem next (h : Same s t) (first : clean s = some u) (second : clean t = some v) :
    reuse u = reuse v := by
  obtain ⟨ok,_,_,_,rfl⟩ := cleaned.mp first
  obtain ⟨_,_,_,_,rfl⟩ := cleaned.mp second
  have mem := CodeC10ScrubWalk.identical ok.2.2.2.2 h.live
  have regs := CodeC10ScrubRegisters.identical h.tags h.words
  simp only [reuse,CodeC10ScrubState.after,mem,← h.labels,regs]

theorem isolated (h : Same s t) : (clean s).map reuse = (clean t).map reuse := by
  cases left : clean s with
  | none =>
    cases right : clean t with
    | none => rfl
    | some v =>
      obtain ⟨_,go⟩ := admitted.mpr (permits h.symm (admitted.mp ⟨v,right⟩))
      rw [left] at go
      contradiction
  | some u =>
    obtain ⟨_,go⟩ := admitted.mpr (permits h (admitted.mp ⟨u,left⟩))
    rw [go,Option.map_some,Option.map_some,next h left go]

theorem bind {α : Type} (h : Same s t) (run : Reused → Option α) :
    (clean s).bind (fun result => run (reuse result)) =
    (clean t).bind (fun result => run (reuse result)) := by
  have eq := congrArg (fun z => Option.bind z run) (isolated h)
  simpa only [Option.bind_map,Function.comp_def] using eq

end SoraSwap.CodeC10ScrubIsolation
