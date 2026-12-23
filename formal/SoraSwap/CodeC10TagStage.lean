/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagMemory

/-! One checked edit appends to a newest-first history. Use the derived
label for both reservation and publication. There is no separate stream
of proposed write tags to compare or trust. -/
namespace SoraSwap.CodeC10TagStage
open CodeC10ScrubState (Image ValidImage)
open CodeC10ScrubHistory (Edit apply edit admitted)
open CodeC10ScrubReplay (Source Checked rebuild checked)
open CodeC10ScrubWalk (fits)
open CodeC10ScrubRanges (Covered Canonical)
open CodeC10ScrubRegisters (File valid)
open CodeC10Region (Store Region memory inside)
open CodeC10WordMemory (applyStore)

structure Stage where
  vm : Image
  writes : List Edit

def start (s : Image) : Stage := ⟨s,[]⟩

def source (s : Image) (p : Stage) : Source :=
  ⟨{s with regs := p.vm.regs},p.writes⟩

def change (p : Stage) (f : File) : Stage := {p with vm.regs := f}

def push (p : Stage) (w : Store) (hidden : Bool) (slots : Nat) : Option Stage := do
  guard (fits p.vm.layout p.vm.size w.range)
  let e := Edit.mk w hidden slots
  let labels ← edit p.vm.labels e
  return ⟨{p.vm with mem := applyStore p.vm.mem w, labels},e::p.writes⟩

def Sound (s : Image) (p : Stage) := Checked (source s p) p.vm

structure Pair (p q : Stage) : Prop where
  same : CodeC10ScrubIsolation.Same p.vm q.vm
  ordered : Canonical p.vm.labels

variable {s : Image} {p q t : Stage} {w v : Store} {tag : Bool} {slots : Nat}
    {f g : File}

theorem sound (h : Sound s p) : rebuild (source s p) = some p.vm :=
  checked.mpr h

theorem initial (valid : ValidImage s) (prior : ∀ r ∈ s.labels, fits s.layout s.size r) :
    Sound s (start s) := by
  exact ⟨valid,prior,by simp [source,start],rfl⟩

theorem changed (h : Sound s p) (ok : valid f) : Sound s (change p f) := by
  obtain ⟨image,prior,writes,ran⟩ := h
  rcases p with ⟨u,es⟩
  simp only [source,apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨xs,go,eq⟩ := ran
  refine ⟨⟨image.1,image.2.1,image.2.2.1,ok,image.2.2.2.2⟩,prior,writes,?_⟩
  simp only [source,change,apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨xs,go,congrArg (fun z : Image => {z with regs := f}) eq⟩

theorem pushed : push p w tag slots = some t ↔
    fits p.vm.layout p.vm.size w.range ∧ ∃ ys,
      edit p.vm.labels ⟨w,tag,slots⟩ = some ys ∧
      t = ⟨{p.vm with mem := applyStore p.vm.mem w, labels := ys},⟨w,tag,slots⟩::p.writes⟩ := by
  by_cases ok : fits p.vm.layout p.vm.size w.range
  · simp only [push,guard,ok,ite_true,bind,pure,Option.bind_some,Option.bind_eq_some_iff,
      Option.some.injEq,true_and]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  · simp [push,guard,ok,failure]

theorem extended (h : Sound s p) (go : push p w tag slots = some t) : Sound s t := by
  obtain ⟨fit,ys,run,rfl⟩ := pushed.mp go
  obtain ⟨image,prior,writes,ran⟩ := h
  simp only [source,apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨xs,seen,eq⟩ := ran
  have size := congrArg Image.size eq
  have layout := congrArg Image.layout eq
  have labels : xs = p.vm.labels := congrArg Image.labels eq
  refine ⟨image,prior,?_,?_⟩
  · intro e atList
    rcases List.mem_cons.mp atList with rfl | prev
    · exact (show fits s.layout s.size w.range by rw [← layout,← size] at fit; exact fit)
    · exact writes e prev
  · simp only [source,apply,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
      CodeC10ScrubHistory.replay,seen,Option.bind_some]
    exact ⟨ys,by rw [labels]; exact run,congrArg (fun z : Image =>
      {z with mem := applyStore z.mem w, labels := ys}) eq⟩

theorem files (h : Pair p q) : CodeC10TagRegisters.Same p.vm.regs q.vm.regs :=
  ⟨h.same.tags,h.same.words⟩

theorem replaced (h : Pair p q) (same : CodeC10TagRegisters.Same f g) :
    Pair (change p f) (change q g) :=
  ⟨⟨h.same.layout,h.same.size,h.same.labels,same.tags,h.same.live,same.clear,h.same.log⟩,h.ordered⟩

theorem pairAfter (h : Pair p q) (region : w.range = v.range)
    (publicValues : tag = false → w.byteAt = v.byteAt)
    (one : push p w tag slots = some t) {u : Stage} (two : push q v tag slots = some u) :
    Pair t u := by
  obtain ⟨_,xs,go,rfl⟩ := pushed.mp one
  obtain ⟨_,ys,run,rfl⟩ := pushed.mp two
  have matchEdit : edit q.vm.labels ⟨v,tag,slots⟩ = edit p.vm.labels ⟨w,tag,slots⟩ := by
    simp only [edit,h.same.labels,region]
  rw [matchEdit,go] at run
  cases Option.some.inj run
  obtain ⟨ordered,_,labels⟩ := admitted h.ordered go
  refine ⟨⟨h.same.layout,h.same.size,rfl,h.same.tags,?_,h.same.words,h.same.log⟩,ordered⟩
  intro i miss
  have outside := mt (labels i).mpr miss
  change applyStore _ _ i = applyStore _ _ i
  by_cases inRange : inside w.range i
  · have untagged : tag = false := by
      simp only [inRange,ite_true] at outside
      exact Bool.eq_false_iff.mpr outside
    simp only [applyStore,memory,← region,inRange,ite_true,publicValues untagged]
  · simp only [inRange,Bool.false_eq_true,ite_false] at outside
    simp only [applyStore,memory,← region,inRange,Bool.false_eq_true,ite_false,h.same.live i outside]

theorem together (h : Pair p q) (region : w.range = v.range)
    (publicValues : tag = false → w.byteAt = v.byteAt) :
    Option.Rel Pair (push p w tag slots) (push q v tag slots) := by
  have both : (push p w tag slots).isSome = (push q v tag slots).isSome := by
    unfold push
    have same : edit p.vm.labels ⟨w,tag,slots⟩ = edit q.vm.labels ⟨v,tag,slots⟩ := by
      simp only [edit,h.same.labels,region]
    simp only [guard,h.same.layout,h.same.size,region,same]
    split
    · cases edit q.vm.labels ⟨v,tag,slots⟩ <;> rfl
    · rfl
  cases one : push p w tag slots <;> cases two : push q v tag slots
  · exact .none
  · simp [one,two] at both
  · simp [one,two] at both
  · exact .some (pairAfter h region publicValues one two)

end SoraSwap.CodeC10TagStage
