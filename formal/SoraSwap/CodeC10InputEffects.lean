/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputSteps

/-! At the exact input occurrence, prove register and memory effects.
Allocations along an arbitrary successful path are ordered, even with
intervening spills, public replacements or repeated record selections. -/
namespace SoraSwap.CodeC10InputEffects
open CodeC10InputSteps (Action State Command Chain)
open CodeC10InputTransport (Packet width)
open CodeC10InputHost (Grant Requested)
open CodeC10Image (File)
open CodeC10TagMachine (Event)
open CodeC10TagStage (Stage)
open CodeC10Region (Region Store inside)
open CodeC10ScrubRanges (Canonical Covered)

def allocated : Event → Option Region
  | .receive w _ => some w.range
  | _ => none

def spans (es : List Event) := es.filterMap allocated

def Ordered (s t : State) (es : List Event) :=
  (∀ r ∈ spans es, 0x100000 + s.cursor ≤ r.start ∧ r.start < r.stop ∧
    r.stop ≤ 0x100000 + t.cursor) ∧
  (spans es).Pairwise (fun r v => r.stop ≤ v.start)

variable {s t u : State} {f : File} {rs : Packet} {c : Command} {e : Event}
    {cs : List Command} {es : List Event} {p q : Stage} {w : Store} {k : Nat}

theorem placed (ok : Canonical p.vm.labels)
    (go : CodeC10TagMachine.receive p w k = some q) :
    q.vm.regs.words 10 = BitVec.ofNat 64 w.range.start ∧ q.vm.regs.tags 10 = true ∧
    (∀ j, j ≠ 10 → q.vm.regs.words j = p.vm.regs.words j ∧
      q.vm.regs.tags j = p.vm.regs.tags j) ∧
    (∀ i, inside w.range i → Covered q.vm.labels i ∧ q.vm.mem i = w.byteAt (i-w.range.start)) ∧
    (∀ i, ¬inside w.range i →
      (Covered q.vm.labels i ↔ Covered p.vm.labels i) ∧ q.vm.mem i = p.vm.mem i) := by
  obtain ⟨_,_,z,act,rfl⟩ := CodeC10TagMachine.received go
  obtain ⟨_,ys,edit,rfl⟩ := CodeC10TagStage.pushed.mp act
  have labels := (CodeC10ScrubHistory.admitted ok edit).2.2
  have dest := CodeC10TagRegisters.atDest (show 10 ≠ 0 by decide) p.vm.regs
    (BitVec.ofNat 64 w.range.start) true
  refine ⟨dest.1,dest.2,fun _ h => CodeC10TagRegisters.other h _ _ _,?_,?_⟩
  · intro i hit
    refine ⟨(labels i).mpr (by simp only [hit,ite_true]),?_⟩
    change CodeC10WordMemory.applyStore _ _ _ = _
    simp [CodeC10WordMemory.applyStore,CodeC10Region.memory,hit]
  · intro i miss
    exact ⟨by simpa only [miss,Bool.false_eq_true,ite_false] using! labels i,CodeC10WordMemory.untouched w miss⟩

theorem operation {word n : Nat} (ok : Canonical s.stage.vm.labels)
    (one : Action f rs s ⟨.input word k,n⟩ e t) :
    ∃ g : Grant, Requested rs s.stage.vm s.cursor (s.gas-n) g ∧
      e = .receive g.write k ∧ t.cursor = g.cursor ∧
      t.stage.vm.regs.words 10 = BitVec.ofNat 64 (0x100000+s.cursor) ∧
      t.stage.vm.regs.tags 10 = true ∧
      (∀ i, i < width g.value →
        Covered t.stage.vm.labels (0x100000+s.cursor+i) ∧
        t.stage.vm.mem (0x100000+s.cursor+i) = CodeC10InputHost.payload g.value i) ∧
      ∀ i, width g.value ≤ i →
        t.stage.vm.mem (0x100000+s.cursor+i) = s.stage.vm.mem (0x100000+s.cursor+i) := by
  obtain ⟨r,tr,_,g,rfl,cur,req,_⟩ := one.service
  rw [CodeC10TagWords.translate] at tr
  split at tr
  · cases Option.some.inj tr
    have act := one.executed
    rw [req.bytes] at act
    obtain ⟨value,tag,_,hit,miss⟩ := placed ok act
    refine ⟨g,req,rfl,cur,value,tag,?_,?_⟩
    · intro i lt
      have h := hit (0x100000+s.cursor+i) (by simp [CodeC10InputHost.block,inside,lt])
      exact ⟨h.1,by simpa only [CodeC10InputHost.block,Nat.add_sub_cancel_left] using h.2⟩
    · intro i le
      exact (miss (0x100000+s.cursor+i) (by simp [CodeC10InputHost.block,inside,le])).2
  · contradiction

theorem extent {r : Region} (one : Action f rs s c e t) (found : allocated e = some r) :
    r.start = 0x100000 + s.cursor ∧ r.start < r.stop ∧ r.stop ≤ 0x100000 + t.cursor := by
  obtain ⟨rec,tr,_,used⟩ := one.service
  rcases c with ⟨op,n⟩
  cases op with
  | data w k =>
    obtain ⟨rfl,_⟩ := used
    simp only [CodeC10TagWords.translate,Option.bind_eq_some_iff] at tr
    obtain ⟨a',_,eq⟩ := tr
    cases a' <;> simp [CodeC10TagWords.scalar] at eq <;>
      subst e <;> contradiction
  | publish =>
    obtain ⟨rfl,_⟩ := used
    cases Option.some.inj tr
    contradiction
  | input w k =>
    obtain ⟨g,rfl,cur,req,_⟩ := used
    rw [CodeC10TagWords.translate] at tr
    split at tr
    · cases Option.some.inj tr
      cases Option.some.inj found
      rw [req.bytes,cur,req.cursor]
      have pos : 83 ≤ width g.value := by
        rw [width,NumericFrame.length,NumericFrame.body_size]
        omega
      simp only [CodeC10InputHost.block,CodeC10InputHost.next,CodeC10ArgumentHeap.align]
      exact ⟨trivial,by omega,by omega⟩
    · contradiction

theorem ordered (go : Chain f rs s cs es t) : Ordered s t es := by
  induction go with
  | nil => simp [Ordered,spans]
  | @cons s v t c cs e es one tail ih =>
    have last := (CodeC10InputSteps.totals tail).2.2.1
    have grow := one.grows
    have small : ∀ r ∈ spans es, 0x100000 + s.cursor ≤ r.start ∧ r.start < r.stop ∧
        r.stop ≤ 0x100000 + t.cursor := by
      intro r mem
      have h := ih.1 r mem
      exact ⟨by omega,h.2⟩
    cases get : allocated e with
    | none =>
      simp only [Ordered,spans,List.filterMap_cons,get]
      exact ⟨small,ih.2⟩
    | some r =>
      obtain ⟨start,pos,stop⟩ := extent one get
      simp only [Ordered,spans,List.filterMap_cons,get,List.forall_mem_cons,List.pairwise_cons]
      refine ⟨⟨⟨by omega,pos,by omega⟩,small⟩,?_,ih.2⟩
      intro a mem
      exact Nat.le_trans stop (ih.1 _ mem).1

end SoraSwap.CodeC10InputEffects
