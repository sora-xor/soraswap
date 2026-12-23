/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeExecution

/-! Change any prior stack and reserved result contents allowed by
Fresh, while fixing public memory, arguments, registers, gas and host.
Even the binding of the two comparison inputs is invariant. -/
namespace SoraSwap.BridgeIsolation
open CodeC10Guest (execute setup run current)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestPrivacy (Fresh Same observe)
open CodeC10Region (Memory Store)
open CodeC10FrameAccess (Frame)
open BridgeExecution (Supplied Image Silent)
open BridgeOperands (Inputs agrees responds)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

variable {j : Invocation} {d : Frame} {m : Memory} {p : Profile} {home bits : Nat}
  {recipient vault bs : Bytes} {out : Store}

theorem inputs {f i s v} (h : Same s v) :
    Inputs p f home recipient vault i s ↔ Inputs p f home recipient vault i v := by
  simp only [Inputs,BridgeOperands.Home,CodeC10MemoryPort.views h.space,CodeC10MemoryPort.loads h.space,
    current,h.trail,h.regs]

theorem replies {c i s v} (h : Same s v) :
    agrees p c s i = agrees p c v i := by
  unfold agrees
  split <;> simp only [responds,CodeC10GuestPrivacy.bank h,CodeC10MemoryPort.views h.space,
    CodeC10GuestPrivacy.responses h]

theorem supplied (start : setup j.ctx j.root j.regs = some d) (change : Fresh d j.mem m) :
    Supplied j p home recipient vault ↔ Supplied {j with mem := m} p home recipient vault := by
  unfold Supplied
  simp only [execute,start,Option.bind_some]
  constructor
  · intro bound k lt v pass
    obtain ⟨s,old,eq⟩ := CodeC10GuestPrivacy.follows
      (CodeC10GuestPrivacy.symm (CodeC10GuestPrivacy.start change)) v pass
    rw [eq.trail,replies eq,inputs eq]
    exact bound k lt s old
  · intro bound k lt s pass
    obtain ⟨v,other,eq⟩ := CodeC10GuestPrivacy.follows
      (CodeC10GuestPrivacy.start change) s pass
    rw [eq.trail,replies eq,inputs eq]
    exact bound k lt v other

structure Independent (j : Invocation) (out : Store) : Prop where
  completed : j.done = some out
  quiet : Silent j
  privateMemory : ∀ f, setup j.ctx j.root j.regs = some f →
    ∀ l, Fresh f j.mem l →
      let other : Invocation := {j with mem := l}
      other.done = some out ∧ Silent other ∧ j.history = other.history ∧
        ∀ k, (execute j.ctx j.root j.regs j.mem k).map (observe j.ctx f) =
          (execute j.ctx j.root j.regs l k).map (observe j.ctx f)

theorem independent (image : Image j.image.file bits) (root : j.root ∈ j.image.directory)
    (entry : j.root.address / 4 = 1616)
    (args : Supplied j p 0 bs bs) (done : j.done = some out) :
    Independent j out := by
  refine ⟨done,BridgeExecution.silent image root entry args done,?_⟩
  intro f init l fresh
  have same : ({j with mem := l} : Invocation).done = some out :=
    (CodeC10GuestPrivacy.returned init fresh j.steps).symm.trans done
  exact ⟨same,BridgeExecution.silent image root entry ((supplied init fresh).mp args) same,
    CodeC10GuestHistory.hidden init fresh j.steps,CodeC10GuestPrivacy.hidden init fresh⟩

end SoraSwap.BridgeIsolation
