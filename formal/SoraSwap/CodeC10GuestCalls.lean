/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestHistory
import SoraSwap.CodeC10GuestQueue

/-! Extract every principal write and contract dispatch from one completed
invocation. A successful prefix without an outer return cannot contribute
a local journal. The filtered list retains the actual service ordinals. -/
namespace SoraSwap.CodeC10GuestCalls
open AssetAccess (Entry Op)
open CodePolicy (number)
open CodeC10Image (Root subjects)
open CodeC10Guest (Context State result setup execute current)
open CodeC10GuestHistory (Occurrence entry collect)
open CodeC10GuestAssets (At)
open CodeC10GuestPrivacy (Fresh)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10Region (Memory Store)
open CodeC10Policy (Loaded)
open CodeC10Chain (Location)
open CodeC10GuestQueue (Window)

structure Invocation where
  source : Entry
  ctx : Context
  root : Root
  regs : Bank
  mem : Memory
  steps : Nat

def Invocation.image (j : Invocation) := j.ctx.image

def Invocation.done (j : Invocation) := result j.ctx j.root j.regs j.mem j.steps

def Invocation.history (j : Invocation) := collect j.ctx j.root j.regs j.mem j.steps

def relevant (v : Occurrence) := subjects.contains v.id

def Invocation.calls (j : Invocation) : Option (List Occurrence) := do
  let _ ← j.done
  let xs ← j.history
  return xs.filter relevant

structure Origin (files : List Loaded) (bundle : List Entry) (j : Invocation) : Prop where
  member : j.source ∈ bundle
  location : Location files j.source j.image j.root

structure Site where
  image : Loaded
  root : Root
  visit : Occurrence

def place (j : Invocation) (v : Occurrence) : Site := ⟨j.image,j.root,v⟩

def Site.pc (p : Site) := (CodeC10ByteTrace.state p.image.file p.visit.trail).pc

def Site.window (p : Site) : Window := ⟨p.visit.id,p.visit.regs⟩

def Active (p : Site) :=
  ∃ s, At p.image p.root s p.visit.id ∧ p.visit.trail = s.trail ∧
    p.visit.regs = current s ∧ p.visit.ordinal = s.ordinal

variable {j : Invocation} {xs vs : List Occurrence} {v : Occurrence}
  {s : State} {id cut : Nat} {w : Store}

theorem service (v : Occurrence) : relevant v ↔
    v.id = 0xa9 ∨ ∃ op, v.id = number op := by
  simp only [relevant,subjects,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact .inr ⟨.transfer,h⟩
    · exact .inr ⟨.mint,h⟩
    · exact .inr ⟨.burn,h⟩
    · exact .inr ⟨.register,h⟩
    · exact .inl h
  · rintro (h|⟨op,h⟩)
    · simp [h]
    · cases op <;> simp [h,number]

theorem split (ok : j.calls = some vs) :
    ∃ w xs, j.done = some w ∧ j.history = some xs ∧ vs = xs.filter relevant := by
  simp only [Invocation.calls,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨out,done,all,hist,rfl⟩ := ok
  exact ⟨out,all,done,hist,rfl⟩

theorem complete (ok : j.done = some w) : ∃ vs, j.calls = some vs := by
  simp only [Invocation.done,result,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,init,u,ran,close⟩ := ok
  have ex : execute j.ctx j.root j.regs j.mem j.steps = some u :=
    Option.bind_eq_some_iff.mpr ⟨d,init,ran⟩
  obtain ⟨xs,h,_⟩ := CodeC10GuestHistory.collected ex
  refine ⟨xs.filter relevant,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨w,by
    simp only [Invocation.done,result,bind,Option.bind_eq_some_iff]
    exact ⟨d,init,u,ran,close⟩,Option.bind_eq_some_iff.mpr ⟨xs,h,rfl⟩⟩

theorem ordered (ok : j.calls = some vs) :
    vs.Pairwise (fun x y => x.cut < y.cut) := by
  obtain ⟨_,_,_,hist,rfl⟩ := split ok
  exact (CodeC10GuestHistory.ordered hist).filter _

theorem enumerates (ok : j.calls = some vs) :
    v ∈ vs ↔ relevant v ∧ ∃ i < j.steps, ∃ u key,
      execute j.ctx j.root j.regs j.mem i = some u ∧
      fetchAt j.image.file u.trail.frame.pc = some (.syscall key) ∧ v = entry i u key := by
  obtain ⟨_,_,_,hist,rfl⟩ := split ok
  rw [List.mem_filter]
  constructor
  · rintro ⟨mem,use⟩
    obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨i,lt,u,key,ran,hit,_,eq⟩ := (CodeC10GuestHistory.indexed hist).mp h
    exact ⟨use,i,lt,u,key,ran,hit,eq⟩
  · rintro ⟨use,i,lt,u,key,ran,hit,rfl⟩
    exact ⟨List.mem_of_getElem? (CodeC10GuestHistory.indexed (j := u.ordinal) hist |>.mpr
      ⟨i,lt,u,key,ran,hit,rfl,rfl⟩),use⟩

theorem active (ok : j.calls = some vs) (mem : v ∈ vs) : Active (place j v) := by
  obtain ⟨_,i,_,u,key,ran,hit,rfl⟩ := (enumerates ok).mp mem
  exact ⟨u,⟨⟨j.ctx.gas,j.ctx.host,j.regs,j.mem,i,ran⟩,hit⟩,rfl,rfl,rfl⟩

theorem hidden {d} {m : Memory} (init : setup j.ctx j.root j.regs = some d)
    (same : Fresh d j.mem m) : j.calls = ({j with mem := m} : Invocation).calls := by
  simp only [Invocation.calls,Invocation.done,Invocation.history,
    CodeC10GuestHistory.hidden init same,CodeC10GuestPrivacy.returned init same]

end SoraSwap.CodeC10GuestCalls
