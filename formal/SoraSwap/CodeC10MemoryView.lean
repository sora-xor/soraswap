/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10WordMemory

/-! Two memories may differ on old stack bytes and on the initial result
area. The relation grows when a frame writes or returns initialized bytes.
Inactive frames retain their own records until the child finishes. -/
namespace SoraSwap.CodeC10MemoryView
open CodeC10Region (Region Store Memory Written EqualOn contains inside ready)
open CodeC10FrameAccess (Frame permit floor child root)
open CodeC10WordMemory (applyStore window load)
open CodeC10ControlStep (Bank)
open CodeC10FrameReturn (finish)

structure Slot where
  desc : Frame
  writes : List Store

abbrev Frames := List Slot

def fresh (f : Frame) : Slot := ⟨f,[]⟩
def add (s : Slot) (w : Store) : Slot := ⟨s.desc,w::s.writes⟩

def knows (s : Slot) (i : Nat) :=
  inside s.desc.args i ∨ Written s.desc.stack s.writes i ∨ Written s.desc.results s.writes i

def exposed (fs : Frames) (i : Nat) :=
  (i < floor ∧ ∀ s ∈ fs, ¬inside s.desc.results i) ∨ ∃ s ∈ fs, knows s i

def Agree (fs : Frames) (m n : Memory) := ∀ i, exposed fs i → m i = n i

def legal (s : Slot) (ss : Frames) (q : Region) (read write : Bool) :=
  permit s.desc (ss.map Slot.desc) s.writes q read write

/-- Re-expose the bytes already in the child's result area to the parent.
Only the bitmap changes on return. No other memory is copied. -/
def delivered (z : Region) (m : Memory) : Store :=
  ⟨z,fun j => if inside z (z.start+j) then m (z.start+j) else 0⟩

variable {f : Frame} {fs : Frames} {s p : Slot} {m n : Memory} {q : Region}
  {a top i : Nat} {b : Bank}

theorem first (outside : ∀ i, i < floor → ¬inside f.results i → m i = n i)
    (args : EqualOn f.args m n) : Agree [fresh f] m n := by
  intro i h
  rcases h with ⟨below,other⟩|⟨slot,mem,live⟩
  · exact outside i below (other _ List.mem_cons_self)
  · obtain rfl := List.mem_singleton.mp mem
    simp only [knows,fresh,Written,List.not_mem_nil,false_and,exists_false,or_false] at live
    exact args i live

theorem allowed (agree : Agree (s::fs) m n) (ok : legal s fs q true false) :
    EqualOn q m n := by
  intro i hit
  apply agree
  rcases CodeC10FrameAccess.reading ok hit with ⟨insideStack,init⟩|⟨arg,_⟩|elsewhere
  · exact .inr ⟨s,List.mem_cons_self,.inr (.inl
      ((CodeC10Region.complete insideStack).mp init i hit))⟩
  · exact .inr ⟨s,List.mem_cons_self,.inl (CodeC10FrameAccess.subset arg hit)⟩
  · refine .inl ⟨(CodeC10FrameAccess.outside elsewhere hit List.mem_cons_self).1,?_⟩
    intro slot mem
    have present : slot.desc ∈ s.desc :: fs.map Slot.desc := List.mem_map_of_mem mem
    exact (CodeC10FrameAccess.outside elsewhere hit present).2.2.2

theorem loaded (agree : Agree (s::fs) m n) (ok : legal s fs (window a) true false) :
    load m a = load n a :=
  CodeC10WordMemory.sameLoad (allowed agree ok)

theorem added {w : Store} (new : knows (add s w) i) (no : ¬inside w.range i) :
    knows s i := by
  simp only [knows,add,Written,List.mem_cons,or_and_right,exists_or,exists_eq_left] at new
  simp only [knows,Written]
  rcases new with arg|stack|result
  · exact .inl arg
  · rcases stack with ⟨_,hit⟩|earlier
    · contradiction
    · exact .inr (.inl earlier)
  · rcases result with ⟨_,hit⟩|earlier
    · contradiction
    · exact .inr (.inr earlier)

theorem before {w : Store} (new : exposed (add s w::fs) i) (no : ¬inside w.range i) :
    exposed (s::fs) i := by
  rcases new with ⟨lt,others⟩|⟨slot,present,seen⟩
  · refine .inl ⟨lt,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact others (add y w) List.mem_cons_self
    · exact others y (List.mem_cons_of_mem _ tail)
  · rcases List.mem_cons.mp present with rfl|tail
    · exact .inr ⟨s,List.mem_cons_self,added seen no⟩
    · exact .inr ⟨slot,List.mem_cons_of_mem _ tail,seen⟩

theorem written (w : Store) (agree : Agree (s::fs) m n) :
    Agree (add s w::fs) (applyStore m w) (applyStore n w) := by
  intro i live
  by_cases hit : inside w.range i
  · simp only [applyStore,CodeC10Region.memory,hit,↓reduceIte]
  · rw [CodeC10WordMemory.untouched w hit,CodeC10WordMemory.untouched w hit]
    exact agree _ (before live hit)

theorem pushed (ok : child s.desc f top s.writes) (agree : Agree (s::fs) m n) :
    Agree (fresh f::s::fs) m n := by
  intro i h
  apply agree
  rcases h with ⟨below,other⟩|⟨slot,present,seen⟩
  · exact .inl ⟨below,fun y mem => other _ (List.mem_cons_of_mem _ mem)⟩
  · rcases List.mem_cons.mp present with rfl|rest
    · simp only [knows,fresh,Written,List.not_mem_nil,false_and,exists_false,or_false] at seen
      simp only [child,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
      rcases ok.1.2 with empty|init
      · simp [inside,empty] at seen
        omega
      · have whole := (Bool.and_eq_true_iff.mp init).1
        exact .inr ⟨s,List.mem_cons_self,.inr (.inl ((CodeC10Region.complete whole).mp init i seen))⟩
    · exact .inr ⟨slot,rest,seen⟩

theorem output (agree : Agree (s::fs) m n) (ok : finish s.desc s.writes b) :
    EqualOn s.desc.results m n := by
  have init := (CodeC10FrameReturn.restore ok).2.2.2
  have whole := (Bool.and_eq_true_iff.mp init).1
  intro i hit
  exact agree i (.inr ⟨s,List.mem_cons_self,.inr (.inr ((CodeC10Region.complete whole).mp init i hit))⟩)

theorem packet (equal : EqualOn q m n) : delivered q m = delivered q n := by
  unfold delivered
  congr 1
  funext j
  split
  · exact equal _ (by assumption)
  · rfl

theorem popped (ok : finish s.desc s.writes b) (agree : Agree (s::p::fs) m n) :
    delivered s.desc.results m = delivered s.desc.results n ∧
      Agree (add p (delivered s.desc.results m)::fs) m n := by
  have same := output agree ok
  refine ⟨packet same,?_⟩
  intro i seen
  by_cases insideResult : inside s.desc.results i
  · exact same i insideResult
  · apply agree
    rcases before seen insideResult with ⟨below,other⟩|⟨slot,present,live⟩
    · refine .inl ⟨below,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact insideResult
      · exact other _ tail
    · exact .inr ⟨slot,List.mem_cons_of_mem _ present,live⟩

end SoraSwap.CodeC10MemoryView
