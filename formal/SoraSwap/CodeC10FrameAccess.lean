/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Region

/-! Guest permissions inside a strict call. The memory owner separately
checks regular heap, input and output accesses. Active result words are
read by a different, trusted interface. -/
namespace SoraSwap.CodeC10FrameAccess
open CodeC10Region (Region Store Memory contains overlaps inside ready memory region table EqualOn)

structure Frame where
  stack : Region
  args : Region
  results : Region
  words : Nat
  deriving DecidableEq, Repr

def floor : Nat := 0x300000

def layout (f : Frame) (top : Nat) : Bool :=
  floor ≤ f.stack.start && f.stack.start ≤ f.stack.stop && f.stack.stop ≤ top && top < 2^64 &&
  f.stack.stop % 8 == 0 && (f.stack.stop - f.stack.start) % 16 == 0 &&
  f.stack.stop - f.stack.start ≤ 4194304 &&
  table f.args.start ((f.args.stop - f.args.start) / 8) == some f.args &&
  0 < f.words && table f.results.start f.words == some f.results && !overlaps f.args f.results

def root (f : Frame) (top : Nat) :=
  layout f top && !overlaps f.stack f.args && !overlaps f.stack f.results

def child (caller f : Frame) (top : Nat) (ws : List Store) :=
  layout f top && f.stack.stop == caller.stack.start &&
  (f.args.start == f.args.stop || ready caller.stack ws f.args) &&
  contains caller.stack f.results

def touches (q : Region) (f : Frame) :=
  overlaps f.args q || overlaps f.results q || overlaps f.stack q

def external (fs : List Frame) (q : Region) :=
  q.start < floor && !(fs.any (touches q)) && q.stop ≤ floor

def permit (f : Frame) (parents : List Frame) (ws : List Store)
    (q : Region) (read write : Bool) :=
  if q.start = q.stop then true
  else if contains f.stack q then !read || ready f.stack ws q
  else if contains f.args q then read && !write
  else if contains f.results q then write && !read
  else external (f::parents) q

def Separated (f : Frame) :=
  overlaps f.stack f.args = false ∧ overlaps f.stack f.results = false ∧
  overlaps f.args f.results = false

variable {f g : Frame} {parents : List Frame} {ws : List Store} {q : Region}
  {top i : Nat} {read write : Bool}

theorem resultShape (ok : layout f top) :
    0 < f.words ∧ table f.results.start f.words = some f.results ∧
    f.results.stop = f.results.start + f.words * 8 ∧ f.results.stop < 2^64 ∧
    f.words ≤ 8192 ∧ overlaps f.args f.results = false := by
  simp only [layout,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at ok
  have spec := CodeC10Region.extent ok.1.2
  exact ⟨ok.1.1.2,ok.1.2,spec.2.1,spec.2.2.1,spec.2.2.2.2.1,ok.2⟩

theorem initial (ok : root f top) : Separated f := by
  simp only [root,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1.2,ok.2,(resultShape ok.1.1).2.2.2.2.2⟩

theorem nested (ok : child g f top ws) :
    Separated f ∧ contains g.stack f.results ∧
    ∀ m n, EqualOn f.args (memory m ws) (memory n ws) := by
  simp only [child,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨shape,sp⟩,args⟩,results⟩ := ok
  have out := results
  simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at out
  have apart : overlaps f.stack f.results = false := by
    simp [overlaps,sp]; omega
  have distinct := (resultShape shape).2.2.2.2.2
  rcases args with empty|valid
  · have zero : f.args.start = 0 := by
      simp only [layout,Bool.and_eq_true,beq_iff_eq] at shape
      have h := CodeC10Region.extent shape.1.1.1.2
      exact h.2.2.2.2.2 (by omega)
    refine ⟨⟨by simp [overlaps,← empty,zero],apart,distinct⟩,results,?_⟩
    intro m n j hit
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at hit
    omega
  · have ctr := (Bool.and_eq_true_iff.mp valid).1
    simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at ctr
    exact ⟨⟨by simp [overlaps,sp]; omega,apart,distinct⟩,results,
      fun m n => CodeC10Region.independent valid m n⟩

theorem subset {z : Region} (enclosed : contains z q) (mem : inside q i) : inside z i := by
  simp only [contains,inside,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

theorem disjoint {a b : Region} (no : overlaps a b = false)
    (l : inside a i) (r : inside b i) : False := by
  simp [overlaps,inside] at *
  omega

theorem outside {fs : List Frame} (ok : external fs q) (mem : inside q i)
    (present : g ∈ fs) :
    i < floor ∧ ¬inside g.stack i ∧ ¬inside g.args i ∧ ¬inside g.results i := by
  simp only [external,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.any_eq_false] at ok
  have no : touches q g = false := Bool.eq_false_iff.mpr (ok.1.2 g present)
  simp only [touches,Bool.or_eq_false_iff] at no
  refine ⟨?_,fun h => disjoint no.2 h mem,fun h => disjoint no.1.1 h mem,
    fun h => disjoint no.1.2 h mem⟩
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at mem
  omega

theorem reading (ok : permit f parents ws q true write) (mem : inside q i) :
    (contains f.stack q ∧ ready f.stack ws q) ∨
    (contains f.args q ∧ write = false) ∨ external (f::parents) q := by
  unfold permit at ok
  repeat' split at ok
  · simp [inside] at mem; omega
  · exact .inl ⟨by assumption,ok⟩
  · exact .inr (.inl ⟨by assumption,by simpa using ok⟩)
  · simp at ok
  · exact .inr (.inr ok)

theorem writing (ok : permit f parents ws q read true) (mem : inside q i) :
    contains f.stack q ∨ (contains f.results q ∧ read = false) ∨ external (f::parents) q := by
  unfold permit at ok
  repeat' split at ok
  · simp [inside] at mem; omega
  · exact .inl (by assumption)
  · simp at ok
  · exact .inr (.inl ⟨by assumption,by simpa using ok⟩)
  · exact .inr (.inr ok)

theorem stackRead (ok : permit f parents ws q true write) (mem : inside q i)
    (stack : inside f.stack i) (sep : Separated f) :
    ready f.stack ws q ∧ ∀ m n, EqualOn q (memory m ws) (memory n ws) := by
  rcases reading ok mem with ⟨_,r⟩|⟨args,_⟩|other
  · exact ⟨r,CodeC10Region.independent r⟩
  · exact False.elim (disjoint sep.1 stack (subset args mem))
  · exact False.elim ((outside other mem List.mem_cons_self).2.1 stack)

theorem arguments (ok : permit f parents ws q read true) (mem : inside q i)
    (sep : Separated f) : ¬inside f.args i := by
  intro arg
  rcases writing ok mem with stack|⟨results,_⟩|other
  · exact disjoint sep.1 (subset stack mem) arg
  · exact disjoint sep.2.2 arg (subset results mem)
  · exact (outside other mem List.mem_cons_self).2.2.1 arg

theorem results (ok : permit f parents ws q true write) (mem : inside q i)
    (sep : Separated f) : ¬inside f.results i := by
  intro result
  rcases reading ok mem with ⟨stack,_⟩|⟨args,_⟩|other
  · exact disjoint sep.2.1 (subset stack mem) result
  · exact disjoint sep.2.2 (subset args mem) result
  · exact (outside other mem List.mem_cons_self).2.2.2 result

end SoraSwap.CodeC10FrameAccess
