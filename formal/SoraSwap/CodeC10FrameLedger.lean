/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MemoryPort

/-! The active frame's store log reconstructs stack and result bytes.
A suspended caller may temporarily disagree with its log only where
the callee is returning a value. Entry snapshots are ghost state. -/
namespace SoraSwap.CodeC10FrameLedger
open CodeC10Region (Region Store Memory EqualOn memory inside contains overlaps)
open CodeC10FrameAccess (Frame Separated floor layout root child disjoint subset writing)
open CodeC10MemoryView (Slot Frames legal fresh add delivered)
open CodeC10MemoryPort (Space push pop write writes)
open CodeC10WordMemory (applyStore)
open CodeC10ControlStep (Bank)

def protects (f : Frame) (i : Nat) :=
  inside f.stack i ∨ inside f.args i ∨ inside f.results i

/-- No child stack may grow into the root's external tables. -/
def separate (f : Frame) :=
  f.args.stop ≤ floor ∧ f.results.stop ≤ floor

def Above (lo : Nat) (fs : Frames) :=
  ∀ p ∈ fs, ∀ i, protects p.desc i → floor ≤ i → lo ≤ i

def Kept (parents : Frames) (except : Region) (old curr : Memory) :=
  ∀ p ∈ parents, ∀ i, protects p.desc i → ¬inside except i → curr i = old i

structure Local (s : Slot) (entry curr : Memory) : Prop where
  args : EqualOn s.desc.args curr entry
  stack : EqualOn s.desc.stack curr (memory entry s.writes)
  result : EqualOn s.desc.results curr (memory entry s.writes)
  bounded : ∀ w ∈ s.writes, ∀ i, inside w.range i →
    (inside s.desc.stack i → contains s.desc.stack w.range) ∧
    (inside s.desc.results i → contains s.desc.results w.range) ∧ ¬inside s.desc.args i

inductive Sound (top : Nat) (d : Frame) (input : Memory) : Space → Prop
  | base {s : Slot} {m : Memory} (initial : root d top) (away : separate d)
      (desc : s.desc = d) (own : Local s input m) : Sound top d input ⟨[s],m⟩
  | nested {p s : Slot} {ps : Frames} {old m : Memory}
      (parent : Sound top d input ⟨p::ps,old⟩)
      (entry : child p.desc s.desc top p.writes)
      (saved : Kept (p::ps) s.desc.results old m)
      (own : Local s old m) : Sound top d input ⟨s::p::ps,m⟩

variable {top i : Nat} {d f : Frame} {s p : Slot} {ss ps : Frames}
    {m old input next : Memory} {w : Store} {b : Bank} {u v : Space}

theorem clean (f : Frame) (m : Memory) : Local (fresh f) m m :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,by simp [fresh]⟩

theorem initial (ok : root d top) (away : separate d) (m : Memory) :
    Sound top d m ⟨[fresh d],m⟩ :=
  .base ok away rfl (clean d m)

theorem bounds (ok : layout f top) :
    floor ≤ f.stack.start ∧ f.stack.start ≤ f.stack.stop := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1.1.1.1.1.1.1

theorem rootBound (away : separate f) (h : protects f i) (hi : floor ≤ i) :
    f.stack.start ≤ i := by
  simp only [separate,protects,inside,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

theorem childBound (ok : child p.desc f top p.writes) (h : protects f i) :
    f.stack.start ≤ i := by
  simp only [child,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  have low := (bounds ok.1.1.1).2
  rcases h with st|arg|res
  · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp st).1)
  · have up : inside p.desc.stack i := by
      rcases ok.1.2 with eq|ready
      · simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at arg
        omega
      · exact subset (Bool.and_eq_true_iff.mp ready).1 arg
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at up
    omega
  · have up := subset ok.2 res
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at up
    omega

theorem ordered (ok : Sound top d input u) :
    ∀ a fs, u.frames = a::fs →
      layout a.desc top ∧ Separated a.desc ∧ Above a.desc.stack.stop fs ∧
        Above a.desc.stack.start (a::fs) := by
  induction ok with
  | @base s _ valid away desc _ =>
    rintro _ _ eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    rw [← desc] at valid away
    exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1,
      CodeC10FrameAccess.initial valid,by simp [Above],
      fun a mem i hit high => by
        cases List.mem_singleton.mp mem
        exact rootBound away hit high⟩
  | @nested p s ps m n _ link _ _ ih =>
    rintro _ _ eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have inner := (CodeC10FrameAccess.nested link).1
    have above := (ih p ps rfl).2.2.2
    have orig := link
    simp only [child,Bool.and_eq_true,beq_iff_eq] at link
    rw [← link.1.1.2] at above
    refine ⟨link.1.1.1,inner,above,?_⟩
    intro a mem i hit hi
    rcases List.mem_cons.mp mem with rfl|later
    · exact childBound orig hit
    · exact Nat.le_trans (bounds link.1.1.1).2 (above a later i hit hi)

theorem here (ok : Sound top d input ⟨s::ss,m⟩) :
    layout s.desc top ∧ Separated s.desc ∧ Above s.desc.stack.stop ss ∧ ∃ entry, Local s entry m :=
  have ord := ordered ok s ss rfl
  ⟨ord.1,ord.2.1,ord.2.2.1,by cases ok with
    | base _ _ _ own => exact ⟨_,own⟩
    | nested _ _ _ own => exact ⟨_,own⟩⟩

theorem containsWrite (sep : Separated s.desc)
    (allowed : legal s ss w.range false true) (hit : inside w.range i) :
    (inside s.desc.stack i → contains s.desc.stack w.range) ∧
    (inside s.desc.results i → contains s.desc.results w.range) ∧ ¬inside s.desc.args i := by
  refine ⟨?_,?_,CodeC10FrameAccess.arguments allowed hit sep⟩
  · intro h
    rcases writing allowed hit with insideSt|⟨out,_⟩|ext
    · exact insideSt
    · exact False.elim (disjoint sep.2.1 h (subset out hit))
    · exact False.elim ((CodeC10FrameAccess.outside ext hit List.mem_cons_self).2.1 h)
  · intro h
    rcases writing allowed hit with insideSt|⟨out,_⟩|ext
    · exact False.elim (disjoint sep.2.1 (subset insideSt hit) h)
    · exact out
    · exact False.elim ((CodeC10FrameAccess.outside ext hit List.mem_cons_self).2.2.2 h)

def Effect (fs : Frames) (w : Store) (m next : Memory) :=
  ∀ p ∈ fs, ∀ i, protects p.desc i → next i = applyStore m w i

theorem Local.change (own : Local s old m) (sep : Separated s.desc)
    (allowed : legal s ss w.range false true)
    (eff : Effect (s::ss) w m next) : Local (add s w) old next := by
  have change := eff s List.mem_cons_self
  constructor
  · intro i arg
    have avoid : ¬inside w.range i := fun hit => (containsWrite sep allowed hit).2.2 arg
    exact (change i (.inr (.inl arg))).trans
      ((CodeC10WordMemory.untouched w avoid).trans (own.args i arg))
  · intro i stack
    rw [change i (.inl stack)]
    simp only [add,applyStore,memory,own.stack i stack]
  · intro i res
    rw [change i (.inr (.inr res))]
    simp only [add,applyStore,memory,own.result i res]
  · intro a mem i hit
    rcases List.mem_cons.mp mem with rfl|later
    · exact containsWrite sep allowed hit
    · exact own.bounded a later i hit

theorem untouched (valid : layout s.desc top) (above : Above s.desc.stack.stop ss)
    (allowed : legal s ss w.range false true)
    (eff : Effect (s::ss) w m next) : Kept ss s.desc.results m next := by
  intro a mem i cell outside
  rw [eff a (.tail _ mem) i cell]
  apply CodeC10WordMemory.untouched
  intro hit
  rcases writing allowed hit with stack|⟨res,_⟩|ext
  · have inc := subset stack hit
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at inc
    have high := above a mem i cell (Nat.le_trans (bounds valid).1 inc.1)
    omega
  · exact outside (subset res hit)
  · have other := CodeC10FrameAccess.outside ext hit
      (.tail _ (List.mem_map_of_mem (f := Slot.desc) mem))
    exact cell.elim other.2.1 (fun h => h.elim other.2.2.1 other.2.2.2)

theorem record (ok : Sound top d input ⟨s::ss,m⟩)
    (allowed : legal s ss w.range false true) (eff : Effect (s::ss) w m next) :
    Sound top d input ⟨add s w::ss,next⟩ := by
  obtain ⟨lay,sep,above,_⟩ := here ok
  have unchanged := untouched lay above allowed eff
  cases ok with
  | base initial away eq own =>
    exact .base initial away eq (own.change sep allowed eff)
  | nested parent entry saved own =>
    exact .nested parent entry (fun a mem i cell outside =>
      (unchanged a mem i cell outside).trans (saved a mem i cell outside))
      (own.change sep allowed eff)

theorem written (ok : Sound top d input u) (step : write u w = some v) :
    Sound top d input v := by
  rcases u with ⟨_|⟨s,ss⟩,m⟩
  · contradiction
  simp only [write] at step
  split at step
  · rename_i guard
    cases Option.some.inj step
    exact record ok guard.2.2 (fun _ _ _ _ => rfl)
  · contradiction

theorem batch {ws : List Store} (ok : Sound top d input u) (step : writes u ws = some v) :
    Sound top d input v := by
  induction ws generalizing u with
  | nil => exact Option.some.inj step ▸ ok
  | cons a as ih =>
    obtain ⟨mid,one,more⟩ := Option.bind_eq_some_iff.mp step
    exact ih (written ok one) more

theorem enter (ok : Sound top d input u) (step : push u f top = some v) :
    Sound top d input v := by
  rcases u with ⟨_|⟨s,ss⟩,m⟩
  · contradiction
  simp only [push] at step
  split at step
  · rename_i fits
    cases Option.some.inj step
    exact .nested ok fits (fun _ _ _ _ _ => rfl) (clean _ _)
  · contradiction

theorem delivery (saved : Kept ss f.results old m) :
    Effect ss (delivered f.results m) old m := by
  intro s mem i hit
  by_cases insideResult : inside f.results i
  · have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp insideResult).1
    simp only [delivered,applyStore,memory,insideResult,Nat.add_sub_of_le bound,ite_true]
  · exact (saved s mem i hit insideResult).trans
      (CodeC10WordMemory.untouched (delivered f.results m) insideResult).symm

theorem leave (ok : Sound top d input u) (step : pop u b = some v) :
    Sound top d input v := by
  rcases u with ⟨_|⟨s,_|⟨p,ps⟩⟩,m⟩
  · contradiction
  · contradiction
  simp only [pop] at step
  split at step
  · cases Option.some.inj step
    cases ok with
    | nested before link saved _ =>
      apply record before _ (delivery saved)
      simp [legal,delivered,CodeC10FrameAccess.permit,(CodeC10FrameAccess.nested link).2.1]
  · contradiction

theorem localBytes (own : Local s old m) {r q : Region}
    (zone : r = s.desc.stack ∨ r = s.desc.results)
    (init : CodeC10Region.ready r s.writes q) (alt : Memory) :
    EqualOn q m (memory alt s.writes) := by
  intro i hit
  have whereIn := subset (Bool.and_eq_true_iff.mp init).1 hit
  have eq : m i = memory old s.writes i := by
    rcases zone with rfl|rfl
    · exact own.stack i whereIn
    · exact own.result i whereIn
  exact eq.trans (CodeC10Region.independent init old alt i hit)

end SoraSwap.CodeC10FrameLedger
