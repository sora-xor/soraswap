/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MemoryView

/-! The guest can request a byte, an aligned word or a complete store.
The memory owner still checks ordinary permissions, allocation and tags.
A service receives a read port, never the underlying memory function. -/
namespace SoraSwap.CodeC10MemoryPort
open CodeC10BytePC (Word)
open CodeC10Bitmap (Byte)
open CodeC10Region (Region Store Memory)
open CodeC10MemoryView (Frames Slot fresh legal Agree add delivered)
open CodeC10FrameAccess (Frame child)
open CodeC10WordMemory (applyStore window load valid)
open CodeC10ControlStep (Bank)
open CodeC10FrameReturn (finish)

structure Space where
  frames : Frames
  mem : Memory

abbrev ReadPort := Nat → Option Byte

def single (p : Space) (a : Nat) : Option Byte :=
  match p.frames with
  | [] => none
  | s::fs =>
    if a+1 < 2^64 ∧ legal s fs ⟨a,a+1⟩ true false then some (p.mem a) else none

def fetch (p : Space) (a : Nat) : Option Word :=
  match p.frames with
  | [] => none
  | s::fs =>
    if valid a ∧ legal s fs (window a) true false then some (load p.mem a) else none

def write (p : Space) (w : Store) : Option Space :=
  match p.frames with
  | [] => none
  | s::fs =>
    if w.range.start ≤ w.range.stop ∧ w.range.stop < 2^64 ∧ legal s fs w.range false true
    then some ⟨add s w::fs,applyStore p.mem w⟩ else none

def writes : Space → List Store → Option Space
  | p,[] => some p
  | p,w::ws => (write p w).bind fun next => writes next ws

def push (p : Space) (f : Frame) (top : Nat) : Option Space :=
  match p.frames with
  | [] => none
  | s::fs =>
    if child s.desc f top s.writes then some ⟨fresh f::s::fs,p.mem⟩ else none

def pop (p : Space) (b : Bank) : Option Space :=
  match p.frames with
  | s::parent::fs =>
    if finish s.desc s.writes b then
      some ⟨add parent (delivered s.desc.results p.mem)::fs,p.mem⟩
    else none
  | _ => none

structure Same (p q : Space) : Prop where
  frames : p.frames = q.frames
  memory : Agree p.frames p.mem q.mem

def Mirrors {α : Type} (R : α → α → Prop) (l h : Option α) :=
  ∀ x, l = some x → ∃ y, h = some y ∧ R x y

variable {p q : Space} {s : Slot} {fs : Frames} {m n : Memory} {a top : Nat}
  {b : Bank} {f : Frame} {ws : List Store}

theorem symm (same : Same p q) : Same q p := by
  refine ⟨same.frames.symm,?_⟩
  rw [← same.frames]
  exact fun i hit => (same.memory i hit).symm

theorem views (same : Same p q) : single p = single q := by
  funext i
  simp only [single,← same.frames]
  cases eq : p.frames with
  | nil => rfl
  | cons s fs =>
    simp only
    split
    · rename_i hit
      have agree := same.memory
      rw [eq] at agree
      exact congrArg some (CodeC10MemoryView.allowed agree hit.2 i (by simp [CodeC10Region.inside]))
    · rfl

theorem loads (same : Same p q) : fetch p = fetch q := by
  funext i
  simp only [fetch,← same.frames]
  cases eq : p.frames with
  | nil => rfl
  | cons s fs =>
    simp only
    split
    · rename_i hit
      have agree := same.memory
      rw [eq] at agree
      exact congrArg some (CodeC10MemoryView.loaded agree hit.2)
    · rfl

theorem store (same : Same p q) (w : Store) : Mirrors Same (write p w) (write q w) := by
  intro t pass
  have agree := same.memory
  simp only [write,← same.frames] at pass ⊢
  cases eq : p.frames with
  | nil => rw [eq] at pass; contradiction
  | cons s fs =>
    rw [eq] at agree pass
    simp only at pass ⊢
    split at pass
    · rename_i ok
      cases Option.some.inj pass
      rw [ite_eq_left ok]
      exact ⟨_,rfl,rfl,CodeC10MemoryView.written w agree⟩
    · contradiction

theorem chain {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {l h : Option α} {left right : α → Option β} (start : Mirrors R l h)
    (more : ∀ x y, R x y → Mirrors S (left x) (right y)) :
    Mirrors S (l.bind left) (h.bind right) := by
  intro a pass
  obtain ⟨x,seen,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨y,found,rel⟩ := start _ seen
  rw [found,Option.bind_some]
  exact more _ _ rel a next

theorem batch (same : Same p q) (log : List Store) :
    Mirrors Same (writes p log) (writes q log) := by
  induction log generalizing p q with
  | nil =>
    intro x seen
    cases Option.some.inj seen
    exact ⟨_,rfl,same⟩
  | cons w ws ih =>
    rw [writes,writes]
    exact chain (store same w) (fun _ _ => ih)

theorem enter (same : Same p q) (f : Frame) (top : Nat) :
    Mirrors Same (push p f top) (push q f top) := by
  intro t pass
  have agree := same.memory
  simp only [push,← same.frames] at pass ⊢
  cases eq : p.frames with
  | nil => rw [eq] at pass; contradiction
  | cons s fs =>
    rw [eq] at agree pass
    simp only at pass ⊢
    split at pass
    · rename_i ok
      cases Option.some.inj pass
      rw [ite_eq_left ok]
      exact ⟨_,rfl,rfl,CodeC10MemoryView.pushed ok agree⟩
    · contradiction

theorem leave (same : Same p q) (b : Bank) : Mirrors Same (pop p b) (pop q b) := by
  intro t pass
  have agree := same.memory
  simp only [pop,← same.frames] at pass ⊢
  cases eq : p.frames with
  | nil => rw [eq] at pass; contradiction
  | cons s fs =>
    rw [eq] at agree pass
    cases fs with
    | nil => contradiction
    | cons parent rest =>
      simp only at pass ⊢
      split at pass
      · rename_i ok
        cases Option.some.inj pass
        obtain ⟨packet,mem⟩ := CodeC10MemoryView.popped ok agree
        rw [ite_eq_left ok,← packet]
        exact ⟨_,rfl,rfl,mem⟩
      · contradiction

end SoraSwap.CodeC10MemoryPort
