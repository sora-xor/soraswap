/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameReader
import SoraSwap.CodeC10Guest

/-! Keep the ordinary heap separately from the immutable input and
the frame logs. The projected memory has zeros in every stack byte
and in the root's argument and return tables, even after a write. -/
namespace SoraSwap.CodeC10FrameTrim
open CodeC10Region (Memory Store inside)
open CodeC10FrameAccess (Frame floor touches)
open CodeC10MemoryView (Slot Frames)
open CodeC10ControlStep (Bank)
open CodeC10MemoryPort (Space write writes pop push)
open CodeC10FrameLedger (Sound)
open CodeC10FrameReader (read cleanByte view rebuilt leave)

def heap (d : Frame) (m : Memory) : Memory := fun i =>
  if i < floor ∧ ¬inside d.args i ∧ ¬inside d.results i then m i else 0

def args (d : Frame) (m : Memory) : Memory := fun i => if inside d.args i then m i else 0

def trim (d : Frame) (p : Space) : Space := ⟨p.frames,heap d p.mem⟩

variable {d f : Frame} {p q : Space} {top i : Nat} {m input : Memory} {b : Bank}
    {s : Slot} {ss : Frames} {w : Store} {ws : List Store}

theorem bottom (ok : Sound top d input p) : ∃ t ∈ p.frames, t.desc = d := by
  induction ok with
  | base _ _ eq _ => exact ⟨_,List.mem_cons_self,eq⟩
  | nested _ _ _ _ ih =>
    obtain ⟨t,h,eq⟩ := ih
    exact ⟨t,.tail _ h,eq⟩

theorem external (ok : Sound top d input p) (free : cleanByte p.frames i) :
    heap d p.mem i = p.mem i := by
  obtain ⟨t,hit,rfl⟩ := bottom ok
  simp only [cleanByte,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false] at free
  have outside := free.2 t hit
  simp only [touches,CodeC10Region.overlaps,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at outside
  apply ite_eq_left
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem masked (ok : Sound top d input p) :
    read (args d input) (trim d p) = read input p := by
  funext i
  rcases p with ⟨_|⟨s,ss⟩,m⟩
  · rfl
  unfold CodeC10FrameReader.read
  simp only [trim]
  split
  · rfl
  split
  · rename_i isArg
    cases ss with
    | nil =>
      cases ok with
      | base _ _ h _ =>
        rw [← h]
        simp [args,isArg]
    | cons => rfl
  · split
    · exact congrArg some (external ok (by assumption))
    · rfl

theorem same (ok : Sound top d input p) :
    view (args d input) (trim d p) = view input p := by
  have h : rebuilt (args d input) (trim d p) = rebuilt input p := by
    funext i
    unfold CodeC10FrameReader.rebuilt
    rw [masked ok]
  unfold view
  rw [h]
  rfl

theorem written (d : Frame) (p : Space) (w : Store) :
    (write (trim d p) w).map (trim d) = (write p w).map (trim d) := by
  rcases p with ⟨_|⟨s,ss⟩,m⟩
  · rfl
  simp only [trim,write]
  split
  · simp only [Option.map_some,trim]
    apply congrArg some
    apply congrArg (Space.mk _)
    funext i
    simp only [heap,CodeC10WordMemory.applyStore,CodeC10Region.memory]
    split <;> simp_all
  · rfl

def batch (d : Frame) : Space → List Store → Option Space
  | p,[] => some p
  | p,w::rest => do
    let u ← write p w
    batch d (trim d u) rest

theorem batches (d : Frame) (p : Space) (ws : List Store) :
    batch d (trim d p) ws = (writes p ws).map (trim d) := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    have first := written d p w
    rw [batch,writes]
    cases h : write p w with
    | none =>
      rw [h,Option.map_none,Option.map_eq_none_iff] at first
      rw [first]
      rfl
    | some q =>
      rw [h,Option.map_some,Option.map_eq_some_iff] at first
      obtain ⟨r,pass,eq⟩ := first
      simp only [bind,pass,Option.bind_some]
      rw [eq,ih]

theorem entered (d f : Frame) (p : Space) (top : Nat) :
    push (trim d p) f top = (push p f top).map (trim d) := by
  rcases p with ⟨_|⟨s,ss⟩,m⟩
  · rfl
  simp only [push,trim]
  split <;> rfl

theorem left (ok : Sound top d input p) (b : Bank) :
    leave (args d input) (trim d p) b = (pop p b).map (trim d) := by
  rw [← CodeC10FrameReader.pop_eq ok,leave,leave,same ok]
  cases pop (view input p) b <;> rfl

end SoraSwap.CodeC10FrameTrim
