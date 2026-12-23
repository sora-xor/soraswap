/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerMachine

/-! Two memories need only agree on exposed, mapped bytes. Keep a second
invariant for the bytes touched by live stores. This lets the privileged
return path bypass ordinary guest reads without revealing stale bytes. -/
namespace SoraSwap.CodeC10OwnerAgree
open CodeC10OwnerMap (Map Valid allow)
open CodeC10OwnerPort (byte word copy)
open CodeC10Region (Region Memory Store inside EqualOn)
open CodeC10FrameAccess (Frame child)
open CodeC10MemoryPort (Space single fetch write writes push pop Mirrors chain)
open CodeC10MemoryView (Frames Slot legal Agree exposed fresh add delivered)
open CodeC10WordMemory (window applyStore)
open CodeC10FrameReturn (finish)
open CodeC10ControlStep (Bank)

def choose (x : Map) (m n : Memory) : Memory :=
  fun i => if allow x ⟨i,i+1⟩ false then n i else m i

def Logged (fs : Frames) (m n : Memory) :=
  ∀ s ∈ fs, ∀ w ∈ s.writes, EqualOn w.range m n

structure Same (x : Map) (p q : Space) : Prop where
  frames : p.frames = q.frames
  agree : Agree p.frames p.mem (choose x p.mem q.mem)
  logged : Logged p.frames p.mem q.mem

variable {x : Map} {p q : Space} {m n : Memory} {s t : Slot} {fs : Frames}
  {w : Store} {f : Frame} {b : Bank} {i a top : Nat} {r : Region}

theorem visible (same : Same x p q) (can : allow x ⟨i,i+1⟩ false)
    (seen : exposed p.frames i) : p.mem i = q.mem i := by
  simpa only [choose,can,ite_true] using same.agree i seen

theorem Same.symm (same : Same x p q) : Same x q p := by
  refine ⟨same.frames.symm,?_,?_⟩
  · rw [← same.frames]
    intro i live
    unfold choose
    split
    · exact (visible same (by assumption) live).symm
    · rfl
  · rw [← same.frames]
    exact fun slot mem st hit j h => (same.logged slot mem st hit j h).symm

theorem readable (ok : Valid x) (same : Same x ⟨s::fs,m⟩ ⟨s::fs,n⟩) (whole : allow x r false)
    (gate : legal s fs r true false) : EqualOn r m n := by
  intro j hit
  have eq := CodeC10MemoryView.allowed same.agree gate j hit
  simpa only [choose,CodeC10OwnerMap.byte ok whole hit,ite_true] using eq

theorem ports (ok : Valid x) (same : Same x p q) :
    byte x p = byte x q ∧ word x p = word x q ∧ copy x p = copy x q := by
  rcases p with ⟨left,m⟩
  rcases q with ⟨right,n⟩
  have eq : left = right := same.frames
  subst right
  cases left with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons s fs =>
    refine ⟨?_,?_,?_⟩
    · funext i
      simp only [byte,CodeC10OwnerPort.mask,single]
      split
      · rename_i owner
        split
        · rename_i frame
          exact congrArg some (readable ok same owner frame.2 i (by simp [inside]))
        · rfl
      · rfl
    · funext a
      simp only [word,fetch]
      split
      · rename_i owner
        split
        · rename_i frame
          exact congrArg some (CodeC10WordMemory.sameLoad (readable ok same owner frame.2))
        · rfl
      · rfl
    · funext z
      simp only [copy,guard,bind,pure]
      split
      · rename_i pass
        obtain ⟨owner,frame⟩ := Bool.and_eq_true_iff.mp pass
        simp only [Option.bind_some]
        apply congrArg some
        apply List.map_congr_left
        intro j hit
        have lt := List.mem_range.mp hit
        exact readable ok same owner frame _ (by simp [inside]; omega)
      · rfl

theorem Logged.output (h : Logged (s::fs) m n) (ok : finish s.desc s.writes b) :
    EqualOn s.desc.results m n := by
  have ready := (CodeC10FrameReturn.restore ok).2.2.2
  have within := (Bool.and_eq_true_iff.mp ready).1
  intro j hit
  obtain ⟨a,mem,_,found⟩ := (CodeC10Region.complete within).mp ready j hit
  exact h s List.mem_cons_self a mem j found

theorem Logged.added (h : Logged (s::fs) m n) (w : Store) :
    Logged (add s w::fs) (applyStore m w) (applyStore n w) := by
  intro slot present st entry j cell
  by_cases hit : inside w.range j
  · simp only [applyStore,CodeC10Region.memory,hit,ite_true]
  rw [CodeC10WordMemory.untouched w hit,CodeC10WordMemory.untouched w hit]
  rcases List.mem_cons.mp present with rfl|tail
  · rcases List.mem_cons.mp entry with rfl|prev
    · contradiction
    exact h s List.mem_cons_self st prev j cell
  · exact h slot (.tail _ tail) st entry j cell

theorem store (same : Same x p q) (w : Store) : Mirrors (Same x) (write p w) (write q w) := by
  intro result go
  have mix : choose x (applyStore p.mem w) (applyStore q.mem w) =
      applyStore (choose x p.mem q.mem) w := by
    funext j
    simp only [choose,applyStore,CodeC10Region.memory]
    split <;> split <;> rfl
  obtain ⟨eq,agree,logged⟩ := same
  simp only [write,← eq] at go ⊢
  cases h : p.frames with
  | nil => rw [h] at go; contradiction
  | cons s fs =>
    rw [h] at go agree logged
    simp only at go ⊢
    split at go
    · rename_i pass
      cases Option.some.inj go
      rw [ite_eq_left pass]
      exact ⟨_,rfl,rfl,by dsimp only; rw [mix]; exact CodeC10MemoryView.written w agree,
        logged.added w⟩
    · contradiction

theorem batch (same : Same x p q) (ws : List Store) :
    Mirrors (Same x) (writes p ws) (writes q ws) := by
  induction ws generalizing p q with
  | nil =>
    intro u go
    cases Option.some.inj go
    exact ⟨q,rfl,same⟩
  | cons w ws ih =>
    rw [writes,writes]
    exact chain (store same w) fun _ _ => ih

theorem enter (same : Same x p q) (f : Frame) (top : Nat) :
    Mirrors (Same x) (push p f top) (push q f top) := by
  intro u go
  obtain ⟨eq,agree,logged⟩ := same
  simp only [push,← eq] at go ⊢
  cases h : p.frames with
  | nil => rw [h] at go; contradiction
  | cons s fs =>
    rw [h] at go agree logged
    simp only at go ⊢
    split at go
    · rename_i ok
      cases Option.some.inj go
      rw [ite_eq_left ok]
      refine ⟨_,rfl,rfl,CodeC10MemoryView.pushed ok agree,?_⟩
      intro slot present st mem
      rcases List.mem_cons.mp present with rfl|tail
      · cases mem
      · exact logged slot tail st mem
    · contradiction

theorem Logged.resumed (h : Logged (s::t::fs) m n) (ok : finish s.desc s.writes b) :
    Logged (add t (delivered s.desc.results m)::fs) m n := by
  intro slot present st mem
  rcases List.mem_cons.mp present with rfl|tail
  · rcases List.mem_cons.mp mem with rfl|old
    · exact h.output ok
    · exact h t (.tail _ List.mem_cons_self) st old
  · exact h slot (.tail _ (.tail _ tail)) st mem

theorem leave (same : Same x p q) (b : Bank) :
    Mirrors (Same x) (pop p b) (pop q b) := by
  intro u go
  obtain ⟨eq,agree,logged⟩ := same
  simp only [pop,← eq] at go ⊢
  cases h : p.frames with
  | nil => rw [h] at go; contradiction
  | cons s fs =>
    rw [h] at go agree logged
    cases fs with
    | nil => contradiction
    | cons parent rest =>
      simp only at go ⊢
      split at go
      · rename_i ok
        cases Option.some.inj go
        rw [ite_eq_left ok,← CodeC10MemoryView.packet (logged.output ok)]
        exact ⟨_,rfl,rfl,(CodeC10MemoryView.popped ok agree).2,logged.resumed ok⟩
      · contradiction

end SoraSwap.CodeC10OwnerAgree
