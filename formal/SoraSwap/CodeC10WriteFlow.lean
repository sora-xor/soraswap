/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TargetFlow
import SoraSwap.CodeC10Publish

/-!
A single scan covers all direct writes, source flags and the history
through operand selection and publication. Six bits per PC are needed
for setups that span more than 31 words. Distances follow every edge
including private call continuations.
-/
namespace SoraSwap.CodeC10WriteFlow
open CodeFlow (Text State Inst edges within)
open CodeC10Control (instruction)
open CodeC10TargetFlow (Reach Bounded History Sequential stack run)
open CodePassage (previous)
open CodePublish (Direct)

structure Marks where
  distances : Nat
  flags : Nat
  sites : List (Nat × Nat)

def bits (m : Marks) (pc : Nat) := CodeFlow.label m.flags pc
def distance (m : Marks) (pc : Nat) := (m.distances >>> (6 * pc)) % 64

def enters (m : Marks) (pc q : Nat) (inst : Inst) :=
  distance m q == 0 ||
    (q == pc + 1 && distance m q == distance m pc + 1 &&
       match inst with
       | .call _ => false
       | _ => true)

def checkAt (t : Text) (m : Marks) (pc : Nat) :=
  let inst := instruction t pc
  let listed := match inst with
    | .host id => !decide (Direct id) || m.sites.contains (pc,id)
    | _ => true
  listed && (edges pc inst).all fun q =>
    q < t.size && within (bits m q) (bits m pc) && enters m pc q inst

def scan (t : Text) (m : Marks) : Nat → Nat → Bool
  | 0, pc => pc >= t.size || checkAt t m pc
  | d+1, pc => scan t m d pc && scan t m d (pc + (1 <<< d))

def check (t : Text) (m : Marks) (depth : Nat) :=
  t.size ≤ (1 <<< depth) && scan t m depth 0

def Checked (t : Text) (m : Marks) := ∀ i, i < t.size → checkAt t m i = true
variable {t : Text} {m : Marks} {i lo depth start q : Nat} {s : State} {xs : List Nat}

theorem covered (h : scan t m depth lo = true) (a : lo ≤ i)
    (b : i < lo + (1 <<< depth)) (live : i < t.size) : checkAt t m i = true := by
  induction depth generalizing lo with
  | zero =>
    have eq : lo = i := by simp only [Nat.shiftLeft_zero] at b; omega
    subst lo
    simpa [scan, Nat.not_le.mpr live] using h
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at b
    by_cases side : i < lo + (1 <<< d)
    · exact ih h.1 a side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem checked (h : check t m depth = true) : Checked t m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun j live => covered h.2 (Nat.zero_le j) (by omega) live

theorem edge (h : Checked t m) (live : i < t.size)
    (go : q ∈ edges i (instruction t i)) :
    within (bits m q) (bits m i) = true ∧ enters m i q (instruction t i) = true := by
  have ok := h i live
  simp only [checkAt,Bool.and_eq_true,List.all_eq_true] at ok
  have ⟨⟨_,cap⟩,good⟩ := ok.2 q go
  exact ⟨cap,good⟩

theorem bounded (h : Checked t m) (live : start < t.size) : Bounded t start := by
  intro i reach
  induction reach with
  | here => exact live
  | @more p q _ go ih =>
    have ok := h p ih
    simp only [checkAt,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact (ok.2 q go).1.1

theorem flags (h : Checked t m) (safe : Bounded t start) (r : Reach t start i) :
    within (bits m i) (bits m start) = true := by
  induction r with
  | here => simp [within,Nat.and_self]
  | more before go ih => exact CodeFlow.trans (edge h (safe _ before) go).1 ih

theorem listed (ok : Checked t m) (live : i < t.size) {id : Nat} (direct : Direct id)
    (seen : instruction t i = .host id) : (i,id) ∈ m.sites := by
  have hit := ok i live
  simp [checkAt,seen,direct] at hit
  exact hit.1

private theorem empty (h : History t start s xs) :
    Sequential t start s.pc 0 xs :=
  ⟨xs,s.stack,rfl,Nat.zero_le _,h⟩

theorem straight (ok : Checked t m) (safe : Bounded t start) (began : distance m start = 0)
    (steps : History t start s xs) :
    Sequential t start s.pc (distance m s.pc) xs ∧ ∀ j ∈ s.stack, distance m j = 0 := by
  induction steps with
  | initial => exact ⟨began.symm ▸ empty .initial,by simp⟩
  | @more a b prior before go ih =>
    have live := safe _ (stack (run before)).1
    have all := History.more before go
    cases go with
    | @ordinary i j st _ hit =>
      refine ⟨?_,ih.2⟩
      have moves := (edge ok live hit).2
      simp only [enters,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at moves
      change Sequential t start j (distance m j) (i :: prior)
      rcases moves with zero | ⟨⟨rfl,inc⟩,_⟩
      · rw [zero]
        exact empty all
      · obtain ⟨tail,stack,eq,le,earlier⟩ := ih.1
        rw [inc]
        exact ⟨tail,stack,by rw [eq,previous]; rfl,Nat.succ_le_succ le,
          by simpa using earlier⟩
    | @enter i dest st call =>
      have clear : ∀ j ∈ [dest,i+1], distance m j = 0 := by
        intro j hit
        have moves := (edge ok live (q := j) (by simpa [call,edges] using hit)).2
        simpa [enters,call] using moves
      refine ⟨?_,?_⟩
      · rw [show distance m (State.mk dest ((i+1)::st)).pc = 0 from clear _ List.mem_cons_self]
        exact empty all
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact clear _ (by simp)
        · exact ih.2 j rest
    | @leave i j st _ =>
      exact ⟨(ih.2 j List.mem_cons_self).symm ▸ empty all,
        fun _ mem => ih.2 _ (List.mem_cons_of_mem _ mem)⟩

end SoraSwap.CodeC10WriteFlow
