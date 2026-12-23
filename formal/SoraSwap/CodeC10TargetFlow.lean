/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePassage
import SoraSwap.CodeC10Flow

/-!
The certificate supplies a distance from the start of each call setup.
A positive distance requires the preceding word to have executed on the
same path. Saved continuations and private call targets must have zero
distance. The trace records actual visits in reverse time order.
-/
namespace SoraSwap.CodeC10TargetFlow
open CodeFlow (Text State Inst edges within)
open CodeC10Control (instruction)
open CodeC10Flow (Step Run)
open CodePassage (Site Marks distance bits enters previous)

inductive Reach (t : Text) (start : Nat) : Nat → Prop
  | here : Reach t start start
  | more {p q} : Reach t start p → q ∈ edges p (instruction t p) → Reach t start q

theorem stack {t : Text} {pos : Nat} {s : State} (run : Run t pos s) :
    Reach t pos s.pc ∧ ∀ r ∈ s.stack, Reach t pos r := by
  induction run with
  | start => exact ⟨.here,by simp⟩
  | step _ edge ih =>
    cases edge with
    | ordinary _ go => exact ⟨.more ih.1 go,ih.2⟩
    | enter call =>
      refine ⟨.more ih.1 ?_,?_⟩
      · simp [call,edges]
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | hit
        · exact .more ih.1 (by simp [call,edges])
        · exact ih.2 r hit
    | leave _ =>
      exact ⟨ih.2 _ List.mem_cons_self, fun _ hit => ih.2 _ (List.mem_cons_of_mem _ hit)⟩

def checkAt (t : Text) (m : Marks) (pc : Nat) :=
  let inst := instruction t pc
  let site := match inst with
    | .host 0xa9 => m.sites.any fun s => s.pc == pc && within s.flag (bits m pc)
    | _ => true
  site && (edges pc inst).all fun q =>
    q < t.size && within (bits m q) (bits m pc) && enters m pc q inst

def scan (t : Text) (m : Marks) : Nat → Nat → Bool
  | 0, pc => pc >= t.size || checkAt t m pc
  | d+1, pc => scan t m d pc && scan t m d (pc + (1 <<< d))

def check (t : Text) (m : Marks) (depth : Nat) :=
  t.size ≤ (1 <<< depth) && scan t m depth 0

def Checked (t : Text) (m : Marks) := ∀ i, i < t.size → checkAt t m i = true
def Bounded (t : Text) (start : Nat) := ∀ q, Reach t start q → q < t.size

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

theorem located (h : Checked t m) (safe : Bounded t start) (r : Reach t start i)
    (seen : instruction t i = .host 0xa9) :
    ∃ s ∈ m.sites, s.pc = i ∧ within s.flag (bits m start) = true := by
  have ok := h i (safe _ r)
  simp only [checkAt,seen,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨s,mem,eq,marked⟩ := ok.1
  exact ⟨s,mem,eq,CodeFlow.trans marked (flags h safe r)⟩

inductive History (t : Text) (start : Nat) : State → List Nat → Prop
  | initial : History t start ⟨start,[]⟩ []
  | more {a b prior} : History t start a prior → Step t a b → History t start b (a.pc :: prior)

theorem run (steps : History t start s xs) : Run t start s := by
  induction steps with
  | initial => exact .start
  | more _ step ih => exact .step ih step

theorem history (steps : Run t start s) : ∃ prior, History t start s prior := by
  induction steps with
  | start => exact ⟨[],.initial⟩
  | step _ go ih =>
    obtain ⟨prior,h⟩ := ih
    exact ⟨_,.more h go⟩

def Sequential (t : Text) (start stop n : Nat) (xs : List Nat) :=
  ∃ prior stack, xs = previous stop n ++ prior ∧ n ≤ stop ∧
    History t start ⟨stop-n,stack⟩ prior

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

end SoraSwap.CodeC10TargetFlow
