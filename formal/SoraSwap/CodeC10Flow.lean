/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Control
import SoraSwap.CodeDispatch

/-! A witness labels each PC with five bits for transfers, minting, burning,
registration and nested calls. Check both edges of every branch and
the return continuation of every call, even for unreachable code. -/
namespace SoraSwap.CodeC10Flow
open CodeFlow (Text Inst fetch label within demand need admitted edges services State trans)
open CodeC10Control (instruction control)

def checkAt (t : Text) (labels pc : Nat) :=
  let inst := instruction t pc
  let mask := label labels pc
  admitted inst && within (demand inst) mask &&
    (edges pc inst).all fun dst => dst < t.size && within (label labels dst) mask

def scan (t : Text) (labels : Nat) : Nat → Nat → Bool
  | 0, i => i >= t.size || checkAt t labels i
  | d+1, i => scan t labels d i && scan t labels d (i + (1 <<< d))

def check (t : Text) (labels depth : Nat) :=
  t.size ≤ (1 <<< depth) && scan t labels depth 0

structure Valid (t : Text) (labels : Nat) : Prop where
  word : ∀ pc, pc < t.size → admitted (instruction t pc)
  effects : ∀ pc, pc < t.size → within (demand (instruction t pc)) (label labels pc)
  successors : ∀ pc, pc < t.size → ∀ q ∈ edges pc (instruction t pc),
    q < t.size ∧ within (label labels q) (label labels pc)

variable {t : Text} {labels depth pc pos cap id : Nat}

theorem covers (h : scan t labels depth pos) (lo : pos ≤ pc)
    (hi : pc < pos + (1 <<< depth)) (live : pc < t.size) : checkAt t labels pc := by
  induction depth generalizing pos with
  | zero =>
    have eq : pos = pc := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    simpa [scan,Nat.not_le.mpr live] using h
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : pc < pos + (1 <<< n)
    · exact ih h.1 lo side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem checked (ok : check t labels depth) : Valid t labels := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have every (pc : Nat) (live : pc < t.size) := covers ok.2 (Nat.zero_le pc) (by omega) live
  simp only [checkAt,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at every
  exact ⟨fun i h => (every i h).1.1,fun i h => (every i h).1.2,fun i h => (every i h).2⟩

def walk (t : Text) (id : Nat) (pc : Nat) : List Nat → Bool
  | [] => decide (instruction t pc = .host id)
  | dst::tail => (edges pc (instruction t pc)).contains dst && walk t id dst tail

def Possible (t : Text) (start id : Nat) := ∃ route, walk t id start route

theorem bounded (ok : Valid t labels) (live : pos < t.size) (route : Possible t pos id) :
    within (need id) (label labels pos) := by
  obtain ⟨xs,w⟩ := route
  induction xs generalizing pos with
  | nil =>
    have duty := ok.effects pos live
    rw [of_decide_eq_true w] at duty
    exact duty
  | cons q qs ih =>
    rw [walk,Bool.and_eq_true,List.contains_iff_mem] at w
    have dest := ok.successors pos live q w.1
    exact trans (ih dest.1 w.2) dest.2

inductive Step (t : Text) : State → State → Prop
  | ordinary {i j s} : (∀ d, instruction t i ≠ .call d) →
      j ∈ edges i (instruction t i) → Step t ⟨i,s⟩ ⟨j,s⟩
  | enter {i d s} : instruction t i = .call d → Step t ⟨i,s⟩ ⟨d,(i+1)::s⟩
  | leave {i j s} : instruction t i = .ret → Step t ⟨i,j::s⟩ ⟨j,s⟩

inductive Run (t : Text) (start : Nat) : State → Prop
  | start : Run t start ⟨start,[]⟩
  | step {s u} : Run t start s → Step t s u → Run t start u

def Safe (t : Text) (labels cap pc : Nat) :=
  pc < t.size ∧ within (label labels pc) cap

theorem stack {s : State} (ok : Valid t labels) (root : Safe t labels cap pos)
    (run : Run t pos s) : Safe t labels cap s.pc ∧ ∀ i ∈ s.stack, Safe t labels cap i := by
  have next {i j} (here : Safe t labels cap i) (edge : j ∈ edges i (instruction t i)) :
      Safe t labels cap j :=
    let h := ok.successors i here.1 j edge
    ⟨h.1,trans h.2 here.2⟩
  induction run with
  | start => exact ⟨root,by simp⟩
  | step _ edge ih =>
    cases edge with
    | ordinary _ go => exact ⟨next ih.1 go,ih.2⟩
    | enter call =>
      refine ⟨next ih.1 (by simp [call,edges]),?_⟩
      intro r mem
      rcases List.mem_cons.mp mem with rfl|hit
      · exact next ih.1 (by simp [call,edges])
      · exact ih.2 _ hit
    | leave _ => exact ⟨ih.2 _ List.mem_cons_self,fun _ hit => ih.2 _ (List.mem_cons_of_mem _ hit)⟩

theorem restricted (ok : Valid t labels) (live : pc < t.size)
    (host : instruction t pc = .host id) :
    id ∈ services ∧ id ∉ CodeDispatch.excluded ∧ fetch t pc = 0x60000000 + id := by
  have valid := ok.word pc live
  rw [host] at valid
  have mem : id ∈ services := List.contains_iff_mem.mp valid
  exact ⟨mem,CodeDispatch.disjoint _ mem,(CodeC10Control.rawService host).1⟩

theorem allowed {s : State} (ok : Valid t labels) (root : Safe t labels cap pos)
    (run : Run t pos s) (host : instruction t s.pc = .host id) :
    within (need id) cap := by
  have h := (stack ok root run).1
  have effect := ok.effects s.pc h.1
  rw [host] at effect
  exact trans effect h.2

theorem extend {a b : Nat} (edge : b ∈ edges a (instruction t a))
    (route : Possible t b id) : Possible t a id := by
  obtain ⟨xs,path⟩ := route
  exact ⟨b::xs,by rw [walk,Bool.and_eq_true]; exact ⟨List.contains_iff_mem.mpr edge,path⟩⟩

theorem reachable {s : State} (run : Run t pos s) (host : instruction t s.pc = .host id) :
    Possible t pos id := by
  suffices ∀ i ∈ s.pc :: s.stack, Possible t i id → Possible t pos id from
    this _ List.mem_cons_self ⟨[],by simp [walk,host]⟩
  clear host
  induction run with
  | start => simp
  | step _ go ih =>
    intro i mem path
    cases go with
    | ordinary _ edge =>
      rcases List.mem_cons.mp mem with rfl|hit
      · exact ih _ List.mem_cons_self (extend edge path)
      · exact ih _ (List.mem_cons_of_mem _ hit) path
    | enter call =>
      simp only [List.mem_cons] at mem
      rcases mem with rfl|rfl|hit
      · exact ih _ List.mem_cons_self (extend (by simp [call,edges]) path)
      · exact ih _ List.mem_cons_self (extend (by simp [call,edges]) path)
      · exact ih _ (List.mem_cons_of_mem _ hit) path
    | leave _ => exact ih _ (List.mem_cons_of_mem _ mem) path

end SoraSwap.CodeC10Flow
