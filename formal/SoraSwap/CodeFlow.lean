/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
The compiler's baseline ABI V1 target uses four-byte aligned little-endian
words. PCs here count words, from zero at the end of the literal table.
A jump with link contributes both the child and the resumption point.
An accepted call may resume only through its recorded return address.
-/
namespace SoraSwap.CodeFlow

structure Text where
  size : Nat
  value : Nat

def fetch (t : Text) (pc : Nat) := (t.value >>> (pc * 32)) % 0x100000000

inductive Inst where
  | next
  | halt
  | ret
  | branch (target : Nat)
  | jump (target : Nat)
  | call (target : Nat)
  | host (id : Nat)
  | bad
  deriving DecidableEq

/-- An offset leaving the stream is rejected, including negative underflow. -/
def relative (pc v modulus : Nat) (op : Nat → Inst) : Inst :=
  if v < modulus / 2 then op (pc + v)
  else if pc + v < modulus then .bad else op (pc + v - modulus)

def decode (pc w : Nat) : Inst :=
  let tag := w >>> 24
  if tag == 0x20 || tag == 0x31 || tag == 0x30 || tag == 0x34 || tag == 0x35 ||
     tag == 0x01 || tag == 0x0f || tag == 0x23 || tag == 0x10 || tag == 0x0e then .next
  else if tag == 0x60 then .host (w % 256)
  else if tag == 0x62 then .host (w % 0x1000000)
  else if tag == 0x40 || tag == 0x41 || tag == 0x42 then relative pc (w % 256) 256 .branch
  else if tag == 0x46 then
    if w >>> 16 == 0x4600 then relative pc (w % 65536) 65536 .jump
    else if w >>> 16 == 0x4601 then relative pc (w % 65536) 65536 .call
    else .bad
  else if w == 0x48000100 then .ret
  else if w == 0x49000000 then .halt
  else .bad

/-- Closed list of host operations present in this build. -/
def services := [
  0x02,0x04,0x20,0x22,0x23,0x2c,0x34,0x35,0x42,0x50,0x51,0x52,0x56,0x5f,
  0x7a,0xa4,0xa9,0xaa,0xe0,0xf0,0xf1,0xf9,0x10001,0x10021,0x10027,0x10035,0x10036,
  0x10101,0x10105,0x10106,0x10107,0x10108,0x10109,0x1010a,0x1010b,0x1010c,0x1010d,
  0x1010e,0x1010f,0x10115,0x10117,0x10120,0x10122,0x10123,0x10124,0x10125,0x10126,
  0x10127,0x10128,0x10129,0x1012a,0x1012b,0x1012c,0x1012d,0x1012f,0x10130,
  0x10140,0x10141,0x10142,0x10143,0x10144,0x10145,0x10147,0x10149,0x1014a,
  0x1014c,0x1014d,0x1014e,0x1014f,0x10150,0x10160]

def admitted : Inst → Bool
  | .bad => false
  | .host id => services.contains id
  | _ => true

def edges (pc : Nat) : Inst → List Nat
  | .halt | .ret | .bad => []
  | .host id => if id == 4 then [] else [pc+1]
  | .branch dst | .call dst => [dst,pc+1]
  | .jump dst => [dst]
  | .next => [pc+1]

def need (id : Nat) :=
  if id == 0x2c then 1 else if id == 0x22 then 2 else if id == 0x23 then 4
  else if id == 0x20 then 8 else if id == 0xa9 then 16 else 0

def demand : Inst → Nat
  | .host id => need id
  | _ => 0

def label (labels pc : Nat) := (labels >>> (pc * 5)) % 32
def within (a b : Nat) := (a &&& b) == a
def instruction (t : Text) (pc : Nat) := decode pc (fetch t pc)

def test (t : Text) (labels pc : Nat) :=
  let inst := instruction t pc
  let cap := label labels pc
  admitted inst && within (demand inst) cap &&
    (edges pc inst).all fun dest => dest < t.size && within (label labels dest) cap

/-- Split large reductions into balanced intervals. -/
def scan (t : Text) (labels : Nat) : Nat → Nat → Bool
  | 0, pc => pc >= t.size || test t labels pc
  | depth+1, pc =>
      scan t labels depth pc && scan t labels depth (pc + (1 <<< depth))

def check (t : Text) (labels depth : Nat) :=
  t.size ≤ (1 <<< depth) && scan t labels depth 0

variable {t : Text} {labels depth pc pos dest id cap a b c : Nat}

theorem scan_sound (h : scan t labels depth pos = true) (lo : pos ≤ pc)
    (hi : pc < pos + (1 <<< depth)) (live : pc < t.size) : test t labels pc = true := by
  induction depth generalizing pos with
  | zero =>
    have eq : pos = pc := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    simpa [scan, Nat.not_le.mpr live] using h
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq, Nat.pow_succ] at hi
    by_cases side : pc < pos + (1 <<< n)
    · exact ih h.1 lo side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem checked (h : check t labels depth = true) (live : pc < t.size) :
    admitted (instruction t pc) = true ∧ within (demand (instruction t pc)) (label labels pc) = true ∧
    ∀ q ∈ edges pc (instruction t pc), q < t.size ∧ within (label labels q) (label labels pc) = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have ok := scan_sound h.2 (Nat.zero_le pc) (by omega) live
  simpa only [test, Bool.and_eq_true, and_assoc, List.all_eq_true, decide_eq_true_eq] using ok

theorem trans (x : within a b = true) (y : within b c = true) : within a c = true := by
  simp only [within,beq_iff_eq] at *
  calc
    a &&& c = (a &&& b) &&& c := by rw [x]
    _ = a := by rw [Nat.and_assoc,y,x]

def Good (t : Text) (labels cap pc : Nat) :=
  pc < t.size ∧ within (label labels pc) cap = true

theorem next (safe : check t labels depth = true) (ok : Good t labels cap pc)
    (edge : dest ∈ edges pc (instruction t pc)) : Good t labels cap dest := by
  have h := (checked safe ok.1).2.2 dest edge
  exact ⟨h.1, trans h.2 ok.2⟩

/-- Static reach includes both branch arms and both continuations of a call. -/
inductive Reach (t : Text) (start : Nat) : Nat → Prop
  | here : Reach t start start
  | more {p q} : Reach t start p → q ∈ edges p (instruction t p) → Reach t start q

theorem reached (safe : check t labels depth = true) (ok : Good t labels cap pos)
    (route : Reach t pos pc) : Good t labels cap pc := by
  induction route with
  | here => exact ok
  | more _ edge ih => exact next safe ih edge

/-- A forward path witness does not require evaluating a solver in the kernel. -/
def walk (t : Text) (id : Nat) (pc : Nat) : List Nat → Bool
  | [] => decide (instruction t pc = .host id)
  | q :: qs => (edges pc (instruction t pc)).contains q && walk t id q qs

def Possible (t : Text) (pos id : Nat) :=
  ∃ pc, Reach t pos pc ∧ instruction t pc = .host id

theorem possible {qs : List Nat} (h : walk t id pc qs = true) (r : Reach t pos pc) :
    Possible t pos id := by
  induction qs generalizing pc with
  | nil => exact ⟨pc,r,of_decide_eq_true h⟩
  | cons q qs ih =>
    rw [walk,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih h.2 (.more r h.1)

theorem bounded (safe : check t labels depth = true) (ok : Good t labels cap pos)
    (p : Possible t pos id) : id ∈ services ∧ within (need id) cap = true := by
  obtain ⟨i,path,got⟩ := p
  have h := reached safe ok path
  have here := checked safe h.1
  rw [got] at here
  exact ⟨List.contains_iff_mem.mp here.1,trans here.2.1 h.2⟩

structure State where
  pc : Nat
  stack : List Nat

/-- For a host call or conditional branch, any surviving successor may be
    taken. A private call pushes its continuation, a return consumes it. -/
inductive Step (t : Text) : State → State → Prop
  | ordinary {i j s} : (∀ d, instruction t i ≠ .call d) →
      j ∈ edges i (instruction t i) → Step t ⟨i,s⟩ ⟨j,s⟩
  | enter {i d s} : instruction t i = .call d → Step t ⟨i,s⟩ ⟨d,(i+1)::s⟩
  | leave {i j s} : instruction t i = .ret → Step t ⟨i,j::s⟩ ⟨j,s⟩

inductive Run (t : Text) (pos : Nat) : State → Prop
  | start : Run t pos ⟨pos,[]⟩
  | step {s u} : Run t pos s → Step t s u → Run t pos u

theorem stack {s : State} (run : Run t pos s) :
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

theorem allowed {s : State} (safe : check t labels depth = true) (ok : Good t labels cap pos)
    (run : Run t pos s) (host : instruction t s.pc = .host id) :
    s.pc < t.size ∧ id ∈ services ∧ within (need id) cap = true :=
  ⟨(reached safe ok (stack run).1).1, bounded safe ok ⟨_,(stack run).1,host⟩⟩

theorem restricted : ∀ id ∈ services,
    id ≠ 0 ∧ id ≠ 0xfd ∧ id ≠ 0x21 ∧ id ≠ 0x24 ∧ id ≠ 0x29 ∧
    id ≠ 0x2a ∧ id ≠ 0x2b ∧ id ≠ 0x25 ∧ id ≠ 0x26 ∧ id ≠ 0x28 := by
  decide +kernel

end SoraSwap.CodeFlow
