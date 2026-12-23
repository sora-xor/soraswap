/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Memory

/-!
Memory effects between the quote prologue and epilogue. A nested ABI
call returns with its stack pointer restored. Within the active frames
it may overwrite all words of its declared output buffer. The caller
must therefore establish the buffer address and size on every edge.
-/
namespace SoraSwap.CodeC10N3xBody
open CodeC10Memory (Word State ptr aligned sameOffset exec)
open CodeC10N3xABI (Checked read simple call body edge storeOK saved allowed)
open CodeC10N3xAmounts (inputsReady writesBegin job frameSize)
open CodeC10Image (File text)
open CodeFlow (fetch)
open CodeQuoteCalls (Order)

def span (o : Order) := frameSize o + (job o).bytes

def fixed (o : Order) (k : Nat) :=
  k % 8 = 0 ∧ k + 8 ≤ span o ∧ ¬ allowed o k

instance (o : Order) (k : Nat) : Decidable (fixed o k) := by
  unfold fixed
  infer_instance

def frame (o : Order) (b : Word) (s : State) :=
  s.reg 31 = b ∧ s.valid = true ∧ aligned b = true ∧ b.toNat + span o ≤ 2^64

def Keeps (o : Order) (b : Word) (s t : State) :=
  ∀ k, fixed o k → t.mem (ptr b k) = s.mem (ptr b k)

def Output (s : State) (a : Word) :=
  ∃ k < (s.reg 13).toNat, a = ptr (s.reg 12) (8*k)

/-- Effect contract on a returning body step. Host calls may affect
memory outside the stack. A direct store changes only its destination.
Ordinary register definitions use the decoded clobber set. -/
structure Effect (f : File) (o : Order) (b : Word) (i : Nat) (s t : State) : Prop where
  valid : t.valid = true
  regs : ∀ r, CodeC10Authority.changes (fetch (text f) i) r = false → t.reg r = s.reg r
  simpleStep : ∀ op, simple f i = some op → t = exec s op
  memory : ∀ k, k % 8 = 0 → k + 8 ≤ span o → t.mem (ptr b k) ≠ s.mem (ptr b k) →
    if call f i then Output s (ptr b k) else
      ∃ src base delta, read f i = some (.store src base delta) ∧
        ptr b k = s.reg base + BitVec.ofInt 64 delta

inductive Run (f : File) (o : Order) (b : Word) (start : State) : Nat → State → Prop
  | initial : Run f o b start (inputsReady o) start
  | more {i j s t} : Run f o b start i s → body o i = true →
    j ∈ CodeC10Authority.next (text f) i → Effect f o b i s t → Run f o b start j t

def scratch (o : Order) := frameSize o - 16

def Ready (f : File) (o : Order) (b : Word) (i : Nat) (s : State) :=
  (call f (i+1) = true → s.reg 12 = ptr b (scratch o)) ∧
  (call f i = true → s.reg 12 = ptr b (scratch o) ∧
    ((s.reg 13).toNat = 1 ∨ (s.reg 13).toNat = 2))

variable {o : Order} {f : File} {b : Word} {s t initial : State} {i j k : Nat}

theorem width (o : Order) :
    span o < 2^64 ∧ frameSize o ≤ span o ∧
    allowed o (scratch o) ∧ allowed o (scratch o+8) := by
  cases o <;> decide +kernel

theorem prepared (state : frame o b s) (ready : Ready f o b i s)
    (step : Effect f o b i s t) (ok : edge f o i j = true) : Ready f o b j t := by
  simp only [edge,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  constructor
  · intro yes
    have reg := ok.1.2.resolve_left (by simp [yes])
    rw [step.simpleStep _ reg]
    simp [exec,CodeC10Memory.setReg,state.1,ptr,scratch]
  · intro yes
    obtain ⟨rfl,word⟩ := ok.2.resolve_left (by simp [yes])
    have ptrAt := ready.1 yes
    rcases word with small | big
    · rw [step.simpleStep _ small]
      exact ⟨ptrAt,Or.inl rfl⟩
    · rw [step.simpleStep _ big]
      exact ⟨ptrAt,Or.inr rfl⟩

theorem outputLocal (ready : Ready f o b i s) (nested : call f i = true)
    (inside : k + 8 ≤ span o) (hit : Output s (ptr b k)) : allowed o k := by
  obtain ⟨pointer,size⟩ := ready.2 nested
  obtain ⟨index,lt,eq⟩ := hit
  rw [pointer,CodeC10Memory.shift] at eq
  obtain ⟨bound,_,lo,hi⟩ := width o
  have ord : index = 0 ∨ index = 1 := by omega
  have limit : scratch o + 8*index < 2^64 := by
    unfold allowed at lo hi
    omega
  have same := (sameOffset b (by omega : k < 2^64) limit).mp eq
  subst k
  rcases ord with rfl | rfl
  · exact lo
  · exact hi

theorem directLocal {src base : Nat} {d : Int}
    (state : frame o b s) (inside : k + 8 ≤ span o) (ok : storeOK o (read f i) = true)
    (ins : read f i = some (.store src base d)) (dest : ptr b k = s.reg base + BitVec.ofInt 64 d) :
    allowed o k := by
  have shape : base = 31 ∧ ∃ off, d = Int.ofNat off ∧ allowed o off := by
    rw [ins] at ok
    cases d <;> by_cases h : base = 31 <;> simp [storeOK,h] at ok ⊢
    rename_i off
    subst base
    exact ⟨off,rfl,of_decide_eq_true ok⟩
  obtain ⟨rfl,off,rfl,allow⟩ := shape
  rw [state.1] at dest
  have eq : BitVec.ofInt 64 (Int.ofNat off) = BitVec.ofNat 64 off := by
    simp
  rw [eq] at dest
  obtain ⟨bound,le,_⟩ := width o
  have limit := allow.2.2.1
  have same := (sameOffset b (by omega : k < 2^64) (by omega : off < 2^64)).mp dest
  exact same.symm ▸ allow

theorem untouched (ready : Ready f o b i s) (state : frame o b s)
    (step : Effect f o b i s t) (checked : storeOK o (read f i) = true) : Keeps o b s t := by
  intro k stable
  apply Classical.byContradiction
  intro diff
  have change := step.memory _ stable.1 stable.2.1 diff
  apply stable.2.2
  split at change
  · exact outputLocal ready (by assumption) stable.2.1 change
  · obtain ⟨_,_,_,hit,eq⟩ := change
    exact directLocal state stable.2.1 checked hit eq

theorem preserved (ok : Checked f o) (entry : frame o b initial)
    (run : Run f o b initial i s) :
    frame o b s ∧ Ready f o b i s ∧ Keeps o b initial s := by
  induction run with
  | initial =>
    exact ⟨entry,by simp [Ready,ok.entry],fun _ _ => rfl⟩
  | @more i j s t _ within dest step ih =>
    obtain ⟨state,ready,kept⟩ := ih
    obtain ⟨reg,store,next⟩ := ok.protections _ within
    exact ⟨⟨(step.regs 31 reg).trans state.1,step.valid,state.2.2⟩,
      prepared state ready step (next _ dest),
      fun k stable => (untouched ready state step store k stable).trans (kept k stable)⟩

end SoraSwap.CodeC10N3xBody
