/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xBody

/-!
Derive body effects from decoded C10 instructions. Aligned load and store
steps use the byte machine through its representation relation. The word
state after a store describes aligned cells only.
-/
namespace SoraSwap.CodeC10N3xEffects
open CodeC10Image (File text)
open CodeC10N3xABI (Op simple call)
open CodeC10N3xBody (Effect)
open CodeC10Control (instruction)
open CodeC10Memory (Word State Image Models lift exec setReg tick ptr put)
open CodeQuoteCalls (Order)

variable {f : File} {i j : Nat} {op : Op} {s : State} {z : Image}

def Decoded (f : File) (i : Nat) : Op → Prop
  | .add d r n => CodeC10N3xABI.read f i = some (.immediate 0x20 d r n)
  | .load d r n => CodeC10N3xABI.read f i = some (.immediate 0x30 d r (.ofNat n))
  | .store d r n => CodeC10N3xABI.read f i = some (.store d r (.ofNat n))
  | .imm d v => ∃ k, CodeC10N3xABI.read f i = some (.literal 0x35 d k) ∧
      CodeC10Literals.scalar f k = some v

theorem decoded (read : simple f i = some op) : Decoded f i op := by
  unfold simple at read
  obtain ⟨ins,h,extract⟩ := Option.bind_eq_some_iff.mp read
  split at extract
  · cases extract; exact h
  · cases extract; exact h
  · cases extract; exact h
  · obtain ⟨v,get,rfl⟩ := Option.map_eq_some_iff.mp extract
    exact ⟨_,h,get⟩
  · contradiction

theorem fallsThrough (read : simple f i = some op) : instruction (text f) i = .next := by
  have h := decoded read
  cases op with
  | add | load | store =>
    simp only [Decoded,CodeC10N3xABI.read] at h
    rw [instruction,CodeC10Control.control,h]
    rfl
  | imm =>
    obtain ⟨_,hit,_⟩ := h
    unfold CodeC10N3xABI.read at hit
    rw [instruction,CodeC10Control.control,hit]
    rfl

theorem effect (o : Order) (b : Word) (read : simple f i = some op)
    (valid : (exec s op).valid = true) : Effect f o b i s (exec s op) := by
  have h := decoded read
  refine ⟨valid,?_,fun _ ok => congrArg (exec s) (Option.some.inj (read.symm.trans ok)),?_⟩
  · intro r stable
    cases op with
    | store => rfl
    | add | load =>
      simp only [Decoded,CodeC10N3xABI.read] at h
      simp [CodeC10Authority.changes,h] at stable
      simp [exec,setReg,Ne.symm stable]
    | imm =>
      obtain ⟨_,hit,_⟩ := h
      unfold CodeC10N3xABI.read at hit
      simp [CodeC10Authority.changes,hit] at stable
      simp [exec,setReg,Ne.symm stable]
  · intro k _ _ diff
    simp only [call,fallsThrough read,Bool.false_eq_true,ite_false]
    cases op with
    | add | load | imm => exact (diff rfl).elim
    | store src base off =>
      have address : ptr b k = ptr (s.reg base) off := by
        apply Classical.byContradiction
        intro other
        exact diff (by simp [exec,put,other])
      exact ⟨src,base,.ofNat off,h,by simpa [ptr] using address⟩

theorem modeled (o : Order) (b : Word) (model : Models s z)
    (read : simple f i = some op) (valid : (exec s op).valid = true) :
    Effect f o b i s (exec s op) ∧ Models (exec s op) (tick z op) := by
  exact ⟨effect o b read valid,CodeC10Memory.step op model valid⟩

theorem bytes (o : Order) (b : Word) (read : simple f i = some op)
    (valid : (exec (lift z) op).valid = true) :
    Effect f o b i (lift z) (exec (lift z) op) ∧ Models (exec (lift z) op) (tick z op) := by
  exact modeled o b (CodeC10Memory.lifted z) read valid

/-- An ordinary decoded instruction supplies the control successor as
well as the body effect. The byte interpretation advances in lockstep. -/
theorem advance {o : Order} {b : Word} {initial : State}
    (path : CodeC10N3xBody.Run f o b initial i s)
    (inside : CodeC10N3xABI.body o i = true) (model : Models s z)
    (read : simple f i = some op) (valid : (exec s op).valid = true) :
    CodeC10N3xBody.Run f o b initial (i+1) (exec s op) ∧ Models (exec s op) (tick z op) := by
  obtain ⟨ok,rep⟩ := modeled o b model read valid
  have next : i+1 ∈ CodeC10Authority.next (text f) i := by
    simp [CodeC10Authority.next,fallsThrough read,CodeFlow.edges]
  exact ⟨.more path inside next ok,rep⟩

/-- Control instructions change only the PC here. The choice of branch
arm is separate from preservation of registers and stack cells. -/
theorem pureControl (o : Order) (b : Word)
    (flow : instruction (text f) i = .branch j ∨ instruction (text f) i = .jump j)
    (valid : s.valid = true) : Effect f o b i s s := by
  refine ⟨valid,fun _ _ => rfl,?_,fun _ _ _ diff => (diff rfl).elim⟩
  intro op read
  rw [fallsThrough read] at flow
  simp at flow

theorem branch (o : Order) (b : Word) (flow : instruction (text f) i = .branch j)
    (valid : s.valid = true) : Effect f o b i s s := by
  exact pureControl o b (Or.inl flow) valid

theorem jump (o : Order) (b : Word) (flow : instruction (text f) i = .jump j)
    (valid : s.valid = true) : Effect f o b i s s := by
  exact pureControl o b (Or.inr flow) valid

/-- For a single-register write, the result's interpretation is a
separate obligation. Only the decoded clobber and memory effects matter. -/
theorem register {d : Nat} (o : Order) (b value : Word)
    (other : simple f i = none)
    (dest : CodeC10Authority.changes (CodeFlow.fetch (text f) i) d = true)
    (valid : s.valid = true) : Effect f o b i s (setReg s d value) := by
  refine ⟨valid,?_,?_,fun _ _ _ diff => (diff rfl).elim⟩
  case refine_2 => simp [other]
  intro r stable
  have ne : r ≠ d := by
    rintro rfl
    rw [dest] at stable
    contradiction
  simp [setReg,ne]

theorem literal {d k : Nat} (o : Order) (b value : Word)
    (read : CodeC10N3xABI.read f i = some (.literal 0x34 d k))
    (valid : s.valid = true) : Effect f o b i s (setReg s d value) := by
  refine register o b value ?_ ?_ valid
  · simp [simple,read]
  · unfold CodeC10N3xABI.read at read
    simp [CodeC10Authority.changes,read]

theorem xorOne {d x : Nat} (o : Order) (b : Word)
    (read : CodeC10N3xABI.read f i = some (.immediate 0x23 d x 1))
    (valid : s.valid = true) : Effect f o b i s (setReg s d (s.reg x ^^^ 1)) := by
  refine register o b _ ?_ ?_ valid
  · simp [simple,read]
  · unfold CodeC10N3xABI.read at read
    simp [CodeC10Authority.changes,read]

/-- A normal host response modeled as updating only register 10.
This does not establish that the host returns or leaves memory intact. -/
theorem response {id : Nat} (o : Order) (b value : Word)
    (read : CodeC10N3xABI.read f i = some (.syscall id))
    (valid : s.valid = true) : Effect f o b i s (setReg s 10 value) := by
  refine register o b value ?_ ?_ valid
  · simp [simple,read]
  · unfold CodeC10N3xABI.read at read
    simp [CodeC10Authority.changes,read]

end SoraSwap.CodeC10N3xEffects
