/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xDynamic

/-!
An evaluated quote edge has a legal physical successor. Private calls
resume after the call word. At conditional branches the only extra input
is agreement on the zero test of the compared register.
-/
namespace SoraSwap.CodeC10N3xControl
open CodeC10Image (File text)
open CodeC10Control (instruction project)
open CodeC10N3xABI (read)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xCompute (step)
open CodeC10Memory (State)
open CodeQuoteIR (Shape)
open CodeQuoteEval (Inputs Call eval)
open CodeQuoteMachine (Step)

variable {f : File} {sh : Shape} {e : Inputs} {call : Call} {args : List Nat}
  {p u : Node} {s : State} {op x j : Nat} {delta : Int}

def Condition (e : Inputs) (args : List Nat) (p : Node) (s : State) (x : Nat) : Prop :=
  match p.state.reg x with
  | .immediate n => s.reg x ≠ 0 ↔ n ≠ 0
  | .value q => s.reg x ≠ 0 ↔ eval e args p.table q ≠ 0
  | .negated q => s.reg x ≠ 0 ↔ eval e args p.table q = 0
  | _ => False

def destination (e : Inputs) (args : List Nat) (p : Node) : Step → Option Nat
  | .next j _ => some j
  | .fork test j k _ => some (if eval e args p.table test ≠ 0 then j else k)
  | .invoke .. => some (p.pc+1)
  | .stop _ => none

theorem moved (edge : Edge f sh e call args p u) :
    ∃ a, step f sh p.pc p.state = some a ∧ destination e args p a = some u.pc := by
  cases edge with
  | next h | branch h | invoke h _ _ _ => exact ⟨_,h,rfl⟩

def Routed (f : File) (e : Inputs) (args : List Nat) (p u : Node) : Prop :=
  match instruction (text f) p.pc with
  | .branch dst => ∃ ins a, read f p.pc = some ins ∧
      CodeC10N3xCompute.branch ins p.pc dst p.state = some a ∧
      destination e args p a = some u.pc
  | _ => u.pc ∈ CodeC10Authority.next (text f) p.pc

set_option maxHeartbeats 1000000

private theorem invoked {label target : Nat} {a : Step}
    (h : CodeQuoteMachine.call sh p.state label target = some a) :
    destination e args p a = some (p.pc+1) := by
  simp only [CodeQuoteMachine.call,Option.bind_eq_bind,Option.pure_def] at h
  repeat' first
    | rw [Option.bind_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h
    | split at h
    | contradiction
    | cases h; rfl

theorem routed (edge : Edge f sh e call args p u) : Routed f e args p u := by
  obtain ⟨a,h,pc⟩ := moved edge
  simp only [step,Option.bind_eq_bind,Option.pure_def] at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  split at h
  case' h_1 =>
    split at h
    case isTrue =>
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨_,_,h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨_,_,eq⟩ := h
      cases eq
      contradiction
  all_goals
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨ins,word,h⟩ := h
    have instr : instruction (text f) p.pc = project p.pc ins := by
      rw [instruction,CodeC10Control.control,word]
    split at h <;> first | contradiction | skip
    all_goals
      rename_i flow
      rw [flow] at instr
      simp only [Routed,CodeC10Authority.next,instr,CodeFlow.edges]
      repeat' first
        | rw [Option.bind_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h
        | exact ⟨ins,a,word,h,pc⟩
        | cases h; contradiction
        | have resume := invoked (e := e) (args := args) h
          rw [resume] at pc
          exact List.mem_singleton.mpr (Option.some.inj pc).symm
        | cases h; exact List.mem_singleton.mpr (Option.some.inj pc).symm
    all_goals
      cases h
      simp
      exact ⟨by assumption,(Option.some.inj pc).symm⟩

theorem conditional (edge : Edge f sh e call args p u)
    (flow : instruction (text f) p.pc = .branch j) :
    ∃ ins a, read f p.pc = some ins ∧ CodeC10N3xCompute.branch ins p.pc j p.state = some a ∧
      destination e args p a = some u.pc := by
  simpa only [Routed,flow] using routed edge

theorem successor (edge : Edge f sh e call args p u) :
    u.pc ∈ CodeC10Authority.next (text f) p.pc := by
  have hit := routed edge
  unfold Routed at hit
  split at hit
  · rename_i j flow
    obtain ⟨_,a,_,test,pc⟩ := hit
    simp only [CodeC10Authority.next,flow,CodeFlow.edges,List.mem_cons,List.not_mem_nil,or_false]
    simp only [CodeC10N3xCompute.branch,Option.bind_eq_bind,Option.pure_def] at test
    repeat' first
      | rw [Option.bind_eq_some_iff] at test; obtain ⟨_,_,test⟩ := test
      | split at test
      | contradiction
      | cases test; simp only [destination,Option.some.injEq] at pc; rw [← pc]
    all_goals repeat' first | split | exact Or.inl rfl | exact Or.inr rfl
  · exact hit

/-- BEQ (0x40) jumps on zero. BNE (0x41) jumps on a nonzero word.
The right operand is the architectural zero register. -/
theorem branch (edge : Edge f sh e call args p u)
    (read : CodeC10N3xABI.read f p.pc = some (.branch op x 0 delta))
    (flow : instruction (text f) p.pc = .branch j)
    (agree : Condition e args p s x) :
    (op = 0x40 ∧ u.pc = if s.reg x = 0 then j else p.pc+1) ∨
    (op = 0x41 ∧ u.pc = if s.reg x ≠ 0 then j else p.pc+1) := by
  obtain ⟨ins,a,word,test,pc⟩ := conditional edge flow
  cases Option.some.inj (read.symm.trans word)
  simp only [CodeC10N3xCompute.branch,Option.bind_eq_bind,Option.pure_def,
    Option.bind_eq_some_iff] at test
  obtain ⟨_,kind,test⟩ := test
  have kinds : op = 0x40 ∨ op = 0x41 := by
    by_cases h : op = 0x40
    · exact Or.inl h
    · exact Or.inr (by simpa [guard,h] using kind)
  unfold Condition at agree
  split at test <;> first | contradiction | skip
  all_goals
    rename_i reg
    rw [reg] at agree
    try rw [Option.bind_eq_some_iff] at test; obtain ⟨_,_,test⟩ := test
    cases test
    simp only [destination,Option.some.injEq] at pc
    rcases kinds with rfl | rfl <;> simp at agree pc ⊢
  all_goals
    rw [← pc]
    split <;> split <;> first | rfl | grind only

theorem decodedBranch (edge : Edge f sh e call args p u)
    (flow : instruction (text f) p.pc = .branch j) :
    ∃ op x delta, read f p.pc = some (.branch op x 0 delta) ∧
      (op = 0x40 ∨ op = 0x41) ∧ (p.pc : Int) + delta = (j : Int) := by
  obtain ⟨ins,_,word,test,_⟩ := conditional edge flow
  unfold CodeC10N3xCompute.branch at test
  split at test
  · rename_i op x delta
    refine ⟨op,x,delta,word,?_,?_⟩
    · obtain ⟨_,kind,_⟩ := Option.bind_eq_some_iff.mp test
      by_cases h : op = 0x40
      · exact Or.inl h
      · exact Or.inr (by simpa [guard,h] using kind)
    · unfold CodeC10N3xABI.read at word
      rw [instruction,CodeC10Control.control,word] at flow
      change CodeC10Control.target p.pc delta CodeFlow.Inst.branch = _ at flow
      obtain ⟨addr,eq,hit⟩ := CodeC10Control.offset _ _ (by simp) flow
      cases hit
      exact eq
  · contradiction

theorem jump (edge : Edge f sh e call args p u)
    (flow : instruction (text f) p.pc = .jump j) : u.pc = j := by
  simpa [CodeC10Authority.next,flow,CodeFlow.edges] using successor edge

theorem ordinary (edge : Edge f sh e call args p u)
    (flow : instruction (text f) p.pc = .next) : u.pc = p.pc+1 := by
  simpa [CodeC10Authority.next,flow,CodeFlow.edges] using successor edge

theorem resume (edge : Edge f sh e call args p u)
    (flow : instruction (text f) p.pc = .call j) : u.pc = p.pc+1 := by
  simpa [CodeC10Authority.next,flow] using successor edge

theorem host {id : Nat} (edge : Edge f sh e call args p u)
    (flow : instruction (text f) p.pc = .host id) : id ≠ 4 ∧ u.pc = p.pc+1 := by
  simpa [CodeC10Authority.next,flow,CodeFlow.edges] using successor edge

end SoraSwap.CodeC10N3xControl
