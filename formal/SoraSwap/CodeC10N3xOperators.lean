/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xOrdinary
import SoraSwap.CodeC10N3xControl

/-!
Non-frame instructions in the arithmetic body. Control transfers leave
the data state alone. Literal and host handles are interpreted only at
their producing instructions, and Boolean negation creates no quantity.
-/
namespace SoraSwap.CodeC10N3xOperators
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Memory (Word State ptr setReg)
open CodeC10N3xABI (read simple)
open CodeC10N3xBody (Effect span)
open CodeC10N3xDynamic (sh selected)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xCompute (step ordinary literals)
open CodeC10N3xLineage (Sources produces valueAt handle quantity slotOK)
open CodeC10N3xCells (point write scalar changed)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs Call)
open CodeQuoteMachine (Step service)

variable {f : File} {p u : Node} {s t first : State} {b v : Word} {decode : Word → Option Nat}
  {r : Request} {e : Inputs} {sub : Call} {d k x i j id : Nat}

def Literal (e : Inputs) (r : Request) (decode : Word → Option Nat) (p : Node)
    (k : Nat) (v : Word) :=
  ∀ key cell, literals.find? (fun pair => pair.2 == k) = some (key,cell) →
    ∀ q, scalar e r p (.literal key) = some q → decode v = some q

theorem literal (hit : read f p.pc = some (.literal 0x34 d k))
    (interpret : Literal e r decode p k v)
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (setReg s d v) := by
  obtain ⟨st,ran,rfl⟩ := CodeC10N3xOrdinary.next hit rfl edge
  simp [ordinary,Option.bind_eq_some_iff] at ran
  obtain ⟨key,⟨cell,h⟩,rfl⟩ := ran
  refine write (v := v) ?_ rfl rfl
  exact fun q value => .inr (.inr ⟨by simp [produces,hit],interpret _ _ h _ value⟩)

theorem negate (hit : read f p.pc = some (.immediate 0x23 d x 1))
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (setReg s d (s.reg x ^^^ 1)) := by
  obtain ⟨st,ran,rfl⟩ := CodeC10N3xOrdinary.next hit rfl edge
  simp only [ordinary] at ran
  split at ran <;> simp [guard,Option.bind_eq_some_iff] at ran
  all_goals first | subst st | obtain ⟨_,rfl⟩ := ran
  all_goals exact write (v := s.reg x ^^^ 1) (CodeC10N3xCells.ignore rfl) rfl rfl

private theorem untouched {st : CodeQuoteIR.State} {a : Step}
    (h : step f (sh r.order) i st = some a)
    (control : instruction (text f) i = .jump j ∨ instruction (text f) i = .branch j)
    (moving : ∀ pr, a ≠ .stop pr) :
    match a with
    | .next _ t | .fork _ _ _ t => t = st
    | _ => False := by
  simp [step,(selected r.order).2.2.2,guard,Option.bind_eq_some_iff] at h
  have yes := h.2
  split at yes
  · simp [Option.bind_eq_some_iff] at yes
    obtain ⟨_,_,_,rfl⟩ := yes
    exact (moving _ rfl).elim
  obtain ⟨ins,hit,hit'⟩ := Option.bind_eq_some_iff.mp yes
  simp [instruction,CodeC10Control.control,hit] at control
  rcases control with jump | branch
  · rw [jump] at hit'
    cases hit'
    rfl
  · rw [branch] at hit'
    simp only [CodeC10N3xCompute.branch,Option.bind_eq_bind,Option.pure_def] at hit'
    repeat' first
      | split at hit'
      | rw [Option.bind_eq_some_iff] at hit'; obtain ⟨_,_,hit'⟩ := hit'
      | contradiction
      | cases hit'; rfl

theorem control (edge : Edge f (sh r.order) e sub r.args p u)
    (flow : instruction (text f) p.pc = .jump j ∨ instruction (text f) p.pc = .branch j) :
    Sources f e r b decode first p s u s := by
  cases edge with
  | next h | branch h | invoke h =>
    have same := untouched h flow (fun _ eq => by contradiction)
    simp only at same
    all_goals first | contradiction | subst_vars
    all_goals
      intro dst q hit
      exact .inl (point dst hit rfl rfl rfl)

/-- The host may return a fresh handle and destroy scratch registers.
The active stack must be preserved. Its bytes elsewhere are unrestricted. -/
structure Service (e : Inputs) (r : Request) (b : Word) (decode : Word → Option Nat)
    (p : Node) (s t : State) (id : Nat) : Prop where
  valid : t.valid = true
  preserved : ∀ i, ¬ (10 ≤ i ∧ i ≤ 15) → t.reg i = s.reg i
  stack : ∀ k, k % 8 = 0 → k + 8 ≤ span r.order → t.mem (ptr b k) = s.mem (ptr b k)
  value : ∀ w, service p.state id = some w →
    ∀ q, scalar e r p w = some q → decode (t.reg 10) = some q

theorem serviceEffect (hit : read f p.pc = some (.syscall id))
    (host : Service e r b decode p s t id) :
    Effect f r.order b p.pc s t := by
  refine ⟨host.valid,?_,?_,fun k ok within diff => (diff (host.stack k ok within)).elim⟩
  · unfold CodeC10N3xABI.read at hit
    intro i ok
    apply host.preserved
    simpa [CodeC10Authority.changes,hit] using ok
  · simp [simple,hit]

theorem response (edge : Edge f (sh r.order) e sub r.args p u)
    (hit : read f p.pc = some (.syscall id)) :
    ∃ w, service p.state id = some w ∧ u = changed p (p.state.host w) := by
  have flow : instruction (text f) p.pc = .host id := by
    unfold CodeC10N3xABI.read at hit
    rw [instruction,CodeC10Control.control,hit]
    rfl
  have ne := (CodeC10N3xControl.host edge flow).1
  unfold CodeC10N3xABI.read at hit
  cases edge with
  | next h | branch h | invoke h =>
    simp only at hit
    simp [step,guard,hit,(selected r.order).2.2.2,CodeC10Control.project,
      Option.bind_eq_some_iff] at h
    split at h <;> simp [Option.bind_eq_some_iff] at h
    all_goals
      obtain ⟨_,w,ok,rfl,rfl⟩ := h
      exact ⟨w,ok,rfl⟩

private theorem other (v : CodeQuoteIR.State) (w : CodeQuoteIR.Word) (i : Nat)
    (out : ¬ (10 ≤ i ∧ i ≤ 15)) : (v.host w).reg i = v.reg i := by
  have ne : ∀ k, 10 ≤ k → k ≤ 15 → i ≠ k := by intros; omega
  simp only [CodeQuoteIR.State.host,CodeQuoteIR.State.reg]
  rw [CodeC10N3xCells.lookup (ne 10 (by decide) (by decide)),
      CodeC10N3xCells.lookup (ne 11 (by decide) (by decide)),
      CodeC10N3xCells.lookup (ne 12 (by decide) (by decide)),
      CodeC10N3xCells.lookup (ne 13 (by decide) (by decide)),
      CodeC10N3xCells.lookup (ne 14 (by decide) (by decide)),
      CodeC10N3xCells.lookup (ne 15 (by decide) (by decide))]

theorem serviceSources (hit : read f p.pc = some (.syscall id))
    (edge : Edge f (sh r.order) e sub r.args p u)
    (host : Service e r b decode p s t id) : Sources f e r b decode first p s u t := by
  obtain ⟨w,got,rfl⟩ := response edge hit
  intro dst q observed
  cases dst with
  | stack k =>
    by_cases good : slotOK r.order k
    · have bound : (sh r.order).bytes ≤ span r.order := by cases r.order <;> decide +kernel
      exact .inl (point (.stack k) observed rfl rfl (host.stack k good.1 (Nat.le_trans good.2 bound)))
    · simp [quantity,valueAt,good,CodeQuoteIR.Word.expr] at observed
  | reg i =>
    by_cases used : 10 ≤ i ∧ i ≤ 15
    · have cases' : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inr (.inr ⟨by simp [produces,hit],host.value _ got _ observed⟩)
      all_goals
        change (none : Option Nat) = some q at observed
        contradiction
    · refine .inl (point (.reg i) observed rfl ?_ (host.preserved _ used))
      simp only [valueAt,changed,other _ _ i used]

end SoraSwap.CodeC10N3xOperators
