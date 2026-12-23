/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xSites

/-!
An inspected path needs no hypotheses about frame addresses for
ordinary operations or about the freshness of a nested result.
-/
namespace SoraSwap.CodeC10N3xAccess
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Policy (Loaded)
open CodeC10Memory (Word State exec aligned alignedPtr ptr)
open CodeC10N3xSites (scan inspect audit table base memory other Certified noUse)
open CodeC10N3xEntry (arrived)
open CodeC10N3xCompute (step)
open CodeC10N3xDynamic (sh)
open CodeC10N3xPath (Node Edge Walk)
open CodeC10N3xABI (Op simple)
open CodeC10N3xSpill (Stable Invocation Returns fresh)
open CodeC10N3xOrdinary (Typed Reads external)
open CodeC10N3xBody (frame)
open CodeQuoteEval (Inputs Call Table)
open CodeQuotePlan (Request)
open CodeQuoteCalls (Order)
open CodeQuoteMachine (Step)

def Visited (f : File) (o : Order) (p : Node) :=
  ∃ fuel, scan f o fuel p.pc p.state = true

variable {x : Loaded} {o : Order} {f : File} {p u : Node} {e : Inputs} {sub : Call}
  {args : List Nat} {r : Request} {op : Op} {t : Table} {s y first : State}
  {b : Word} {decode : Word → Option Nat} {site off j : Nat} {values : List Nat}

theorem begin (ok : Certified x) (o : Order) (t : Table) :
    Visited x.file o (arrived o t) := by
  refine ⟨500,?_⟩
  simp only [arrived,CodeC10N3xEntry.node,(CodeC10N3xEntry.shape o).1]
  exact ok.checked o

theorem checked (atPC : Visited f o p) {a : Step}
    (actual : step f (sh o) p.pc p.state = some a) :
    inspect f o p.pc p.state a = true := by
  obtain ⟨fuel,hit⟩ := atPC
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [scan,actual,Bool.and_eq_true] at hit
    exact hit.1

theorem remaining {fuel : Nat} (hit : scan f o (fuel+1) p.pc p.state = true)
    (path : Edge f (sh o) e sub args p u) : scan f o fuel u.pc u.state = true := by
  cases path with
  | next h | invoke h =>
    simp only [scan,h,Bool.and_eq_true] at hit
    exact hit.2
  | branch h =>
    simp only [scan,h,Bool.and_eq_true] at hit
    have both := hit.2
    simp only
    split
    · exact both.1
    · exact both.2

theorem advance (atPC : Visited f o p) (path : Edge f (sh o) e sub args p u) :
    Visited f o u := by
  obtain ⟨fuel,hit⟩ := atPC
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    exact ⟨fuel,remaining hit path⟩

theorem inspected (ok : Certified x)
    (path : Walk x.file (sh o) e sub args (arrived o t) p) : Visited x.file o p := by
  induction path with
  | nil => exact begin ok _ _
  | snoc _ edge prior => exact advance prior edge

private theorem listed {a : Nat} {cells : CodeQuoteIR.Cells} {term : CodeQuoteIR.Expr}
    (known : (CodeQuoteIR.get cells a).expr = some term) :
    (a,CodeQuoteIR.get cells a) ∈ cells := by
  unfold CodeQuoteIR.get at *
  cases found : cells.lookup a with
  | none =>
    rw [found] at known
    contradiction
  | some w =>
    obtain ⟨_,_,eq⟩ := List.lookup_eq_some_iff.mp found
    rw [eq.1]
    simp

theorem retained (visited : Visited f r.order p)
    (inv : Invocation f e r sub p u j site off values) : Stable e r p site off values := by
  obtain ⟨dst,params,_,hit,_⟩ := inv.called
  have safe := checked visited hit
  simp only [inspect,inv.label,Option.any_some,table,List.all_eq_true] at safe
  apply CodeC10N3xSpill.stable
  intro loc term _ expr
  have member : ∃ i, (i,CodeC10N3xLineage.valueAt r.order p loc) ∈
      p.state.regs ++ p.state.stack := by
    cases loc with
    | reg i =>
      simp only [CodeC10N3xLineage.valueAt,CodeQuoteIR.State.reg] at expr ⊢
      split at expr <;> try contradiction
      rename_i small
      rw [ite_eq_left small]
      split at expr <;> try contradiction
      rename_i nz
      rw [ite_eq_right nz]
      exact ⟨i,List.mem_append_left _ (listed expr)⟩
    | stack k =>
      simp only [CodeC10N3xLineage.valueAt] at expr ⊢
      split at expr <;> try contradiction
      rename_i valid
      rw [ite_eq_left valid]
      exact ⟨_,List.mem_append_right _ (listed expr)⟩
  obtain ⟨i,mem⟩ := member
  simpa [noUse,expr] using safe _ mem

/-- The nested return supplies the ABI effects and results only. -/
def Returned (f : File) (e : Inputs) (r : Request) (sub : Call) (b : Word)
    (decode : Word → Option Nat) (p u : Node) (s t : State) (j : Nat) :=
  ∀ site off values, Invocation f e r sub p u j site off values →
    CodeC10N3xSpill.Returned r.order b decode s t off values

theorem restore (visited : Visited f r.order p)
    (returned : Returned f e r sub b decode p u s y j) :
    Returns f e r sub b decode p u s y j := by
  exact fun _ _ _ inv => ⟨returned _ _ _ inv,retained visited inv⟩

theorem classified (visited : Visited f r.order p)
    (edge : Edge f (sh r.order) e sub r.args p u) (code : simple f p.pc = some op) :
    memory r.order p.state (some op) = true := by
  have flow := CodeC10N3xEffects.fallsThrough code
  have facts := CodeC10N3xEffects.decoded code
  cases edge with
  | next hit | branch hit =>
    simpa [inspect,code] using checked visited hit
  | invoke hit =>
    simp only [instruction,CodeC10Control.control] at flow
    split at flow <;> try contradiction
    rename_i ins word
    simp [step,guard,word,(CodeC10N3xDynamic.selected r.order).2.2.2,flow,
      Option.bind_eq_some_iff] at hit
    split at hit <;> simp [Option.bind_eq_some_iff] at hit

/-- Only loads through unpacked state or asset descriptors need a
host interpretation. In-frame loads and stores require no witness. -/
def HostRead (e : Inputs) (r : Request) (decode : Word → Option Nat)
    (p : Node) (s : State) : Op → Prop
  | .load _ x k => external (p.state.reg x) →
      aligned (ptr (s.reg x) k) = true ∧ Typed e r decode p s x k
  | _ => True

private theorem checkedBase {o : Order} {p : Node} {i k : Nat}
    (frame : frame o b s) (hit : base o p.state i k = true) :
    i = 31 ∧ p.state.reg 31 = .frame (CodeC10N3xCells.atBase o) ∧
      aligned (ptr (s.reg i) k) = true := by
  simp only [base,decide_eq_true_eq] at hit
  obtain ⟨rfl,top,alignedK,_⟩ := hit
  rw [frame.1]
  exact ⟨rfl,top,alignedPtr frame.2.2.1 alignedK⟩

theorem reads (shape : memory r.order p.state (some op) = true)
    (active : frame r.order b s) (input : HostRead e r decode p s op) :
    Reads e r b decode first p s op ∧ (exec s op).valid = true := by
  cases op with
  | add | imm => exact ⟨trivial,active.2.1⟩
  | store src i k =>
    obtain ⟨rfl,top,word⟩ := checkedBase (p := p) (i := i) (k := k) active shape
    exact ⟨⟨rfl,top,active.1⟩,by simp [exec,active.2.1,word]⟩
  | load d i k =>
    simp only [memory,Bool.or_eq_true] at shape
    rcases shape with same | host
    · obtain ⟨rfl,top,word⟩ := checkedBase (p := p) active same
      exact ⟨.inl ⟨top,active.1⟩,by simp [exec,CodeC10Memory.setReg,active.2.1,word]⟩
    · have ext : external (p.state.reg i) := by
        cases h : p.state.reg i <;> simp [h,other,external] at host ⊢
      obtain ⟨alignedK,typed⟩ := input ext
      exact ⟨.inr (.inr ⟨ext,typed⟩),by simp [exec,CodeC10Memory.setReg,active.2.1,alignedK]⟩

end SoraSwap.CodeC10N3xAccess
