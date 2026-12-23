/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCells
import SoraSwap.CodeC10N3xControl
import SoraSwap.CodeC10N3xEffects

/-!
Provenance across a returning private call. Decode the actual call site,
arguments, output base and count from the evaluated edge. A returning
callee supplies its own decoded result words and preserves the caller's
saved registers and aligned frame cells outside that output area.
-/
namespace SoraSwap.CodeC10N3xSpill
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Memory (Word State ptr)
open CodeC10N3xBody (Effect Output span)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xCells (atBase)
open CodeC10N3xLineage (Sources quantity handle valueAt Cell slotOK)
open CodeC10N3xDynamic (sh)
open CodeC10N3xCompute (calls roots step)
open CodeQuoteMachine (Step)
open CodeQuoteIR (saved within)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs Call eval put)

variable {f : File} {e : Inputs} {r : Request} {sub : Call} {b : Word}
  {decode : Word → Option Nat} {first s t : State} {p u : Node} {j site off : Nat}
  {values : List Nat}

def next (o : CodeQuoteCalls.Order) (p : Node) (site off : Nat) (values : List Nat) : Node :=
  ⟨p.pc+1,p.state.spill site (atBase o + off) values.length,put p.table site values⟩

structure Invocation (f : File) (e : Inputs) (r : Request) (sub : Call)
    (p u : Node) (j site off : Nat) (values : List Nat) : Prop where
  label : calls.lookup p.pc = some site
  frame : p.state.reg 31 = .frame (atBase r.order)
  pointer : p.state.reg 12 = .frame (atBase r.order + off)
  width : p.state.reg 13 = .immediate values.length
  fits : within (sh r.order) (atBase r.order + off) values.length = true
  called : ∃ dst params, roots.lookup j = some dst ∧
    step f (sh r.order) p.pc p.state = some (.invoke dst values.length params
      (p.state.spill site (atBase r.order + off) values.length)) ∧
    sub dst (params.map (eval e r.args p.table)) = some values
  result : u = next r.order p site off values

/-- An existing expression at a retained location must read the same
value after updating this call label. Reused labels need this condition
only for the expressions that survive the spill. -/
def Survives (o : CodeQuoteCalls.Order) (off count : Nat) : Cell → Prop
  | .reg i => i ∈ saved.tail
  | .stack k => slotOK o k ∧ ∀ i < count, k ≠ off+8*i

def Stable (e : Inputs) (r : Request) (p : Node) (site off : Nat) (values : List Nat) :=
  ∀ loc term, Survives r.order off values.length loc →
    (valueAt r.order p loc).expr = some term →
    eval e r.args (put p.table site values) term = eval e r.args p.table term

/-- A decidable sufficient check for table stability. A retained
expression may mention this label only at indices beyond the reply. -/
def fresh (site count : Nat) : CodeQuoteIR.Expr → Bool
  | .num .. | .field .. | .arg .. => true
  | .result label k => label != site || count ≤ k
  | .readable x | .hasScale x | .scale x => fresh site count x
  | .intAdd x y | .intEq x y | .intLe x y | .add x y | .sub x y | .mul x y
  | .dist x y | .maximum x y | .eq x y | .le x y | .lt x y | .floor x y =>
    fresh site count x && fresh site count y
  | .rounded x m d scale =>
    fresh site count x && fresh site count m && fresh site count d && fresh site count scale

theorem unchanged {term : CodeQuoteIR.Expr} (ok : fresh site values.length term = true)
    (e : Inputs) (args : List Nat) (table : CodeQuoteEval.Table) :
    eval e args (put table site values) term = eval e args table term := by
  induction term with
  | result label k =>
    by_cases eq : label = site
    · simp [fresh,eq] at ok
      simp [eval,put,eq,List.getElem?_eq_none ok]
    · simp [eval,put,eq]
  | _ => simp_all [fresh,eval]

theorem stable (safe : ∀ loc term, Survives r.order off values.length loc →
    (valueAt r.order p loc).expr = some term → fresh site values.length term = true) :
    Stable e r p site off values := by
  intro loc term kept source
  exact unchanged (safe loc term kept source) _ _ _

structure Returned (o : CodeQuoteCalls.Order) (b : Word) (decode : Word → Option Nat)
    (s t : State) (off : Nat) (values : List Nat) : Prop where
  valid : t.valid = true
  stack : t.reg 31 = s.reg 31
  regs : ∀ i ∈ saved.tail, t.reg i = s.reg i
  pointer : s.reg 12 = ptr b off
  width : (s.reg 13).toNat = values.length
  cells : ∀ i < values.length, decode (t.mem (ptr (s.reg 12) (8*i))) = values[i]?
  kept : ∀ k, k % 8 = 0 → k + 8 ≤ span o →
    (∀ i < values.length, k ≠ off+8*i) → t.mem (ptr b k) = s.mem (ptr b k)

def Returns (f : File) (e : Inputs) (r : Request) (sub : Call) (b : Word)
    (decode : Word → Option Nat) (p u : Node) (s t : State) (j : Nat) :=
  ∀ site off values, Invocation f e r sub p u j site off values →
    Returned r.order b decode s t off values ∧ Stable e r p site off values

set_option maxHeartbeats 1500000

private theorem dispatch {i : Nat} {w : CodeQuoteIR.State} {a : Step} {shape : CodeQuoteIR.Shape}
    (h : step f shape i w = some a) (flow : instruction (text f) i = .call j)
    (moving : ∀ pr, a ≠ .stop pr) :
    ∃ site dst, calls.lookup i = some site ∧ roots.lookup j = some dst ∧
      CodeQuoteMachine.call shape w site dst = some a := by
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
      exact (moving _ rfl).elim
  all_goals
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨ins,word,h⟩ := h
    rw [instruction,CodeC10Control.control,word] at flow
    simp only [flow,Option.bind_eq_some_iff] at h
    obtain ⟨site,label,dst,root,ok⟩ := h
    exact ⟨site,dst,label,root,ok⟩

private theorem shapeCall {w : CodeQuoteIR.State} {a : Step} {dst : Nat}
    {o : CodeQuoteCalls.Order} (h : CodeQuoteMachine.call (sh o) w site dst = some a) :
    ∃ off count params, w.reg 31 = .frame (atBase o) ∧
      w.reg 12 = .frame (atBase o + off) ∧ w.reg 13 = .immediate count ∧
      within (sh o) (atBase o + off) count = true ∧
      a = .invoke dst count params (w.spill site (atBase o + off) count) := by
  simp only [CodeQuoteMachine.call,Option.bind_eq_bind,Option.pure_def] at h
  repeat' first
    | rw [Option.bind_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h
    | split at h
    | contradiction
  rename_i base pointer _ n width _ sp _ fit params _
  simp [guard] at sp fit
  have withinFrame := fit.1
  have low : atBase o ≤ base := by
    simp [within] at withinFrame
    unfold atBase
    omega
  refine ⟨base - atBase o,n,params,sp,?_⟩
  rw [Nat.add_sub_of_le low]
  exact ⟨pointer,width,withinFrame,(Option.some.inj h).symm⟩

theorem invocation (edge : Edge f (sh r.order) e sub r.args p u)
    (flow : instruction (text f) p.pc = .call j) :
    ∃ site off values, Invocation f e r sub p u j site off values := by
  cases edge with
  | next h | branch h =>
    obtain ⟨_,_,_,_,called⟩ := dispatch h flow (by simp)
    obtain ⟨_,_,_,_,_,_,_,eq⟩ := shapeCall called
    contradiction
  | @invoke i w table dst count params post site vals h label result size =>
    obtain ⟨site',dst',tag,root,called⟩ := dispatch h flow (by simp)
    cases Option.some.inj (label.symm.trans tag)
    obtain ⟨off,_,_,frame,pointer,width,fit,eq⟩ := shapeCall called
    cases eq
    subst count
    exact ⟨site,off,vals,label,frame,pointer,width,fit,⟨_,_,root,h,result⟩,rfl⟩

private theorem savedReg {i : Nat} {w : CodeQuoteIR.State} {term : CodeQuoteIR.Expr}
    (rs : List Nat) (h : (CodeQuoteIR.get (rs.map fun r => (r,w.reg r)) i).expr = some term) :
    i ∈ rs ∧ (w.reg i).expr = some term := by
  induction rs with
  | nil => simp [CodeQuoteIR.get,CodeQuoteIR.Word.expr] at h
  | cons r rs ih =>
    by_cases eq : i = r
    · subst i
      exact ⟨by simp,by simpa [CodeQuoteIR.get] using h⟩
    · rw [List.map_cons,CodeC10N3xCells.lookup eq] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

private theorem regs {i : Nat} {term : CodeQuoteIR.Expr}
    (frame : p.state.reg 31 = .frame (atBase r.order))
    (h : (valueAt r.order (next r.order p site off values) (.reg i)).expr = some term) :
    i ∈ saved.tail ∧ (valueAt r.order p (.reg i)).expr = some term := by
  by_cases ok : i < 32
  · simp only [valueAt,ok,ite_true,next,CodeQuoteIR.State.spill] at h ⊢
    by_cases zero : i = 0
    · simp [zero,CodeQuoteIR.State.reg,CodeQuoteIR.Word.expr] at h
    by_cases one : i = 1
    · simp [one,CodeQuoteIR.State.reg,CodeQuoteIR.get,CodeQuoteIR.Word.expr] at h
    by_cases sp : i = 31
    · simp only [sp,frame] at h
      contradiction
    rw [CodeQuoteIR.State.reg,ite_eq_right zero,CodeC10N3xCells.lookup one,
      CodeC10N3xCells.lookup sp] at h
    exact savedReg _ h
  · simp [valueAt,ok,CodeQuoteIR.Word.expr] at h

private def cells (site base : Nat) (is : List Nat) (tail : CodeQuoteIR.Cells) :=
  is.map (fun i => (base+8*i,CodeQuoteIR.Word.value (.result site i))) ++ tail

private theorem lookup {base i : Nat} {is : List Nat} (mem : i ∈ is)
    (tail : CodeQuoteIR.Cells) :
    CodeQuoteIR.get (cells site base is tail) (base+8*i) = .value (.result site i) := by
  induction is with
  | nil => contradiction
  | cons k is ih =>
    by_cases eq : i = k
    · subst i; simp [CodeQuoteIR.get,cells]
    · have ne : base+8*i ≠ base+8*k := by omega
      rw [cells,List.map_cons,List.cons_append,CodeC10N3xCells.lookup ne]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

private theorem skip {base loc : Nat} {is : List Nat} (mem : ∀ i ∈ is, loc ≠ base+8*i)
    (tail : CodeQuoteIR.Cells) :
    CodeQuoteIR.get (cells site base is tail) loc = CodeQuoteIR.get tail loc := by
  induction is with
  | nil => rfl
  | cons k is ih =>
    rw [cells,List.map_cons,List.cons_append,CodeC10N3xCells.lookup (mem k (by simp))]
    exact ih fun i hi => mem i (List.mem_cons_of_mem _ hi)

theorem fromCall (flow : instruction (text f) p.pc = .call j)
    (inv : Invocation f e r sub p u j site off values)
    (reply : Returned r.order b decode s t off values)
    (stable : Stable e r p site off values) :
    Sources f e r b decode first p s u t := by
  rw [inv.result]
  intro dst q hit
  obtain ⟨term,expr,rfl⟩ := Option.map_eq_some_iff.mp hit
  have previous (survives : Survives r.order off values.length dst)
      (old : (valueAt r.order p dst).expr = some term)
      (same : handle b t dst = handle b s dst) :
      ∃ src, quantity e r p src = some (eval e r.args (put p.table site values) term) ∧
        handle b t dst = handle b s src := by
    exact ⟨dst,by rw [quantity,old,Option.map_some,stable dst term survives old],same⟩
  cases dst with
  | reg i =>
    obtain ⟨kept,old⟩ := regs inv.frame expr
    exact .inl (previous kept old (reply.regs i kept))
  | stack k =>
    by_cases good : slotOK r.order k
    · change (if slotOK r.order k then CodeQuoteIR.get
        (cells site (atBase r.order + off) (List.range values.length) p.state.stack)
        (atBase r.order + k) else CodeQuoteIR.Word.unknown).expr = some term at expr
      rw [ite_eq_left good] at expr
      by_cases written : ∃ i < values.length, k = off+8*i
      · obtain ⟨i,lt,rfl⟩ := written
        rw [← Nat.add_assoc,lookup (List.mem_range.mpr lt)] at expr
        change some (CodeQuoteIR.Expr.result site i) = some term at expr
        cases expr
        have address : ptr b (off+8*i) = ptr (s.reg 12) (8*i) := by
          rw [reply.pointer,CodeC10Memory.shift]
        refine .inr (.inr ⟨⟨by simp [CodeC10N3xABI.call,flow],i,by rw [reply.width]; exact lt,
          address⟩,?_⟩)
        simp [handle,address,reply.cells i lt,next,eval,put,List.getElem?_eq_getElem lt]
      · have notWritten : ∀ i < values.length, k ≠ off+8*i :=
          fun i lt eq => written ⟨i,lt,eq⟩
        have outside : ∀ i ∈ List.range values.length,
            atBase r.order+k ≠ atBase r.order+off+8*i := by
          intro i mem eq
          exact notWritten i (List.mem_range.mp mem) (by omega)
        rw [skip outside] at expr
        have limit : (sh r.order).bytes ≤ span r.order := by
          cases r.order <;> decide +kernel
        refine .inl (previous ⟨good,notWritten⟩ ?_ (reply.kept k good.1
          (Nat.le_trans good.2 limit) notWritten))
        simpa only [valueAt,good,ite_true,atBase] using expr
    · simp [valueAt,good,CodeQuoteIR.Word.expr] at expr

theorem sources (edge : Edge f (sh r.order) e sub r.args p u)
    (flow : instruction (text f) p.pc = .call j)
    (reply : Returns f e r sub b decode p u s t j) :
    Sources f e r b decode first p s u t := by
  obtain ⟨site,off,values,inv⟩ := invocation edge flow
  obtain ⟨physical,stable⟩ := reply site off values inv
  exact fromCall flow inv physical stable

private theorem onlyStack {i d : Nat} (flow : instruction (text f) i = .call j)
    (kept : CodeC10Authority.changes (CodeFlow.fetch (text f) i) d = false) : d = 31 := by
  unfold instruction CodeC10Control.control at flow
  unfold CodeC10Authority.changes at kept
  cases hit : CodeC10Word.decode (CodeFlow.fetch (text f) i) with
  | none => rw [hit] at flow; contradiction
  | some ins =>
    rw [hit] at kept flow
    cases ins <;> simp [CodeC10Control.project,CodeC10Control.jump,CodeC10Control.target] at flow
    all_goals repeat' first | split at flow | contradiction
    all_goals simp_all

theorem Returned.effect {o : CodeQuoteCalls.Order} {i : Nat}
    (reply : Returned o b decode s t off values)
    (flow : instruction (text f) i = .call j) : Effect f o b i s t := by
  refine ⟨reply.valid,?_,?_,?_⟩
  · intro d kept
    rw [onlyStack flow kept,reply.stack]
  · intro op read
    rw [CodeC10N3xEffects.fallsThrough read] at flow
    contradiction
  · intro k align limit diff
    simp only [CodeC10N3xABI.call,flow,ite_true]
    have touched : ∃ a < values.length, k = off + 8*a := by
      apply Classical.byContradiction
      intro miss
      exact diff (reply.kept k align limit fun a lt eq => miss ⟨a,lt,eq⟩)
    obtain ⟨a,lt,rfl⟩ := touched
    exact ⟨a,by rw [reply.width]; exact lt,by rw [reply.pointer,CodeC10Memory.shift]⟩

theorem effect (edge : Edge f (sh r.order) e sub r.args p u)
    (flow : instruction (text f) p.pc = .call j)
    (reply : Returns f e r sub b decode p u s t j) :
    Effect f r.order b p.pc s t := by
  obtain ⟨site,off,values,inv⟩ := invocation edge flow
  exact (reply site off values inv).1.effect flow

end SoraSwap.CodeC10N3xSpill
