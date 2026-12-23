/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xLineage

/-!
Scalar provenance for register assignment and frame stores. The
symbolic frame uses offsets below top. The machine frame uses
addresses above b. Only valid, aligned frame cells are tracked.
-/
namespace SoraSwap.CodeC10N3xCells
open CodeC10Memory (Word State ptr exec put setReg sameOffset)
open CodeC10Image (File)
open CodeQuoteEval (Inputs eval)
open CodeQuoteCalls (Order)
open CodeQuotePlan (Request)
open CodeC10N3xDynamic (sh)
open CodeC10N3xLineage (Cell slotOK valueAt handle quantity Sources produces)
open CodeC10N3xStack (argument)
open CodeC10N3xPath (Node)
open CodeQuoteIR (top within)

def atBase (o : Order) := top - (sh o).bytes

def changed (p : Node) (state : CodeQuoteIR.State) : Node :=
  ⟨p.pc+1,state,p.table⟩

def scalar (e : Inputs) (r : Request) (p : Node) (w : CodeQuoteIR.Word) :=
  w.expr.map (eval e r.args p.table)

def Assigned (f : File) (e : Inputs) (r : Request) (b : Word)
    (decode : Word → Option Nat) (first : State) (p : Node) (s : State)
    (d : Nat) (w : CodeQuoteIR.Word) (v : Word) :=
  ∀ q, scalar e r p w = some q →
    (∃ src, quantity e r p src = some q ∧ v = handle b s src) ∨
    (∃ k < r.order.count, r.args[k]? = some q ∧ v = argument r.order first k) ∨
    (produces f b p s (.reg d) ∧ decode v = some q)

variable {f : File} {e : Inputs} {r : Request} {b v : Word} {decode : Word → Option Nat}
  {first s t : State} {p u : Node} {o : Order} {k i d : Nat} {w : CodeQuoteIR.Word}

theorem ignore (opaqueWord : w.expr = none) : Assigned f e r b decode first p s d w v := by
  intro q hit
  simp [scalar,opaqueWord] at hit

theorem copy (src : Cell) (value : valueAt r.order p src = w) (data : v = handle b s src) :
    Assigned f e r b decode first p s d w v := by
  intro q hit
  exact .inl ⟨src,by rw [quantity,value]; exact hit,data⟩

theorem point (dst : Cell) {q : Nat} (hit : quantity e r u dst = some q) (equal : u.table = p.table)
    (expr : valueAt r.order u dst = valueAt r.order p dst)
    (data : handle b t dst = handle b s dst) :
    ∃ src, quantity e r p src = some q ∧ handle b t dst = handle b s src := by
  exact ⟨dst,by simpa only [quantity,expr,equal] using hit,data⟩

theorem lookup {i j : Nat} (miss : i ≠ j) (w : CodeQuoteIR.Word) (xs : CodeQuoteIR.Cells) :
    CodeQuoteIR.get ((j,w)::xs) i = CodeQuoteIR.get xs i := by
  simp [CodeQuoteIR.get,List.lookup,show (i == j) = false by simpa using miss]

theorem write (ok : Assigned f e r b decode first p s d w v)
    (regs : t.reg = (setReg s d v).reg) (memory : t.mem = s.mem) :
    Sources f e r b decode first p s (changed p (p.state.set d w)) t := by
  intro dst q hit
  cases dst with
  | stack a =>
    exact .inl (point (.stack a) hit rfl rfl (by simp [handle,memory]))
  | reg i =>
    by_cases eq : i = d
    · subst i
      by_cases good : d < 32 ∧ d ≠ 0
      · have hs : valueAt r.order (changed p (p.state.set d w)) (.reg d) = w := by
          simp [valueAt,changed,CodeQuoteIR.State.reg,CodeQuoteIR.State.set,CodeQuoteIR.get,
            good.1,good.2]
        rw [quantity,hs] at hit
        rw [show handle b t (.reg d) = v by simp [handle,regs,setReg]]
        exact ok q hit
      · by_cases far : d < 32
        · have z : d = 0 := by omega
          simp [quantity,valueAt,z,CodeQuoteIR.State.reg,CodeQuoteIR.Word.expr] at hit
        · simp [quantity,valueAt,far,CodeQuoteIR.Word.expr] at hit
    · refine .inl (point (.reg i) hit rfl ?_ ?_)
      · simp [valueAt,changed,CodeQuoteIR.State.set,CodeQuoteIR.State.reg,lookup eq]
      · simp [handle,regs,setReg,eq]

theorem bounds (o : Order) : (sh o).bytes ≤ top ∧ (sh o).bytes % 8 = 0 ∧ top = 1024 := by
  cases o <;> decide +kernel

theorem inside (good : within (sh o) (atBase o+k) 1 = true) : slotOK o k := by
  have size := bounds o
  simp [within,slotOK,atBase] at good ⊢
  omega

theorem small (h : slotOK o k) : k < 2^64 := by
  have size := bounds o
  unfold slotOK at h
  omega

def spilled (o : Order) (p : Node) (src k : Nat) : Node :=
  changed p {p.state with stack := (atBase o+k,p.state.reg src)::p.state.stack}

theorem spill (base : s.reg 31 = b) (src : i < 32) (ok : slotOK r.order k) :
    Sources f e r b decode first p s (spilled r.order p i k) (exec s (.store i 31 k)) := by
  intro dst q hit
  apply Or.inl
  cases dst with
  | reg j => exact point (.reg j) hit rfl rfl rfl
  | stack a =>
    by_cases inside : slotOK r.order a
    · by_cases eq : a = k
      · subst a
        refine ⟨.reg i,?_,by simp [handle,exec,base,put]⟩
        simpa [quantity,valueAt,spilled,changed,atBase,CodeQuoteIR.get,ok,src] using hit
      · refine point (.stack a) hit rfl ?_ ?_
        · have ne : atBase r.order + a ≠ atBase r.order + k := by omega
          simp only [valueAt,inside,ite_true,spilled,changed]
          exact lookup ne _ _
        · have diff : ptr b a ≠ ptr b k := fun e =>
            eq ((sameOffset b (small inside) (small ok)).mp e)
          simp [handle,exec,put,base,diff]
    · simp [quantity,valueAt,inside,CodeQuoteIR.Word.expr] at hit

end SoraSwap.CodeC10N3xCells
