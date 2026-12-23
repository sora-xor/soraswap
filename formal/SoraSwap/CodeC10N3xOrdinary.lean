/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCells
import SoraSwap.CodeC10N3xEffects

/-!
Relate the symbolic instruction at an arithmetic path edge to the
machine's ordinary register and memory operations. Frame words and
input arguments reuse existing handles. Typed external loads take their
meaning from the host.
-/
namespace SoraSwap.CodeC10N3xOrdinary
open CodeC10N3xABI (Op simple read)
open CodeC10N3xEffects (decoded Decoded)
open CodeC10Memory (Word State Image Models ptr exec setReg tick)
open CodeC10Image (File text)
open CodeC10Word (Inst bits)
open CodeC10N3xCompute (ordinary step)
open CodeC10N3xDynamic (sh selected)
open CodeC10N3xLineage (Sources valueAt produces)
open CodeC10N3xCells (atBase changed scalar Assigned write point)
open CodeC10N3xStack (argument)
open CodeC10N3xPath (Node Edge)
open CodeQuoteIR (within)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs eval Call)
open CodeQuoteCalls (Order)

variable {f : File} {p u : Node} {s first : State} {b : Word} {decode : Word → Option Nat}
  {o : Order} {r : Request} {e : Inputs} {sub : Call} {op : Op} {ins : Inst}
  {d i k x : Nat} {n : Int} {args : List Nat}

def valid : Inst → Prop
  | .store i _ _ => i < 32
  | .immediate _ _ i n => i < 32 ∧ -(2^64 : Int) < n
  | _ => True

theorem registers (found : read f i = some ins) : valid ins := by
  unfold CodeC10N3xABI.read CodeC10Word.decode at found
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨fmt,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  change some _ = some ins at rest
  cases Option.some.inj rest
  cases fmt <;> simp [CodeC10Word.unpack,valid,CodeC10Word.rd,CodeC10Word.rs1,CodeC10Word.signed]
  all_goals try split
  all_goals omega

theorem next (found : read f p.pc = some ins)
    (kind : CodeC10Control.project p.pc ins = .next)
    (edge : Edge f (sh o) e sub args p u) :
    ∃ st, ordinary f (sh o) p.state ins = some st ∧ u = changed p st := by
  unfold CodeC10N3xABI.read at found
  cases edge with
  | next h | branch h | invoke h =>
    simp only at found kind
    simp [step,(selected o).2.2.2,found,kind,guard,Option.bind_eq_some_iff] at h
    split at h <;> simp [Option.bind_eq_some_iff] at h
    all_goals
      obtain ⟨_,out,rfl⟩ := h
      exact ⟨_,out,rfl⟩

theorem add (found : read f p.pc = some (.immediate 0x20 d x n))
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (exec s (.add d x n)) := by
  obtain ⟨state,ran,rfl⟩ := next found rfl edge
  obtain ⟨bound,lower⟩ := registers found
  simp [ordinary,Option.bind_eq_some_iff] at ran
  obtain ⟨w,word,rfl⟩ := ran
  refine write (v := s.reg x + BitVec.ofInt 64 n) ?_ rfl rfl
  by_cases zero : bits n (2^64) = 0
  · have eq : n = 0 := by
      unfold bits at zero
      split at zero <;> omega
    cases h : p.state.reg x with
    | frame addr =>
      simp [CodeQuoteIR.plus,h] at word
      rw [← word]
      exact CodeC10N3xCells.ignore rfl
    | _ =>
      simp [CodeQuoteIR.plus,h,zero] at word
      exact CodeC10N3xCells.copy (.reg x) (by simp [valueAt,bound,h,word])
        (by simp [CodeC10N3xLineage.handle,eq])
  · unfold CodeQuoteIR.plus at word
    split at word <;> first | contradiction | (cases word; exact CodeC10N3xCells.ignore rfl)

theorem immediate (found : read f p.pc = some (.literal 0x35 d k))
    (number : CodeC10Literals.scalar f k = some i)
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (exec s (.imm d i)) := by
  obtain ⟨state,ran,rfl⟩ := next found rfl edge
  simp [ordinary,number] at ran
  subst state
  exact write (v := BitVec.ofNat 64 i) (CodeC10N3xCells.ignore rfl) rfl rfl

theorem store (found : read f p.pc = some (.store i 31 (.ofNat k)))
    (frame : p.state.reg 31 = .frame (atBase r.order)) (base : s.reg 31 = b)
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (exec s (.store i 31 k)) := by
  obtain ⟨state,ran,rfl⟩ := next found rfl edge
  simp [ordinary,frame,guard,Option.bind_eq_some_iff] at ran
  obtain ⟨bound,rfl⟩ := ran
  exact CodeC10N3xCells.spill base (registers found) (CodeC10N3xCells.inside bound)

theorem reload (found : read f p.pc = some (.immediate 0x30 d x (.ofNat k)))
    (frame : p.state.reg x = .frame (atBase r.order)) (base : s.reg x = b)
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (exec s (.load d x k)) := by
  obtain ⟨state,ran,rfl⟩ := next found rfl edge
  simp [ordinary,frame,guard,Option.bind_eq_some_iff] at ran
  obtain ⟨bound,rfl⟩ := ran
  refine write (v := s.mem (ptr (s.reg x) k)) ?_ rfl rfl
  exact CodeC10N3xCells.copy (.stack k)
    (by rw [valueAt,ite_eq_left (CodeC10N3xCells.inside bound)]; rfl)
    (by rw [base]; rfl)

theorem arity (r : Request) : (sh r.order).args = r.order.count ∧
    r.args.length = r.order.count := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem parameter (found : read f p.pc = some (.immediate 0x30 d x (.ofNat k)))
    (block : p.state.reg x = .table)
    (input : s.mem (ptr (s.reg x) k) = argument r.order first (k/8))
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (exec s (.load d x k)) := by
  obtain ⟨state,ran,rfl⟩ := next found rfl edge
  simp [ordinary,block,guard,CodeQuoteIR.load,Option.bind_eq_some_iff,(arity r).1] at ran
  obtain ⟨_,⟨⟨_,lt⟩,rfl⟩,rfl⟩ := ran
  refine write (v := s.mem (ptr (s.reg x) k)) ?_ rfl rfl
  intro q hit
  have n : k/8 < r.args.length := (arity r).2.symm ▸ lt
  simp [scalar,CodeQuoteIR.Word.expr,eval,List.getElem?_eq_getElem n] at hit
  exact .inr (.inl ⟨_,lt,by rw [List.getElem?_eq_getElem n,hit],input⟩)

/-- Only a typed host read may introduce a new value through LOAD64.
Frame and argument loads are handled by the other two cases. -/
def Typed (e : Inputs) (r : Request) (decode : Word → Option Nat)
    (p : Node) (s : State) (x k : Nat) :=
  ∀ w, CodeQuoteIR.load (sh r.order) p.state (p.state.reg x) k = some w →
    ∀ q, scalar e r p w = some q → decode (s.mem (ptr (s.reg x) k)) = some q

def external : CodeQuoteIR.Word → Prop
  | .unpack .. | .asset .. | .optional .. => True
  | _ => False

theorem typed (found : read f p.pc = some (.immediate 0x30 d x (.ofNat k)))
    (outside : external (p.state.reg x)) (readable : Typed e r decode p s x k)
    (edge : Edge f (sh r.order) e sub r.args p u) :
    Sources f e r b decode first p s u (exec s (.load d x k)) := by
  obtain ⟨state,ran,rfl⟩ := next found rfl edge
  have pick : ∃ w, CodeQuoteIR.load (sh r.order) p.state (p.state.reg x) k = some w ∧
      p.state.set d w = state := by
    cases h : p.state.reg x <;> simp [h,external] at outside
    all_goals simpa [ordinary,h,guard,Option.bind_eq_some_iff] using ran
  obtain ⟨w,got,rfl⟩ := pick
  refine write (v := s.mem (ptr (s.reg x) k)) ?_ rfl rfl
  intro q hit
  refine .inr (.inr ⟨?_,readable w got q hit⟩)
  simp [produces,found]
  exact outside

def Reads (e : Inputs) (r : Request) (b : Word) (decode : Word → Option Nat)
    (first : State) (p : Node) (s : State) : Op → Prop
  | .add .. | .imm .. => True
  | .store _ base _ => base = 31 ∧ p.state.reg 31 = .frame (atBase r.order) ∧ s.reg 31 = b
  | .load _ base k =>
    (p.state.reg base = .frame (atBase r.order) ∧ s.reg base = b) ∨
    (p.state.reg base = .table ∧ s.mem (ptr (s.reg base) k) = argument r.order first (k/8)) ∨
    (external (p.state.reg base) ∧ Typed e r decode p s base k)

theorem sources (hit : simple f p.pc = some op)
    (edge : Edge f (sh r.order) e sub r.args p u) (good : Reads e r b decode first p s op) :
    Sources f e r b decode first p s u (exec s op) := by
  have ins := decoded hit
  cases op with
  | add => exact add ins edge
  | imm =>
    obtain ⟨_,lit,value⟩ := ins
    exact immediate lit value edge
  | store i x k =>
    obtain ⟨rfl,pointer,base⟩ := good
    exact store ins pointer base edge
  | load =>
    rcases good with ⟨frame,base⟩ | ⟨table,word⟩ | ⟨ext,typedRead⟩
    · exact reload ins frame base edge
    · exact parameter ins table word edge
    · exact typed ins ext typedRead edge

end SoraSwap.CodeC10N3xOrdinary
