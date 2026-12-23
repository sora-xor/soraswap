/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xOrdinary

/-!
Start the instruction replay at the helper entry and reach the first
arithmetic instruction. The verified prologue supplies every symbolic
step, the frame addresses and the argument handles.
-/
namespace SoraSwap.CodeC10N3xEntry
open CodeC10Image (File text)
open CodeC10Memory (Word State ptr setReg exec run)
open CodeC10N3xABI (Op Checked simple prologue setup read)
open CodeC10N3xAmounts (target inputsReady writesBegin frameSize)
open CodeC10N3xCompute (ordinary step trace)
open CodeC10N3xDynamic (sh start selected)
open CodeC10N3xLineage (Replay before)
open CodeC10N3xCells (atBase)
open CodeC10N3xPath (Node Edge)
open CodeC10N3xStack (argument enter caller link)
open CodeC10N3xOrdinary (Reads)
open CodeQuoteIR (initial)
open CodeQuoteCalls (Order)
open CodeQuoteEval (Inputs Call Table)
open CodeQuotePlan (Request)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {f : File} {o : Order} {k d i j : Nat} {s : State} {origin b : Word}
  {op : Op} {e : Inputs} {r : Request} {sub : Call} {tab : Table} {decode : Word → Option Nat}

/-- No scalar literal references occur in these two prologues. -/
def symbolic (o : Order) (s : CodeQuoteIR.State) (op : Op) :=
  match op with
  | .add d x n => ordinary ⟨"",0,0,0⟩ (sh o) s (.immediate 0x20 d x n)
  | .store v x k => ordinary ⟨"",0,0,0⟩ (sh o) s (.store v x (.ofNat k))
  | .load d x k => ordinary ⟨"",0,0,0⟩ (sh o) s (.immediate 0x30 d x (.ofNat k))
  | .imm .. => none

def stage (o : Order) (k : Nat) :=
  ((prologue o).take k).foldl (fun p ins => (symbolic o p ins).getD p) initial

def node (o : Order) (tab : Table) (k : Nat) : Node := ⟨target o+k,stage o k,tab⟩

def pattern (o : Order) (k : Nat) : Op → Bool
  | .add .. => true
  | .store _ x _ => decide (x = 31 ∧ 0 < k ∧ k ≤ 12 ∧
      (stage o k).reg 31 = .frame (atBase o))
  | .load _ x a => decide (x = 27 ∧ (stage o k).reg 27 = .table ∧
      ((k = 14 ∧ a = 0) ∨ ((sh o).root = 2038 ∧ ((k = 15 ∧ a = 8) ∨ (k = 16 ∧ a = 16)))))
  | .imm .. => false

theorem shape (o : Order) :
    target o + (prologue o).length = inputsReady o ∧ inputsReady o < writesBegin o ∧
    ((List.range (prologue o).length).all fun k => ((prologue o)[k]?).any (pattern o k)) = true ∧
    (stage o (prologue o).length).reg 31 = .frame (atBase o) := by
  cases o <;> decide +kernel

theorem mapped {ks : List Nat} {ops : List Op}
    (ok : ks.mapM (simple f) = some ops) (here : ks[k]? = some i)
    (there : ops[k]? = some op) : simple f i = some op := by
  induction ks generalizing ops k with
  | nil => simp at here
  | cons head tail ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨a,one,rest,two,rfl⟩ := ok
    cases k with
    | zero =>
      simp at here there
      subst head a
      exact one
    | succ k => exact ih two here there

theorem fetch (ok : Checked f o) (pos : (prologue o)[k]? = some op) :
    simple f (target o+k) = some op ∧ pattern o k op = true := by
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  obtain ⟨size,_,shape,_⟩ := shape o
  have checked := List.all_eq_true.mp shape k (List.mem_range.mpr lt)
  constructor
  · exact mapped ok.blocks.2.2.1 (by simp [show k < inputsReady o - target o by omega]) pos
  · simpa [pos] using checked

theorem cut (pos : (prologue o)[k]? = some op) :
    (prologue o).take (k+1) = (prologue o).take k ++ [op] := by
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp pos
  rw [List.take_succ_eq_append_getElem len,eq]

theorem advance (pos : (prologue o)[k]? = some op) :
    before o origin s (target o+(k+1)) = exec (before o origin s (target o+k)) op := by
  simp [before,cut pos,run]

theorem symbolicStep (pos : (prologue o)[k]? = some op) :
    stage o (k+1) = (symbolic o (stage o k) op).getD (stage o k) := by
  simp [stage,cut pos]

theorem allocated (base : s.reg 31 = caller o b) (lo : 0 < k) (hi : k ≤ 12) :
    (before o origin s (target o+k)).reg 31 = b := by
  cases k with
  | zero => contradiction
  | succ j =>
    have stores : ∀ l < 12, (match (prologue o)[l+1]? with
        | some (.store ..) => true | _ => false) = true := by cases o <;> decide +kernel
    clear lo
    induction j with
    | zero =>
      unfold caller at base
      cases o <;> simp +ground [before,prologue,run,setup,exec,setReg,base,ptr,frameSize,
        CodeC10Authority.frame,target,BitVec.add_assoc]
    | succ j ih =>
      have saved := stores j (by omega)
      split at saved <;> try contradiction
      rename_i _ _ _ hit
      rw [advance hit]
      exact ih (by omega)

theorem input (base : s.reg 31 = caller o b)
    (loc : (k = 14 ∧ d = 0) ∨ (sh o).root = 2038 ∧
      ((k = 15 ∧ d = 8) ∨ (k = 16 ∧ d = 16))) :
    let t := before o origin s (target o+k)
    t.mem (ptr (t.reg 27) d) = argument o s (d / 8) := by
  unfold caller at base
  cases o <;> rcases loc with ⟨rfl,rfl⟩|⟨eq,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals first | contradiction | simp +ground [before,argument,setup,prologue,CodeC10N3xABI.save,
    CodeC10N3xABI.regs,run,exec,setReg,CodeC10Memory.put,base,ptr,frameSize,target,
    CodeC10Authority.frame,CodeC10N3xABI.saved,BitVec.add_assoc,BitVec.add_right_inj]

theorem reads (base : s.reg 31 = caller r.order b) (checked : pattern r.order k op = true) :
    Reads e r b decode s (node r.order tab k) (before r.order origin s (target r.order+k)) op := by
  cases op with
  | imm => contradiction
  | add => trivial
  | store _ x _ =>
    simp only [pattern,decide_eq_true_eq] at checked
    exact ⟨checked.1,checked.2.2.2,allocated base checked.2.1 checked.2.2.1⟩
  | load _ x _ =>
    simp only [pattern,decide_eq_true_eq] at checked
    obtain ⟨rfl,table,loc⟩ := checked
    exact .inr (.inl ⟨table,input base loc⟩)

theorem alignedStep (pos : (prologue o)[k]? = some op) (ok : Checked f o)
    {program : CodeQuoteIR.Program} {fuel : Nat}
    (found : trace f (sh o) fuel (target o+k) (stage o k) = some program) :
    step f (sh o) (target o+k) (stage o k) =
      some (.next (target o+(k+1)) (stage o (k+1))) := by
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  have size := (shape o).1
  have bound := (shape o).2.1
  have early : target o+k ≠ writesBegin o := by omega
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [trace] at found
    obtain ⟨a,eq,_⟩ := Option.bind_eq_some_iff.mp found
    rw [eq,symbolicStep pos]
    obtain ⟨code,shape⟩ := fetch ok pos
    have ins := CodeC10N3xEffects.decoded code
    cases op with
    | imm => contradiction
    | add | store | load =>
      simp only [CodeC10N3xEffects.Decoded,CodeC10N3xABI.read] at ins
      simp [step,guard,(selected o).2.2.2,early,ins,CodeC10Control.project,
        Option.bind_eq_some_iff] at eq
      obtain ⟨_,st,ran,rfl⟩ := eq
      simp only [Nat.add_assoc,Option.some.injEq,CodeQuoteMachine.Step.next.injEq,true_and]
      symm
      exact congrArg (fun q => q.getD (stage o k)) ran


def atStep (o : Order) (origin : Word) (s : State) (k : Nat) :=
  before o origin s (target o+k)

theorem prefixSteps (ok : Checked f r.order) (code : CodeC10N3xCompute.Verified f)
    (base : s.reg 31 = caller r.order b) (le : k ≤ (prologue r.order).length) :
    Replay f e r sub b origin decode s tab (node r.order tab k) (atStep r.order origin s k) ∧
    ∃ fuel q, trace f (sh r.order) fuel (target r.order+k) (stage r.order k) = some q := by
  induction k with
  | zero => exact ⟨.entry,500,_,CodeC10N3xDynamic.retrieved code r.order⟩
  | succ k ih =>
    obtain ⟨prev,fuel,program,found⟩ := ih (by omega)
    have lt : k < (prologue r.order).length := by omega
    have pos := List.getElem?_eq_getElem lt
    have raw := alignedStep pos ok found
    have edge : Edge f (sh r.order) e sub r.args (node r.order tab k) (node r.order tab (k+1)) :=
      .next raw
    obtain ⟨next,later,_⟩ := edge.residual found
    refine ⟨.advance prev edge ?_ (.inl ⟨?_,rfl,rfl⟩),_,_,later⟩
    · obtain ⟨ins,checked⟩ := fetch ok pos
      unfold atStep
      rw [advance pos]
      exact CodeC10N3xOrdinary.sources (p := node r.order tab k) ins edge (reads base checked)
    · have size := (shape r.order).1
      simp only [CodeC10N3xLineage.entryPC,node]
      omega

def arrived (o : Order) (tab : Table) :=
  node o tab (prologue o).length

theorem replay (ok : Checked f r.order) (code : CodeC10N3xCompute.Verified f)
    (base : s.reg 31 = caller r.order b) :
    Replay f e r sub b origin decode s tab (arrived r.order tab) (enter r.order origin s) := by
  have same : atStep r.order origin s (prologue r.order).length = enter r.order origin s :=
    (congrArg (before r.order origin s) (shape r.order).1).trans (CodeC10N3xLineage.ready r.order)
  exact Eq.mp (congrArg (Replay f e r sub b origin decode s tab (arrived r.order tab)) same)
    (prefixSteps (e := e) (sub := sub) (origin := origin) (decode := decode)
      (tab := tab) (r := r) ok code base (Nat.le_refl _)).1

theorem first (o : Order) (tab : Table) : (arrived o tab).pc = inputsReady o := by
  exact (shape o).1

end SoraSwap.CodeC10N3xEntry
