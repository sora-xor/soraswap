/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xDynamic

/-!
Track a quantity at each register and frame offset through the quote.
A word can be retained, copied from any earlier location in the same
step, loaded from the argument block or supplied at a producing
instruction. Only producers need a numeric interpretation. A frame
load, register move, spill or ordinary store cannot invent a value.
-/
namespace SoraSwap.CodeC10N3xLineage
open CodeQuoteCalls (Order)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs eval Call)
open CodeC10Image (File text)
open CodeC10Memory (State Word ptr Image lift)
open CodeC10N3xABI (read call prologue setup body Certified)
open CodeC10N3xAmounts (target inputsReady writesBegin)
open CodeC10N3xStack (link argument enter)
open CodeC10N3xTable (localWord)
open CodeC10N3xDynamic (sh start inputs values Complete)
open CodeC10N3xPath (Node Edge Walk)
open CodeC10N3xBody (Run Effect Output)
open CodeC10N3xHandoff (Locals Start Body supplied Invocation)
open N3xExecution.Projection (Config Book)
open CodeC10N3xPlan (Attempt applyPlan)
open CodeC10Policy (Loaded)

inductive Cell where
  | reg (r : Nat)
  | stack (offset : Nat)

def slotOK (o : Order) (k : Nat) := k % 8 = 0 ∧ k + 8 ≤ (sh o).bytes

instance (o : Order) (k : Nat) : Decidable (slotOK o k) := by
  unfold slotOK
  infer_instance

def valueAt (o : Order) (p : Node) : Cell → CodeQuoteIR.Word
  | .reg r => if r < 32 then p.state.reg r else .unknown
  | .stack k => if slotOK o k then
      CodeQuoteIR.get p.state.stack (CodeQuoteIR.top - (sh o).bytes + k)
    else .unknown

def handle (b : Word) (s : State) : Cell → Word
  | .reg r => s.reg r
  | .stack k => s.mem (ptr b k)

def quantity (e : Inputs) (r : Request) (p : Node) (loc : Cell) :=
  (valueAt r.order p loc).expr.map (eval e r.args p.table)

def Agrees (e : Inputs) (r : Request) (b : Word) (decode : Word → Option Nat)
    (p : Node) (s : State) :=
  ∀ loc q, quantity e r p loc = some q → decode (handle b s loc) = some q

/-- Only an actual producer may introduce a new decoded value. A load of
a parameter or a frame word has to reuse an existing handle. -/
def produces (f : File) (b : Word) (p : Node) (s : State) : Cell → Prop
  | .reg r => match read f p.pc with
    | some (.syscall _) => r = 10
    | some (.literal 0x34 dest _) => r = dest
    | some (.immediate 0x30 dest base _) =>
      r = dest ∧ match p.state.reg base with
        | .unpack .. | .asset .. | .optional .. => True
        | _ => False
    | _ => False
  | .stack k => call f p.pc = true ∧ Output s (ptr b k)

/-- Local simulation obligation on each edge. It mentions neither a
finished computation nor any of the result slots or quoted amounts. -/
def Sources (f : File) (e : Inputs) (r : Request) (b : Word) (decode : Word → Option Nat)
    (first : State) (p : Node) (s : State) (p' : Node) (s' : State) :=
  ∀ dst q, quantity e r p' dst = some q →
    (∃ src, quantity e r p src = some q ∧ handle b s' dst = handle b s src) ∨
    (∃ k < r.order.count, r.args[k]? = some q ∧ handle b s' dst = argument r.order first k) ∨
    (produces f b p s dst ∧ decode (handle b s' dst) = some q)

variable {e : Inputs} {r : Request} {b origin : Word} {decode : Word → Option Nat}
  {f : File} {s t first : State} {p u : Node} {z : Image} {o : Order} {sub : Call}

theorem initial (e : Inputs) (r : Request) (b : Word) (decode : Word → Option Nat)
    (t : CodeQuoteEval.Table) (s : State) :
    Agrees e r b decode (start r.order t) s := by
  intro loc q hit
  cases loc with
  | stack => simp [quantity,start,valueAt,CodeQuoteIR.get,CodeQuoteIR.initial,CodeQuoteIR.Word.expr] at hit
  | reg i =>
    have empty : ∀ i < 32, (CodeQuoteIR.initial.reg i).expr = none := by decide +kernel
    by_cases h : i < 32
    · simp [quantity,start,valueAt,h,empty i h] at hit
    · simp [quantity,start,valueAt,h,CodeQuoteIR.Word.expr] at hit

theorem param (given : supplied r z decode) {k : Nat} (lt : k < r.order.count) :
    r.args[k]? = decode (argument r.order (lift z) k) := by
  have element : ∀ {xs : List Word} {ys : List Nat} {j : Nat} {a : Word},
      xs.mapM decode = some ys → xs[j]? = some a → ys[j]? = decode a := by
    intro xs ys j a ok hit
    induction xs generalizing j ys with
    | nil => simp at hit
    | cons head rest ih =>
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨v,one,tail,two,rfl⟩ := ok
      cases j with
      | zero =>
        simp at hit
        rw [← hit,one]
        rfl
      | succ j => exact ih (ys := tail) (j := j) two hit
  exact element given (by simp [lt] :
    ((List.range r.order.count).map (argument r.order (lift z)))[k]? =
      some (argument r.order (lift z) k))

theorem inherited (given : supplied r z decode)
    (prior : Agrees e r b decode p s)
    (edge : Sources f e r b decode (lift z) p s u t) : Agrees e r b decode u t := by
  intro dst q h
  rcases edge dst q h with ⟨src,eq,move⟩ | ⟨k,lt,eq,move⟩ | ⟨_,ok⟩
  · rw [move,prior src q eq]
  · rw [move,← param given lt,eq]
  · exact ok

def before (o : Order) (origin : Word) (first : State) (pc : Nat) :=
  let caller := CodeC10Memory.run first (setup o)
  let jump := CodeC10Memory.setReg caller 1 (link origin o)
  CodeC10Memory.run jump ((prologue o).take (pc - target o))

def entryPC (o : Order) (pc : Nat) := target o ≤ pc ∧ pc < inputsReady o

theorem distinct {i : Nat} (front : entryPC o i) (middle : body o i = true) : False := by
  simp [body] at middle
  have bounds : 62 < target o ∧ inputsReady o ≤ CodeC10N3xAmounts.retPC o := by
    cases o <;> decide +kernel
  unfold entryPC at front
  omega

theorem ready (o : Order) : before o origin first (inputsReady o) = enter o origin first := by
  have size : inputsReady o - target o = (prologue o).length := by cases o <;> rfl
  simp only [before,size,List.take_length,enter]

/-- Pair the arithmetic steps with the physical calling convention. The
prologue is computed from the verified instruction sequence. Later
steps have the decoded control successors and returning ABI effects. -/
inductive Replay (f : File) (e : Inputs) (r : Request) (sub : Call) (b origin : Word)
    (decode : Word → Option Nat) (first : State) (table : CodeQuoteEval.Table) :
    Node → State → Prop
  | entry : Replay f e r sub b origin decode first table
      (start r.order table) (before r.order origin first (target r.order))
  | advance {p u : Node} {s t : State} :
      Replay f e r sub b origin decode first table p s →
      Edge f (sh r.order) e sub r.args p u →
      Sources f e r b decode first p s u t →
      ((entryPC r.order p.pc ∧ u.pc = p.pc+1 ∧ t = before r.order origin first u.pc) ∨
       (body r.order p.pc = true ∧ u.pc ∈ CodeC10Authority.next (text f) p.pc ∧
         Effect f r.order b p.pc s t)) →
      Replay f e r sub b origin decode first table u t

variable {tab : CodeQuoteEval.Table}

theorem synchronized (given : supplied r z decode)
    (path : Replay f e r sub b origin decode (lift z) tab p s) :
    Walk f (sh r.order) e sub r.args (start r.order tab) p ∧ Agrees e r b decode p s ∧
      (entryPC r.order p.pc ∨ Run f r.order b (enter r.order origin (lift z)) p.pc s) := by
  induction path with
  | entry =>
    refine ⟨.nil,initial e r b decode tab _,Or.inl ?_⟩
    simp only [entryPC,start]
    cases r.order <;> decide +kernel
  | @advance p u s t _ edge flow effects ih =>
    obtain ⟨walk,prior,pc⟩ := ih
    refine ⟨.snoc walk edge,inherited given prior flow,?_⟩
    rcases effects with ⟨⟨lo,hi⟩,next,rfl⟩ | ⟨mid,next,step⟩
    · by_cases reach : u.pc = inputsReady r.order
      · rw [reach,ready]
        exact .inr .initial
      · exact .inl ⟨by omega,by omega⟩
    · exact .inr (.more (pc.resolve_left (fun h => distinct h mid)) mid next step)

def slot : Order → Nat → Cell
  | .burn,0 => .reg 7
  | .burn,1 => .reg 5
  | .burn,2 => .reg 22
  | .burn,3 => .reg 6
  | .burn,4 => .reg 4
  | .burn,_ => .reg 20
  | .mint,0 => .reg 18
  | .mint,k => .stack (16+8*k)

theorem location {k : Nat} (lt : k < o.size) (sp : s.reg 31 = b) :
    (valueAt o p (slot o k)).expr = CodeC10N3xCompute.localExpr (sh o) p.state o k ∧
    handle b s (slot o k) = localWord o s k := by
  subst b
  cases o <;> simp only [Order.size] at lt
  · have cases' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

variable {n : Nat} {c : Config n} {book : Book} {sc : Nat → Option Nat}
  {a : Attempt n} {x : Loaded} {last : Image} {es : List CodeQuoteIR.Expr}

theorem locals (ok : Certified x) (agree : Agrees (inputs c book sc a) a.request b decode p s)
    (done : Complete x.file c book sc a p es) (sp : s.reg 31 = b) :
    Locals a.request.order s decode
      (CodeC10N3xCompute.calculate x.file c a.ctx book sc a.scratch a.depth a.request) := by
  rw [CodeC10N3xDynamic.calculated ok.ready.prices.bodies done]
  intro k lt
  obtain ⟨expr,hit,loc⟩ := CodeC10N3xDynamic.endpoint done.stop lt
  obtain ⟨word,cell⟩ := location (p := p) lt sp
  rw [← cell]
  simp only [values,Option.bind_some,List.getElem?_map,hit,Option.map_some]
  apply agree
  simp only [quantity,word,loc,Option.map_some]

structure Execution (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (decode : Word → Option Nat) (b origin : Word)
    (first last : Image) (p : Node) (es : List CodeQuoteIR.Expr) : Prop where
  entry : Start a.request.order b (lift first)
  args : supplied a.request first decode
  replay : Replay f (inputs c book sc a) a.request
    (CodeC10N3xCompute.run f (inputs c book sc a) (a.depth+2)) b origin decode (lift first)
    a.scratch p (lift last)
  stop : CodeC10N3xCompute.step f (sh a.request.order) p.pc p.state = some (.stop (.done es))

/-- Both the frame path and the interpretation of the pre-store locals
follow from the same sequence of edges and their local obligations. -/
theorem invocation (ok : Certified x)
    (trace : Execution x.file c book sc a decode b origin z last p es) :
    Invocation x.file c book sc a decode b origin z last := by
  obtain ⟨path,agree,whereAt⟩ := synchronized trace.args trace.replay
  have done : Complete x.file c book sc a p es := ⟨path,trace.stop⟩
  have exit := (CodeC10N3xDynamic.ending trace.stop).1
  rw [exit] at whereAt
  have later : inputsReady a.request.order ≤ writesBegin a.request.order := by
    cases a.request.order <;> decide +kernel
  have body := whereAt.resolve_left (fun h => (Nat.not_lt_of_ge later) h.2)
  have opening := (CodeC10N3xStack.enterFrame (origin := origin) trace.entry.stack
    trace.entry.valid trace.entry.aligned trace.entry.fits).1
  have sp := (CodeC10N3xBody.preserved (ok.abi _) opening body).1.1
  refine ⟨trace.entry,trace.args,body,?_⟩
  intro initial front args readArgs
  obtain ⟨i,found,_,actual⟩ := CodeC10N3xHandoff.argumentsIn (ok.abi _) trace.entry origin
  have same := Option.some.inj (front.symm.trans found)
  subst initial
  rw [actual,trace.args] at readArgs
  rw [← Option.some.inj readArgs]
  exact locals ok agree done sp

theorem exact (ok : Certified x) (precision : CodeQuoteEval.Scales c sc)
    (trace : Execution x.file c book sc a decode b origin z last p es)
    {l m : Ledger.State n} {plan : N3xExecution.Projection.Plan n}
    (posted : applyPlan x.file c sc book l a = some (plan,m)) :
    Ledger.run a.ctx.auth l plan.ops = some m ∧
      ∃ u v, CodeC10N3xHandoff.backBytes x.file a.request.order origin last = some (u,v) ∧
        CodeC10N3xHandoff.Transfer a.request.order b origin (lift z) (lift last) (lift u) (lift v) ∧
        ∀ k < a.request.order.size,
          decode (CodeC10N3xTable.copied a.request.order (lift v) k) =
            (CodeQuoteBinding.ticket c book a.request)[k]? :=
  CodeC10N3xHandoff.committed ok precision (invocation ok trace) posted


end SoraSwap.CodeC10N3xLineage
