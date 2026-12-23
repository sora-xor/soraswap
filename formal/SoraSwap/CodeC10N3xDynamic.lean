/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xHandoff
import SoraSwap.CodeC10N3xPath

/-!
Successful evaluation of the extracted C10 quote visits a path through
the original instruction addresses and ends at the precise result locals.
The reverse implication also rules out a completed path on rejection.
-/
namespace SoraSwap.CodeC10N3xDynamic
open CodeQuoteIR
open CodeQuoteCalls (Order)
open CodeQuotePlan (Request)
open CodeQuoteEval (Inputs Table eval execute context Scales)
open CodeC10Image (File)
open CodeC10N3xAmounts (target writesBegin response)
open CodeC10N3xCompute (window roots calls step localExpr extract run trace Verified)
open CodeQuoteMachine (Step)
open CodeQuoteTable (program)
open N3xExecution.Projection (Config Book Context)

def sh : Order → Shape
  | .burn => ⟨2821,160,1,6⟩
  | .mint => ⟨2038,208,3,4⟩

theorem selected (o : Order) :
    roots.lookup (target o) = some (sh o).root ∧
    (target o,(sh o).root) ∈ roots ∧
    shape (sh o).root = some (sh o) ∧ window (sh o) = some o := by
  cases o <;> exact ⟨rfl,by decide +kernel,rfl,rfl⟩

variable {f : File} {o : Order} {s : State} {i : Nat} {es : List Expr}
  {n : Nat} {c : Config n} {sc : Nat → Option Nat}

theorem retrieved (ok : Verified f) (o : Order) :
    trace f (sh o) 500 (target o) initial = some (program (sh o).root) := by
  obtain ⟨label,mem,layout,_⟩ := selected o
  have good := ok.programs _ mem
  simp [extract,label,layout,guard,Option.bind_eq_some_iff] at good
  exact good.2

theorem arithmetic (ok : Verified f) (r : Request) (d : Nat)
    (c : Config n) (ctx : Context n) (book : Book) (t : Table) (sc : Nat → Option Nat) :
    let e := context c ctx book sc t
    CodeC10N3xCompute.calculate f c ctx book sc t d r =
      execute e (run f e (d+2)) r.args (program (sh r.order).root) t := by
  have arity : CodeC10N3xCompute.arity (sh r.order).root = some r.args.length := by
    cases r <;> rfl
  simp only [CodeC10N3xCompute.calculate,(selected r.order).1]
  exact CodeC10N3xCompute.unfoldRun ok _ arity rfl

private theorem branch {ins : CodeC10Word.Inst} {dst : Nat} :
    CodeC10N3xCompute.branch ins i dst s ≠ some (.stop (.done es)) := by
  unfold CodeC10N3xCompute.branch
  repeat' first | split | simp [guard,Option.bind_eq_some_iff]

private theorem invoke {a b : Nat} :
    CodeQuoteMachine.call (sh o) s a b ≠ some (.stop (.done es)) := by
  simp [CodeQuoteMachine.call,Option.bind_eq_some_iff]
  intros
  repeat' first | split | simp [guard,Option.bind_eq_some_iff]

theorem ending (atEnd : step f (sh o) i s = some (.stop (.done es))) :
    i = writesBegin o ∧ (List.range o.size).mapM (localExpr (sh o) s o) = some es := by
  simp only [step,(selected o).2.2.2] at atEnd
  simp [guard,Option.bind_eq_some_iff] at atEnd
  have hit := atEnd.2
  split at hit
  · simp [Option.bind_eq_some_iff] at hit
    exact ⟨by assumption,hit.2⟩
  · obtain ⟨ins,_,whereAt⟩ := Option.bind_eq_some_iff.mp hit
    split at whereAt <;> simp [Option.bind_eq_some_iff,invoke,branch] at whereAt

theorem mapped {xs : List Nat} {read : Nat → Option Expr} (hit : xs.mapM read = some es)
    {k a : Nat} (atK : xs[k]? = some a) :
    ∃ term, es[k]? = some term ∧ read a = some term := by
  induction xs generalizing es k with
  | nil => simp at atK
  | cons head rest ih =>
    simp [Option.bind_eq_some_iff] at hit
    obtain ⟨e,one,tail,two,rfl⟩ := hit
    cases k with
    | zero =>
      simp at atK
      exact ⟨e,rfl,atK ▸ one⟩
    | succ k => exact ih two atK

theorem endpoint (atEnd : step f (sh o) i s = some (.stop (.done es))) {k : Nat}
    (lt : k < o.size) :
    ∃ term, es[k]? = some term ∧ localExpr (sh o) s o k = some term := by
  exact mapped (ending atEnd).2 (by simp [lt] :
    (List.range o.size)[k]? = some k)

open CodeC10N3xPath (Node Walk forward converse)
open CodeC10N3xPlan (Attempt)

def inputs (c : Config n) (book : Book) (sc : Nat → Option Nat) (a : Attempt n) :=
  context c a.ctx book sc a.scratch

def start (o : Order) (t : Table) : Node :=
  ⟨target o,initial,t⟩

structure Complete (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (last : Node) (es : List Expr) : Prop where
  path : Walk f (sh a.request.order) (inputs c book sc a)
    (run f (inputs c book sc a) (a.depth+2)) a.request.args (start a.request.order a.scratch) last
  stop : step f (sh a.request.order) last.pc last.state = some (.stop (.done es))

variable {book : Book} {a : Attempt n} {last : Node} {xs : List Nat}

def values (e : Inputs) (args : List Nat) (last : Node) (es : List Expr) :=
  es.map (eval e args last.table)

theorem calculated (ok : Verified f) (finished : Complete f c book sc a last es) :
    CodeC10N3xCompute.calculate f c a.ctx book sc a.scratch a.depth a.request =
      some (values (inputs c book sc a) a.request.args last es) := by
  rw [arithmetic ok]
  exact converse (retrieved ok _) finished.path finished.stop

theorem paths (ok : Verified f) (precision : Scales c sc) :
    response c a.ctx book (target a.request.order) a.request.args = some xs ↔
      ∃ last es, Complete f c book sc a last es ∧ last.pc = writesBegin a.request.order ∧
        values (inputs c book sc a) a.request.args last es = xs := by
  rw [← CodeC10N3xCompute.agreement ok precision a.ctx book a.scratch a.depth a.request]
  constructor
  · rw [arithmetic ok]
    intro accepted
    obtain ⟨last,es,path,stop,out⟩ := forward (retrieved ok _) accepted
    exact ⟨last,es,⟨path,stop⟩,(ending stop).1,out⟩
  · rintro ⟨last,es,done,_,rfl⟩
    exact calculated ok done

theorem rejected (ok : Verified f) (precision : Scales c sc) :
    response c a.ctx book (target a.request.order) a.request.args = none ↔
      ¬ ∃ last es, Complete f c book sc a last es := by
  constructor
  · rintro reject ⟨last,es,done⟩
    have eq := calculated ok done
    rw [CodeC10N3xCompute.agreement ok precision,reject] at eq
    contradiction
  · intro no
    cases hit : response c a.ctx book (target a.request.order) a.request.args with
    | none => rfl
    | some xs =>
      obtain ⟨last,es,done,_⟩ := (paths (a := a) ok precision).mp hit
      exact (no ⟨last,es,done⟩).elim

end SoraSwap.CodeC10N3xDynamic
