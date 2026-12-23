/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xRuntime

/-!
Bounded byte execution of the compiled mint and burn quote calls. Only
the initial image, opaque services and their interpretation are inputs.
The scan supplies the fuel bound along both arms of each branch.
-/
namespace SoraSwap.CodeC10N3xReplay
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeC10Memory (Word State Image Models lift)
open CodeC10N3xRuntime (Host Faithful tick action decoding)
open CodeC10N3xABI (body)
open CodeC10N3xSites (scan)
open CodeC10N3xChecks (Certified)
open CodeC10N3xBody (frame)
open CodeC10N3xEntry (arrived)
open CodeC10N3xDynamic (start sh inputs Complete)
open CodeC10N3xAmounts (inputsReady writesBegin)
open CodeC10N3xHandoff (Start supplied frontBytes backBytes Body Transfer Locals)
open CodeC10N3xStack (enter)
open CodeC10N3xTable (copied)
open CodeC10N3xPath (Walk Node Edge)
open CodeC10N3xLineage (Agrees Replay synchronized)
open CodeC10N3xCompute (step calculate run)
open CodeQuoteEval (Inputs Call Table Scales)
open CodeQuotePlan (Request)
open CodeQuoteCalls (Order)
open CodeQuoteBinding (ticket)
open CodeC10N3xPlan (Attempt applyPlan)
open N3xExecution.Projection (Config Book Plan)

def drive (h : Host) (f : File) (o : Order) : Nat → Nat → Image → Option Image
  | 0,_,_ => none
  | fuel+1,i,z =>
    if i = writesBegin o then some z else do
      let (j,y) ← tick h f i z
      drive h f o fuel j y

def quote (h : Host) (f : File) (o : Order) (origin : Word) (first : Image) := do
  let z ← frontBytes f o origin first
  let last ← drive h f o 500 (inputsReady o) z
  backBytes f o origin last

inductive Prefix (h : Host) (f : File) (o : Order) (origin : Word) (first : Image) :
    Nat → Nat → Image → Prop
  | opening {z : Image} : frontBytes f o origin first = some z →
      Prefix h f o origin first 500 (inputsReady o) z
  | more {fuel i j : Nat} {z y : Image} : Prefix h f o origin first (fuel+1) i z →
      i ≠ writesBegin o → tick h f i z = some (j,y) → Prefix h f o origin first fuel j y

variable {h : Host} {x : Loaded} {f : File} {o : Order} {e : Inputs} {sub : Call}
  {r : Request} {b origin : Word} {decode : Word → Option Nat} {tab : Table}
  {p u : Node} {s : State} {first z : Image} {fuel i : Nat}

theorem residual (path : Prefix h f o origin first fuel i z) :
    quote h f o origin first = (drive h f o fuel i z).bind (backBytes f o origin) := by
  induction path with
  | opening ready => simp only [quote,ready,Option.bind_eq_bind,Option.bind_some]
  | more prior ne go ih =>
    rw [ih,drive,ite_eq_right ne,go]
    rfl

def Consistent (h : Host) (f : File) (e : Inputs) (r : Request) (sub : Call)
    (b origin : Word) (decode : Word → Option Nat) (first : Image) (tab : Table) :=
  ∀ p u s z fuel, Walk f (sh r.order) e sub r.args (arrived r.order tab) p →
    Edge f (sh r.order) e sub r.args p u → Prefix h f r.order origin first fuel p.pc z →
    Models s z → frame r.order b s → Agrees e r b decode p s →
    Faithful h f e r sub b decode p u s z

structure AtNode (h : Host) (f : File) (e : Inputs) (r : Request) (sub : Call)
    (b origin : Word) (decode : Word → Option Nat) (first : Image) (tab : Table)
    (p : Node) (s : State) (z : Image) (fuel : Nat) : Prop where
  prefixRun : Prefix h f r.order origin first fuel p.pc z
  checked : scan f r.order fuel p.pc p.state = true
  lineage : Replay f e r sub b origin decode (lift first) tab p s
  image : Models s z
  active : frame r.order b s
  schedule : CodeC10N3xCondition.Visited f r.order p
  tracked : CodeC10N3xCondition.Tracked e r p s
  zone : body r.order p.pc = true ∨ p.pc = writesBegin r.order

theorem opening (ok : Certified x) (entry : Start r.order b (lift first)) :
    ∃ s z fuel, AtNode h x.file e r sub b origin decode first tab (arrived r.order tab) s z fuel := by
  obtain ⟨z,front,model,_⟩ := CodeC10N3xHandoff.argumentsIn (ok.abi _) entry origin
  refine ⟨enter r.order origin (lift first),z,500,?_,?_,?_,model,?_,CodeC10N3xCondition.begin (ok.branches _) _,
    CodeC10N3xCondition.initial _ _ _ _,?_⟩
  · rw [CodeC10N3xEntry.first]
    exact .opening front
  · simp only [arrived,CodeC10N3xEntry.node,(CodeC10N3xEntry.shape r.order).1]
    exact ok.checked r.order
  · exact CodeC10N3xEntry.replay (ok.abi _) ok.ready.prices.bodies entry.stack
  · exact (CodeC10N3xStack.enterFrame entry.stack entry.valid entry.aligned entry.fits).1
  · rw [CodeC10N3xEntry.first]
    left
    cases r.order <;> decide +kernel

theorem progress (ok : Certified x) (given : supplied r first decode)
    (host : Consistent h x.file e r sub b origin decode first tab)
    (path : Walk x.file (sh r.order) e sub r.args (arrived r.order tab) p)
    (edge : Edge x.file (sh r.order) e sub r.args p u)
    (here : AtNode h x.file e r sub b origin decode first tab p s z fuel) :
    ∃ t y n, AtNode h x.file e r sub b origin decode first tab u t y n := by
  cases fuel with
  | zero => exact False.elim (Bool.false_ne_true here.checked)
  | succ n =>
    have prior := (synchronized given here.lineage).2.1
    have env := host _ _ _ _ _ path edge here.prefixRun here.image here.active prior
    obtain ⟨ev,t,y,selected,moved⟩ := action (first := lift first) edge ⟨_,here.checked⟩ here.active
      here.schedule here.tracked prior env
    obtain ⟨schedule,tracked⟩ := CodeC10N3xCondition.advance here.schedule here.tracked env.words
      prior edge moved here.image here.active.2.1
    have actual : tick h x.file p.pc z = some (u.pc,y) := by
      rw [tick,selected,Option.bind_some]
      exact CodeC10N3xMachine.advanceStep edge here.image moved
    obtain ⟨effect,model,sources⟩ :=
      CodeC10N3xMachine.agrees edge here.image here.active.2.1 moved
    have ne := (decoding edge).1
    have mid := here.zone.resolve_right ne
    have next := CodeC10N3xControl.successor edge
    obtain ⟨fixed,_,targets⟩ := (ok.abi _).protections _ mid
    have dest := targets _ next
    simp only [CodeC10N3xABI.edge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at dest
    refine ⟨t,y,n,.more here.prefixRun ne actual,
      CodeC10N3xAccess.remaining here.checked edge,
      .advance here.lineage edge sources (.inr ⟨mid,next,effect⟩),model,?_,schedule,tracked,dest.1.1⟩
    exact ⟨(effect.regs 31 fixed).trans here.active.1,effect.valid,here.active.2.2⟩

theorem follow (ok : Certified x) (entry : Start r.order b (lift first))
    (given : supplied r first decode) (host : Consistent h x.file e r sub b origin decode first tab)
    (path : Walk x.file (sh r.order) e sub r.args (arrived r.order tab) p) :
    ∃ t y fuel, AtNode h x.file e r sub b origin decode first tab p t y fuel := by
  induction path with
  | nil => exact opening ok entry
  | snoc path edge ih =>
    obtain ⟨_,_,_,here⟩ := ih
    exact progress ok given host path edge here

variable {n : Nat} {c : Config n} {book : Book} {sc : Nat → Option Nat}
  {a : Attempt n} {xs : List Nat} {es : List CodeQuoteIR.Expr}

def Environment (h : Host) (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (b origin : Word) (decode : Word → Option Nat) (first : Image) :=
  Consistent h f (inputs c book sc a) a.request (run f (inputs c book sc a) (a.depth+2))
    b origin decode first a.scratch

theorem suffix (ok : Certified x)
    (prefixRun : Walk x.file (sh a.request.order) (inputs c book sc a)
      (run x.file (inputs c book sc a) (a.depth+2)) a.request.args
      (start a.request.order a.scratch) p)
    (success : calculate x.file c a.ctx book sc a.scratch a.depth a.request = some xs) :
    ∃ last terms, Walk x.file (sh a.request.order) (inputs c book sc a)
      (run x.file (inputs c book sc a) (a.depth+2)) a.request.args p last ∧
      step x.file (sh a.request.order) last.pc last.state = some (.stop (.done terms)) := by
  rw [CodeC10N3xDynamic.arithmetic ok.ready.prices.bodies] at success
  obtain ⟨fuel,q,found,eq⟩ := prefixRun.residual
    (CodeC10N3xDynamic.retrieved ok.ready.prices.bodies a.request.order)
  obtain ⟨last,terms,path,stop,_⟩ := CodeC10N3xPath.forward found (eq.symm.trans success)
  exact ⟨last,terms,path,stop⟩

theorem finish (ok : Certified x) (entry : Start a.request.order b (lift first))
    (given : supplied a.request first decode)
    (here : AtNode h x.file (inputs c book sc a) a.request
      (run x.file (inputs c book sc a) (a.depth+2)) b origin decode first a.scratch p s z fuel)
    (stop : step x.file (sh a.request.order) p.pc p.state = some (.stop (.done es))) :
    ∃ u v, quote h x.file a.request.order origin first = some (u,v) ∧
      Transfer a.request.order b origin (lift first) s (lift u) (lift v) ∧
      Locals a.request.order s decode
        (calculate x.file c a.ctx book sc a.scratch a.depth a.request) := by
  obtain ⟨path,agree,whereAt⟩ := synchronized given here.lineage
  have done : Complete x.file c book sc a p es := ⟨path,stop⟩
  have exit := (CodeC10N3xDynamic.ending stop).1
  have endRun := residual here.prefixRun
  rw [exit] at whereAt endRun
  have later : inputsReady a.request.order ≤ writesBegin a.request.order := by
    cases a.request.order <;> decide +kernel
  have body := whereAt.resolve_left (fun h => (Nat.not_lt_of_ge later) h.2)
  obtain ⟨u,v,back,transfer⟩ := CodeC10N3xHandoff.bytesFrom (ok.abi _) entry body here.image
  refine ⟨u,v,?_,transfer,CodeC10N3xLineage.locals ok.abiProof agree done here.active.1⟩
  cases fuel with
  | zero => exact False.elim (Bool.false_ne_true here.checked)
  | succ fuel => simp [endRun,drive,back]

structure Setup (h : Host) (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (b origin : Word) (decode : Word → Option Nat) (first : Image) : Prop where
  entry : Start a.request.order b (lift first)
  args : supplied a.request first decode
  host : Environment h f c book sc a b origin decode first

theorem executes (ok : Certified x)
    (ready : Setup h x.file c book sc a b origin decode first)
    (success : calculate x.file c a.ctx book sc a.scratch a.depth a.request = some xs) :
    ∃ s u v, quote h x.file a.request.order origin first = some (u,v) ∧
      Transfer a.request.order b origin (lift first) s (lift u) (lift v) ∧
      ∀ k < a.request.order.size, decode (copied a.request.order (lift v) k) = xs[k]? := by
  have opener := CodeC10N3xEntry.replay (e := inputs c book sc a) (r := a.request)
    (sub := run x.file (inputs c book sc a) (a.depth+2))
    (origin := origin) (decode := decode) (tab := a.scratch)
    (ok.abi _) ok.ready.prices.bodies ready.entry.stack
  obtain ⟨_,_,path,stop⟩ := suffix ok (synchronized ready.args opener).1 success
  obtain ⟨s,z,fuel,here⟩ := follow ok ready.entry ready.args ready.host path
  obtain ⟨u,v,actual,transfer,locals⟩ := finish ok ready.entry ready.args here stop
  rw [success] at locals
  exact ⟨s,u,v,actual,transfer,fun k lt => (congrArg decode (transfer.cells k lt).2.2).trans
    (locals k lt)⟩

variable {l m : Ledger.State n} {plan : Plan n}

theorem committed (ok : Certified x) (precision : Scales c sc)
    (ready : Setup h x.file c book sc a b origin decode first)
    (ran : applyPlan x.file c sc book l a = some (plan,m)) :
    Ledger.run a.ctx.auth l plan.ops = some m ∧
    ∃ s u v, quote h x.file a.request.order origin first = some (u,v) ∧
      Transfer a.request.order b origin (lift first) s (lift u) (lift v) ∧
      ∀ k < a.request.order.size,
        decode (copied a.request.order (lift v) k) = (ticket c book a.request)[k]? := by
  rw [CodeC10N3xPlan.execution ok.ready.prices.bodies precision] at ran
  obtain ⟨prep,posted⟩ := N3xExecution.executed.mp ran
  refine ⟨posted,executes ok ready ?_⟩
  rw [CodeC10N3xCompute.agreement ok.ready.prices.bodies precision]
  exact (CodeC10N3xAmounts.accepted prep).1

end SoraSwap.CodeC10N3xReplay
