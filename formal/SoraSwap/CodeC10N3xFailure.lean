/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xReplay

/-!
A rejected calculation has a first abort or unsuccessful invocation.
The reachable prefix is still executable. If nested failures propagate
through the host interface, the byte machine cannot return a table.
-/
namespace SoraSwap.CodeC10N3xFailure
open CodeC10Image (File text)
open CodeC10Control (instruction project)
open CodeC10Policy (Loaded)
open CodeC10Memory (Word Image lift)
open CodeC10N3xRuntime (Host event tick)
open CodeC10N3xReplay (Setup Prefix quote drive)
open CodeC10N3xChecks (Certified)
open CodeC10N3xDynamic (inputs sh start selected)
open CodeC10N3xAmounts (writesBegin)
open CodeC10N3xEntry (arrived)
open CodeC10N3xCompute (step trace calculate run)
open CodeC10N3xPath (Node Edge Walk merged stopCases)
open CodeQuoteIR (State Program Shape)
open CodeQuoteCalls (Order)
open CodeQuoteEval (Inputs Call Table execute eval applyResult Scales)
open CodeQuoteMachine (merge)
open CodeC10N3xPlan (Attempt)
open N3xExecution.Projection (Config Book)

def Failed (f : File) (shape : Shape) (e : Inputs) (sub : Call) (args : List Nat) (p : Node) :=
  step f shape p.pc p.state = some (.stop .abort) ∨
  ∃ dst size params post, step f shape p.pc p.state = some (.invoke dst size params post) ∧
    ¬ ∃ values, sub dst (params.map (eval e args p.table)) = some values ∧ values.length = size

variable {f : File} {shape : Shape} {o : Order} {e : Inputs} {sub : Call} {args : List Nat}
  {fuel i : Nat} {s : State} {tab : Table} {p : Node} {prog : Program}

theorem failure (found : trace f shape fuel i s = some prog)
    (reject : execute e sub args prog tab = none) :
    ∃ last, Walk f shape e sub args ⟨i,s,tab⟩ last ∧ Failed f shape e sub args last := by
  induction fuel generalizing i s prog tab with
  | zero => simp [trace] at found
  | succ fuel ih =>
    rw [trace] at found
    obtain ⟨op,h,rest⟩ := Option.bind_eq_some_iff.mp found
    cases op with
    | next j u =>
      obtain ⟨last,path,bad⟩ := ih rest reject
      exact ⟨last,Walk.prepend (.next h) path,bad⟩
    | stop q =>
      change some q = some prog at rest
      cases rest
      rcases stopCases h with rfl | ⟨es,rfl⟩
      · exact ⟨_,.nil,.inl h⟩
      contradiction
    | fork test j k u =>
      obtain ⟨yes,ha,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨no,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
      change some (merge test yes no) = some prog at rest
      rw [← Option.some.inj rest,merged] at reject
      have edge := Edge.branch (e := e) (call := sub) (args := args) (t := tab) h
      split at reject <;> rename_i cond
      · rw [ite_eq_left cond] at edge
        obtain ⟨last,path,bad⟩ := ih ha reject
        exact ⟨last,Walk.prepend edge path,bad⟩
      · rw [ite_eq_right cond] at edge
        obtain ⟨last,path,bad⟩ := ih hb reject
        exact ⟨last,Walk.prepend edge path,bad⟩
    | invoke dst size params u =>
      obtain ⟨site,atSite,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨next,more,rest⟩ := Option.bind_eq_some_iff.mp rest
      change some (.invoke site dst size params next : Program) = some prog at rest
      by_cases ok : ∃ vs, sub dst (params.map (eval e args tab)) = some vs ∧ vs.length = size
      · obtain ⟨vs,call,width⟩ := ok
        simp only [← Option.some.inj rest,execute,call,applyResult,ite_eq_left width] at reject
        obtain ⟨last,path,bad⟩ := ih more reject
        exact ⟨last,Walk.prepend (.invoke h atSite call width) path,bad⟩
      · exact ⟨_,.nil,.inr ⟨_,_,_,_,h,ok⟩⟩

theorem dispatch (bad : Failed f (sh o) e sub args p) :
    p.pc ≠ writesBegin o ∧ (instruction (text f) p.pc = .host 4 ∨
      (∃ j, instruction (text f) p.pc = .call j)) := by
  rcases bad with hit|⟨dst,size,params,post,hit,_⟩
  all_goals
    simp [step,(selected o).2.2.2,guard,Option.bind_eq_some_iff] at hit
    have go := hit.2
    split at go
    · simp [Option.bind_eq_some_iff] at go
    refine ⟨by assumption,?_⟩
    obtain ⟨ins,word,body⟩ := Option.bind_eq_some_iff.mp go
    rw [instruction,CodeC10Control.control,word]
    change project p.pc ins = .host 4 ∨ ∃ j, project p.pc ins = .call j
    split at body <;> first | contradiction | skip
    all_goals
      rename_i flow
      rw [flow]
      first
      | exact Or.inl rfl
      | exact Or.inr ⟨_,rfl⟩
      | try simp only [CodeC10N3xCompute.branch,Option.bind_eq_bind,Option.pure_def] at body
        repeat' first
          | rw [Option.bind_eq_some_iff] at body; obtain ⟨_,_,body⟩ := body
          | cases Option.some.inj body
          | split at body
          | contradiction

variable {n : Nat} {c : Config n} {book : Book} {sc : Nat → Option Nat}
  {a : Attempt n} {x : Loaded} {h : Host} {b origin : Word}
  {first : Image} {decode : Word → Option Nat}

/-- A nested call that fails or produces the wrong result arity must
not supply a resumed image. This concerns reached call sites only. -/
def Propagates (h : Host) (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (origin : Word) (first : Image) :=
  let e := inputs c book sc a
  let sub := run f e (a.depth+2)
  ∀ p z fuel j, Walk f (sh a.request.order) e sub a.request.args
      (arrived a.request.order a.scratch) p →
    Prefix h f a.request.order origin first fuel p.pc z →
    Failed f (sh a.request.order) e sub a.request.args p →
    instruction (text f) p.pc = .call j → h.resume p.pc j z = none

theorem suffix (ok : Certified x)
    (prefixRun : Walk x.file (sh a.request.order) (inputs c book sc a)
      (run x.file (inputs c book sc a) (a.depth+2)) a.request.args
      (start a.request.order a.scratch) p)
    (reject : calculate x.file c a.ctx book sc a.scratch a.depth a.request = none) :
    ∃ last, Walk x.file (sh a.request.order) (inputs c book sc a)
      (run x.file (inputs c book sc a) (a.depth+2)) a.request.args p last ∧
      Failed x.file (sh a.request.order) (inputs c book sc a)
        (run x.file (inputs c book sc a) (a.depth+2)) a.request.args last := by
  rw [CodeC10N3xDynamic.arithmetic ok.ready.prices.bodies] at reject
  obtain ⟨fuel,q,found,eq⟩ := prefixRun.residual
    (CodeC10N3xDynamic.retrieved ok.ready.prices.bodies a.request.order)
  exact failure found (eq.symm.trans reject)

theorem abort (ok : Certified x)
    (ready : Setup h x.file c book sc a b origin decode first)
    (nested : Propagates h x.file c book sc a origin first)
    (reject : calculate x.file c a.ctx book sc a.scratch a.depth a.request = none) :
    quote h x.file a.request.order origin first = none := by
  have opener := CodeC10N3xEntry.replay (e := inputs c book sc a) (r := a.request)
    (sub := run x.file (inputs c book sc a) (a.depth+2))
    (origin := origin) (decode := decode) (tab := a.scratch)
    (ok.abi _) ok.ready.prices.bodies ready.entry.stack
  obtain ⟨last,path,bad⟩ := suffix ok (CodeC10N3xLineage.synchronized ready.args opener).1 reject
  obtain ⟨s,z,fuel,here⟩ := CodeC10N3xReplay.follow ok ready.entry ready.args ready.host path
  obtain ⟨ne,flow⟩ := dispatch bad
  have failed : tick h x.file last.pc z = none := by
    rcases flow with halt | ⟨j,call⟩
    · simp [tick,event,halt,CodeC10N3xMachine.advance]
    · have refused := nested _ _ _ _ path here.prefixRun bad call
      simp [tick,event,call,refused]
  rw [CodeC10N3xReplay.residual here.prefixRun]
  cases fuel <;> simp [drive,ne,failed]

end SoraSwap.CodeC10N3xFailure
