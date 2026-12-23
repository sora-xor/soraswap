/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCompute

/-!
Follow one evaluated path through the extracted C10 quote program.
An invocation uses the evaluator's call interface, including its result
arity check. Both alternatives must extract, but only the selected one
is executed. PCs are instruction addresses, table keys are call labels.
-/
namespace SoraSwap.CodeC10N3xPath
open CodeC10Image (File)
open CodeQuoteIR (State Program Expr Shape)
open CodeC10N3xCompute (step trace calls)
open CodeQuoteMachine (Step merge)
open CodeQuoteEval (Inputs Call Table eval execute put applyResult)

structure Node where
  pc : Nat
  state : State
  table : Table

inductive Edge (f : File) (sh : Shape) (e : Inputs) (call : Call)
    (args : List Nat) : Node → Node → Prop
  | next {i s t j u} : step f sh i s = some (.next j u) →
      Edge f sh e call args ⟨i,s,t⟩ ⟨j,u,t⟩
  | branch {i s t test j k u} : step f sh i s = some (.fork test j k u) →
      Edge f sh e call args ⟨i,s,t⟩ ⟨if eval e args t test ≠ 0 then j else k,u,t⟩
  | invoke {i s t dst size params u site values} :
      step f sh i s = some (.invoke dst size params u) →
      calls.lookup i = some site →
      call dst (params.map (eval e args t)) = some values → values.length = size →
      Edge f sh e call args ⟨i,s,t⟩ ⟨i+1,u,put t site values⟩

inductive Walk (f : File) (sh : Shape) (e : Inputs) (call : Call)
    (args : List Nat) (first : Node) : Node → Prop
  | nil : Walk f sh e call args first first
  | snoc {a b} : Walk f sh e call args first a → Edge f sh e call args a b →
      Walk f sh e call args first b

variable {f : File} {sh : Shape} {e : Inputs} {call : Call} {args xs : List Nat}
  {fuel i : Nat} {s : State} {p : Program} {t : Table} {last : Node} {es : List Expr}

theorem Walk.prepend {first second : Node} (edge : Edge f sh e call args first second)
    (path : Walk f sh e call args second last) : Walk f sh e call args first last := by
  induction path with
  | nil => exact .snoc .nil edge
  | snoc _ step ih => exact .snoc ih step

theorem merged (test : Expr) (yes no : Program) :
    execute e call args (merge test yes no) t =
    if eval e args t test ≠ 0 then execute e call args yes t else execute e call args no t := by
  cases yes <;> cases no <;> simp [merge,execute]

set_option maxHeartbeats 1500000

theorem stopCases (h : step f sh i s = some (.stop p)) :
    p = .abort ∨ ∃ es, p = .done es := by
  simp only [step,CodeC10N3xCompute.branch,CodeQuoteMachine.call,Option.bind_eq_bind,
    Option.pure_def] at h
  repeat' first
    | rw [Option.bind_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h
    | split at h
    | contradiction
    | injection h with eq; cases eq <;> simp

theorem forward (found : trace f sh fuel i s = some p)
    (done : execute e call args p t = some xs) :
    ∃ last es, Walk f sh e call args ⟨i,s,t⟩ last ∧
      step f sh last.pc last.state = some (.stop (.done es)) ∧
      es.map (eval e args last.table) = xs := by
  induction fuel generalizing i s p t with
  | zero => simp [trace] at found
  | succ fuel ih =>
    rw [trace] at found
    obtain ⟨op,h,rest⟩ := Option.bind_eq_some_iff.mp found
    cases op with
    | next j u =>
      obtain ⟨last,es,path,stop,result⟩ := ih rest done
      exact ⟨last,es,Walk.prepend (.next h) path,stop,result⟩
    | stop q =>
      change some q = some p at rest
      cases rest
      rcases stopCases h with rfl | ⟨es,rfl⟩
      · contradiction
      exact ⟨_,es,.nil,h,Option.some.inj done⟩
    | fork test j k u =>
      obtain ⟨yes,ha,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨no,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
      change some (merge test yes no) = some p at rest
      rw [← Option.some.inj rest,merged] at done
      have edge := Edge.branch (e := e) (call := call) (args := args) (t := t) h
      split at done <;> rename_i cond
      · rw [ite_eq_left cond] at edge
        obtain ⟨last,es,path,stop,result⟩ := ih ha done
        exact ⟨last,es,Walk.prepend edge path,stop,result⟩
      · rw [ite_eq_right cond] at edge
        obtain ⟨last,es,path,stop,result⟩ := ih hb done
        exact ⟨last,es,Walk.prepend edge path,stop,result⟩
    | invoke dst size params u =>
      obtain ⟨site,atSite,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨next,more,rest⟩ := Option.bind_eq_some_iff.mp rest
      change some (.invoke site dst size params next : Program) = some p at rest
      rw [← Option.some.inj rest,execute] at done
      unfold applyResult at done
      split at done <;> first | contradiction | skip
      rename_i values success
      split at done <;> first | contradiction | skip
      rename_i width
      obtain ⟨last,es,path,stop,result⟩ := ih more done
      exact ⟨last,es,Walk.prepend (.invoke h atSite success width) path,stop,result⟩

theorem Edge.residual {a b : Node} (edge : Edge f sh e call args a b)
    (found : trace f sh fuel a.pc a.state = some p) :
    ∃ q, trace f sh (fuel-1) b.pc b.state = some q ∧
      execute e call args p a.table = execute e call args q b.table := by
  cases fuel with
  | zero => simp [trace] at found
  | succ fuel =>
    cases edge with
    | next h =>
      simp only [trace,h,Option.bind_eq_bind,Option.bind_some] at found
      exact ⟨_,found,rfl⟩
    | @branch i s t test j k u h =>
      simp only [trace,h,Option.bind_eq_bind,Option.bind_some] at found
      obtain ⟨yes,ha,rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨no,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
      change some (merge test yes no) = some p at rest
      rw [← Option.some.inj rest,merged]
      by_cases cond : eval e args t test ≠ 0
      · exact ⟨yes,by dsimp only; rw [ite_eq_left cond]; exact ha,ite_eq_left cond⟩
      · exact ⟨no,by dsimp only; rw [ite_eq_right cond]; exact hb,ite_eq_right cond⟩
    | @invoke i s t dst size params u site values h atSite success width =>
      simp only [trace,h,atSite,Option.bind_eq_bind,Option.bind_some] at found
      obtain ⟨next,more,rest⟩ := Option.bind_eq_some_iff.mp found
      change some (.invoke site dst size params next : Program) = some p at rest
      exact ⟨next,more,by simp [← Option.some.inj rest,execute,success,applyResult,width]⟩

theorem Walk.residual {first : Node} (path : Walk f sh e call args first last)
    (found : trace f sh fuel first.pc first.state = some p) :
    ∃ n q, trace f sh n last.pc last.state = some q ∧
      execute e call args p first.table = execute e call args q last.table := by
  induction path with
  | nil => exact ⟨_,_,found,rfl⟩
  | snoc _ edge ih =>
    obtain ⟨_,_,present,eq⟩ := ih
    obtain ⟨_,tail,same⟩ := edge.residual present
    exact ⟨_,_,tail,eq.trans same⟩

theorem converse (found : trace f sh fuel i s = some p)
    (path : Walk f sh e call args ⟨i,s,t⟩ last)
    (stop : step f sh last.pc last.state = some (.stop (.done es))) :
    execute e call args p t = some (es.map (eval e args last.table)) := by
  obtain ⟨n,q,rest,eq⟩ := path.residual found
  cases n with
  | zero => simp [trace] at rest
  | succ n =>
    have h : Program.done es = q := by simpa [trace,stop] using rest
    subst q
    exact eq

theorem argumentCount {n : Nat} (read : CodeQuoteIR.arguments sh s n = some es) :
    es.length = n := by
  have size {g : Nat → Option Expr} {ls : List Nat} {out : List Expr}
      (h : ls.mapM g = some out) : out.length = ls.length := by
    induction ls generalizing out with
    | nil => cases h; rfl
    | cons a ls ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,_,rest,rfl⟩ := h
      exact congrArg Nat.succ (ih rest)
  unfold CodeQuoteIR.arguments at read
  split at read
  · cases read; simp_all
  split at read
  · obtain ⟨_,_,args⟩ := Option.bind_eq_some_iff.mp read
    exact (size args).trans List.length_range
  · contradiction

theorem invokeArity {dst n : Nat} {u : State}
    (h : step f sh i s = some (.invoke dst n es u)) :
    CodeC10N3xCompute.arity dst = some es.length ∧
      ∃ child, CodeQuoteIR.shape dst = some child ∧ child.results = n := by
  simp only [step,CodeC10N3xCompute.branch,CodeQuoteMachine.call,Option.bind_eq_bind,
    Option.pure_def] at h
  repeat' first
    | rw [Option.bind_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h
    | split at h
    | contradiction
    | injection h with eq; cases eq
  all_goals
    rename_i target form _ valid inputs
    have address := CodeC10N3xCompute.address target
    simp [guard] at valid
    refine ⟨?_,⟨_,form,valid.2.2.symm⟩⟩
    simp [CodeC10N3xCompute.arity,address,form,argumentCount inputs,valid.2.1]

end SoraSwap.CodeC10N3xPath
