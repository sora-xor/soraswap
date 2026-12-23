/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRoutePool
import SoraSwap.CodeRouteRecordHistory

/-!
Expand the routed call in instruction order. Outer transfers come from
the decoded operands. The pool's two inner movements use the directed
full-fill model. The terminal history call uses the separate image proof.
-/
namespace SoraSwap.CodeRouteLedger
open CodeImage (File)
open CodeRouteEval (Action Answer)
open CodeRoutePrograms (stage expected code side)
open CodeRouteTable (Method Verified)
open CodeQuoteEval (Inputs)
open SwapIntent (Venue)
open CodeRoutePool (Snapshot Ready Child)
open CodeRouteRecord (Input Store receipt applyWrites)
open Ledger (Op Admit State)

variable {n : Nat}

structure Plan (n : Nat) where
  result : Nat
  ops : List (Op n)
  history : List CodeRouteRecord.Action

def account (n x : Nat) : Option (Fin n) :=
  if h : x < n then some ⟨x,h⟩ else none

theorem account_val (x : Fin n) : account n x.val = some x := by
  simp [account,x.isLt]

def expand (f : File) (v : Venue n) (s : Store) (height : Nat) :
    List Action → Option (List (Op n) × List CodeRouteRecord.Action)
  | [] => some ([],[])
  | .move _ src dst asset q :: rest => do
    let fromId ← account n src
    let toId ← account n dst
    let (ops,history) ← expand f v s height rest
    return (⟨asset,.transfer fromId toId q⟩ :: ops,history)
  | .child 1252 46 _ [_,_,_,1] _ :: rest => expand f v s height rest
  | .child _ _ _ [q,_] paid :: rest => do
    let (ops,history) ← expand f v s height rest
    return (IndexedSwap.transfers v.input v.output v.router v.vault v.router q paid ++ ops,history)
  | [.record _ [i,b,q,paid,limit]] => do
    let history ← CodeRouteRecord.run f s ⟨i,b,q,paid,limit,height⟩
    return ([],history)
  | _ => none

def prepare (f : File) (v : Venue n) (e : Inputs) (a : Answer) (s : Store) (height depth : Nat)
    (m : Method) (q : Nat) (x : Int) (limit : Nat) : Option (Plan n) := do
  let r ← stage f e a depth m q x limit
  let (ops,history) ← expand f v s height r.actions
  return ⟨r.result,ops,history⟩

def input (v : Venue n) (i : Fin n) (height q limit paid : Nat) : Input :=
  ⟨i.val,code v.base,q,paid,limit,height⟩

def transfers (v : Venue n) (i : Fin n) (q paid : Nat) :=
  Flows.route v.input v.output i v.router v.vault q paid

def plan (v : Venue n) (i : Fin n) (s : Store) (height q limit paid : Nat) : Plan n :=
  ⟨paid,transfers v i q paid,receipt s (input v i height q limit paid)⟩

def settle (auth : Admit n) (l : State n) (s : Store) (p : Plan n) := do
  let z ← Ledger.run auth l p.ops
  return (p,z,applyWrites s p.history)

def commit (auth : Admit n) (l : State n) (s : Store) (proposal : Option (Plan n)) :=
  ((proposal.bind (settle auth l s)).map Prod.snd).getD (l,s)

variable {f : File} {v : Venue n} {e : Inputs} {a : Answer} {s : Store} {i : Fin n}
  {height depth q limit paid address : Nat} {x : Int} {m : Method}

theorem expanded (history : CodeRouteRecord.Checked f) (snap : Snapshot v e i address) :
    expand f v s height (expected e false v.base q limit paid).actions =
      some (transfers v i q paid,receipt s (input v i height q limit paid)) := by
  simp only [expected,Bool.false_eq_true,ite_false,CodeRoutePrograms.pc,
    CodeRoutePrograms.request,snap.caller,snap.router,snap.assets]
  cases h : v.base <;>
    simp [expand,account_val,history.exact,transfers,Flows.route,IndexedSwap.transfers,
      Venue.input,Venue.output,h,input,CodeSwap.swap,CodeSwap.debit]

theorem quoted (ok : Verified f) (snap : Snapshot v e i address) (ready : Ready v e)
    (child : Child v address a) (direction : side .direct x = code v.base) :
    prepare f v e a s height depth .direct q x limit =
      (SwapExecution.execute v.pool q limit true).map fun r => ⟨r.2,[],[]⟩ := by
  rw [prepare,CodeRoutePool.evaluated ok snap ready child direction]
  cases SwapExecution.execute v.pool q limit true <;> rfl

theorem prepared (ok : Verified f) (history : CodeRouteRecord.Checked f)
    (snap : Snapshot v e i address) (ready : Ready v e) (child : Child v address a)
    (direction : side m x = code v.base) (write : m ≠ .direct) :
    prepare f v e a s height depth m q x limit =
      (SwapExecution.execute v.pool q limit true).map fun r => plan v i s height q limit r.2 := by
  rw [prepare,CodeRoutePool.evaluated ok snap ready child direction,decide_eq_false write]
  cases SwapExecution.execute v.pool q limit true with
  | none => rfl
  | some r =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,expanded history snap]
    rfl

theorem atomic (auth : Admit n) (l : State n) (s : Store) (p : Plan n) :
    commit auth l s (some p) =
      ((Ledger.run auth l p.ops).map (fun z => (z,applyWrites s p.history))).getD (l,s) := by
  simp only [commit,Option.bind_some,settle]
  cases Ledger.run auth l p.ops <;> rfl

theorem abort (auth : Admit n) (l : State n) (s : Store) :
    commit auth l s none = (l,s) := by rfl

theorem rollback {auth : Admit n} {l t : State n} {p : Plan n}
    {before after : List (Op n)} {op : Op n}
    (seq : p.ops = before ++ op :: after)
    (pre : Ledger.run auth l before = some t) (fail : Ledger.step auth t op = none) :
    commit auth l s (some p) = (l,s) := by
  have declined : Ledger.run auth l (before ++ op :: after) = none := by
    clear seq
    induction before generalizing l with
    | nil => cases pre; simp [Ledger.run,fail]
    | cons o rest ih =>
      cases h : Ledger.step auth l o <;> simp [Ledger.run,h] at pre ⊢
      exact ih pre
  rw [atomic,seq,declined]
  rfl

end SoraSwap.CodeRouteLedger
