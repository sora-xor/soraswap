/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolApproval
import SoraSwap.CodeRouteApproval

/-!
Instantiate the router's child with the matching pool image. Calls use
the decoded descriptor, receiver and full-spend flag. Bind the two
inner asset legs to the router's approved four-transfer sequence.
-/
namespace SoraSwap.CodePoolRouter
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodePoolExecution (Snapshot submit)
open CodePoolEval (Receipt view)
open CodePoolWalk (planner)
open CodeRoutePrograms (code)
open CodeRoutePool (Child)
open SwapIntent (Venue Quote Route)

variable {n : Nat} {x router : Loaded} {v : Venue n} {e u : Inputs}
  {address : Nat} {r : Route} {q : Quote n} {ops : List (Ledger.Op n)}

def output (a : Receipt) :=
  match a.values with
  | [amount] => some amount
  | _ => none

def answer (f : File) (e : Inputs) (v : Venue n) (handle : Trace → Nat) (address : Nat) :
    CodeRouteEval.Answer := fun pc tag receiver args =>
  if receiver = address then
    match pc,tag,args with
    | 1252,46,[amount,b,minimum,1] =>
      if b = code v.base then
        (view f e (planner f e v.pool handle) amount (if v.base then 1 else 0) minimum true).bind output
      else none
    | 1597,50,[amount,minimum] =>
      if v.base then (submit f e v handle amount minimum true).bind output else none
    | 1704,52,[amount,minimum] =>
      if v.base then none else (submit f e v handle amount minimum true).bind output
    | _,_,_ => none
  else none

theorem child (image : Checked x) (snap : Snapshot v e v.router) (handle : Trace → Nat) :
    Child v address (answer x.file e v handle address) := by
  intro direct amount minimum
  have q := CodePoolExecution.quoted image snap.links e handle amount minimum true
  have swap := CodePoolExecution.executed image snap handle amount minimum true
  unfold answer
  rw [ite_eq_left rfl]
  cases direct <;> cases b : v.base <;>
    simp only [CodeRoutePrograms.pc,CodeRoutePrograms.descriptor,CodeRoutePrograms.request,
      CodeSwap.swap,CodeSwap.debit,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    first
    | rw [swap]
    | simp only [b,Bool.false_eq_true,ite_false,ite_true] at q
      rw [q]
  all_goals cases SwapExecution.execute v.pool amount minimum true <;> rfl

theorem linked (image : Checked x) (snap : Snapshot v e v.router)
    (outer : CodeRouteApproval.Replay router v r q ops) (handle : Trace → Nat)
    (caller : CodeRoutePool.Snapshot v u q.trader address) (ready : CodeRoutePool.Ready v u)
    (s : CodeRouteRecord.Store) (height depth : Nat) :
    CodeRouteApproval.proposal router v r q u (answer x.file e v handle address) s height depth =
      some (CodeRouteApproval.expected v q s height) :=
  outer.proposed _ _ _ caller ready (child image snap handle) _ _ _

theorem legs (via : r.via = true) (used : q.used = q.amount)
    (s : CodeRouteRecord.Store) (height : Nat) :
    CodePoolApproval.enclose v r q (CodePoolApproval.expected v r q) =
      (CodeRouteApproval.expected v q s height).ops := by
  simp [CodePoolApproval.enclose,CodePoolApproval.expected,CodePoolApproval.caller,
    CodePoolLedger.plan,CodeRouteApproval.expected,CodeRouteLedger.plan,CodeRouteLedger.transfers,
    IndexedSwap.transfers,Flows.route,via,used]

end SoraSwap.CodePoolRouter
