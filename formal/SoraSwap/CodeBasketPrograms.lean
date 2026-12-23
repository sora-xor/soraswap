/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketSteps

/-!
Compare ordered state writes, ledger operations and the returned value
for all four callers. Coverage includes arbitrary signed tolerances,
empty results, unavailable quotes, account guards and authorization.
-/
namespace SoraSwap.CodeBasketPrograms
open CodeBasketEval CodeBasketSteps
open CodeBasketTable (Checked program)
open CodeBasketFields (Method)
open CodePolicy (Loaded)
open CodeQuoteEval (Inputs Table Scales eval put context lt_test)
open CodeQuoteHelpers (ite_and)
open N3xExecution.Projection (Config Context Input Book prepare)

variable {n : Nat} {x : Loaded} {c : Config n} {sc : Nat → Option Nat}

theorem receive_none (k : Nat) (next : List Nat → Option (Receipt n)) :
    receive k none next = none := by rfl

theorem change (ok : Checked x) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (bps : Int) :
    stage x.file c ctx s sc t d (.tolerance bps) =
      (prepare c ctx s (.tolerance bps)).map (expected (.tolerance bps)) := by
  rw [entry ok]
  simp +instances [method,Method.pc,program,CodeBasketTable.tolerance,arguments,execute,value,
    test,signed,eval,initialized ok,owner ok,receive_if,receive_values,prepare,apply_ite (Option.map _),
    ← ite_and,write,expected,fields]

theorem claim (ok : Checked x) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (a : Fin n) :
    stage x.file c ctx s sc t d (.claimFees a) =
      (prepare c ctx s (.claimFees a)).map (expected (.claimFees a)) := by
  rw [entry ok]
  by_cases equal : a = c.hub.vault <;>
    simp +instances [equal,method,Method.pc,program,CodeBasketTable.claim,CodeQuoteTable.sum,arguments,
    execute,value,test,eval,initialized ok,owner ok,outside ok,
    receive_none,receive_if,receive_values,frame,extended,context,known,lt_test,prepare,apply_ite (Option.map _),← ite_and,
    write,emit,expected,fields,N3xExecution.Projection.claimPlan,N3xExecution.Projection.reserves,
    N3xLedger.send,N3x.claim,N3x.payFees,List.append_assoc]

open N3xExecution.Projection (quoteMint quoteAssets)
open CodeQuotePlan (plan results consume credit debit Request)

theorem issue (ok : Checked x) (precision : Scales c sc) (ctx : Context n) (s : Book)
    (t : Table) (d a b z : Nat) :
    stage x.file c ctx s sc t d (.deposit a b z) =
      (prepare c ctx s (.deposit a b z)).map (expected (.deposit a b z)) := by
  erw [entry ok,← CodeQuotePlan.matchesPlan ok.calculation precision ctx s t d (.deposit a b z)]
  simp only [plan,results,Request.order,CodeQuoteCalls.Order.target,Request.args,
    CodeQuoteViews.mintTerms ok.calculation precision]
  by_cases equal : ctx.actor = c.hub.vault <;> cases quote : quoteMint c ctx s a b z <;>
    simp +instances [equal,method,Method.pc,program,CodeBasketTable.deposit,CodeQuoteTable.sum,
      CodeBasketMachine.actor,arguments,execute,value,test,eval,outside ok,deposit ok precision,
      quote,CodeQuoteViews.deposit,receive_none,receive_values,frame,extended,context,known,
      lt_test,put,apply_ite (Option.map _),← ite_and,write,emit,consume,credit,expected,fields,
      N3xLedger.send,List.append_assoc]

theorem redeem (ok : Checked x) (precision : Scales c sc) (ctx : Context n) (s : Book)
    (t : Table) (d q : Nat) :
    stage x.file c ctx s sc t d (.burn q) =
      (prepare c ctx s (.burn q)).map (expected (.burn q)) := by
  erw [entry ok,← CodeQuotePlan.matchesPlan ok.calculation precision ctx s t d (.burn q)]
  simp only [plan,results,Request.order,CodeQuoteCalls.Order.target,Request.args,
    CodeQuoteViews.burnTerms ok.calculation precision]
  by_cases equal : ctx.actor = c.hub.vault <;> cases quote : quoteAssets c ctx s q <;>
    simp +instances [equal,method,Method.pc,program,CodeBasketTable.burn,CodeQuoteTable.sum,
      CodeBasketMachine.actor,arguments,execute,value,test,eval,outside ok,burn ok precision,
      quote,CodeQuoteViews.burn,receive_none,receive_values,frame,extended,context,known,
      lt_test,put,apply_ite (Option.map _),← ite_and,write,emit,consume,debit,expected,fields,
      N3xLedger.send,List.append_assoc]

theorem refinement (ok : Checked x) (precision : Scales c sc) (ctx : Context n) (s : Book)
    (t : Table) (d : Nat) (k : Input n) :
    stage x.file c ctx s sc t d k = (prepare c ctx s k).map (expected k) := by
  cases k with
  | deposit => exact issue ok precision ctx s t d _ _ _
  | burn => exact redeem ok precision ctx s t d _
  | claimFees => exact claim ok c ctx s sc t d _
  | tolerance => exact change ok c ctx s sc t d _

end SoraSwap.CodeBasketPrograms
