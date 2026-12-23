/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MarginPosted
import SoraSwap.PostedExamples

/-!
Synthetic collateral payments. Three keys share one registered market.
The first is new. The second has a positive balance below its threshold.
The last has exposure but no remaining collateral, so clearing it would
change state without a posted payment.
-/
namespace SoraSwap.MarginPostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item call selected allow)
open MarginPosted (Manager State Route Ready step)
open MarginExecution (Account Call applyCall outstanding)
open MarginExecution.Projection (execute put)
open MultiSigner (Step)
open PostedHistory (batch posted scan lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512

def unit := 10 ^ 28

def manager : Manager 3 3 where
  address := "margin.portfolio_margin"
  market := "main"
  config := ⟨2,1,10,10000 * unit,10000 * unit,unit⟩
  name := fun i => if i = 0 then "free" else if i = 1 then "risk" else "empty"
  unique := by decide +kernel
  other := fun _ => false
  assetOps := fun _ => true

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 6 * unit else 0,
   fun a i => if a ≠ 10 then 0 else if i = 2 then 0 else 3 * unit⟩

def risk : Account 3 := ⟨0,unit,2 * unit,2 * unit,5000 * unit,0⟩
def exposed : Account 3 := ⟨0,0,unit,unit,0,0⟩

def start : State 3 3 :=
  ⟨opening,500 * unit,fun i => if i = 0 then none else if i = 1 then some risk else some exposed⟩

theorem ready : Ready manager start := by
  refine ⟨?_,⟨?_,by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold MarginExecution.Projection.valid
    decide +kernel
  · intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    · simp [start,opening,hit]; rfl
  · intro i y found
    by_cases first : i = 0
    · simp [start,first] at found
    by_cases second : i = 1
    · subst i
      change some risk = some y at found
      have := Option.some.inj found
      subst y
      constructor <;> decide +kernel
    · simp only [start,first,second,ite_false,Option.some.injEq] at found
      subst y
      constructor <;> decide +kernel
  · intro j used
    contradiction

def deposit : Item :=
  ⟨approve "margin.portfolio_margin" "deposit_collateral" Route.deposit.signature.params
    [("market_id","main"),("account_key","free"),("amount","2")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def withdraw : Item :=
  ⟨approve "margin.portfolio_margin" "withdraw_collateral" Route.withdraw.signature.params
    [("account_key","free"),("amount","1")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.param "amount")],
   [⟨10,.transfer 1 0 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def liquidate : Item :=
  ⟨approve "margin.portfolio_margin" "liquidate_account" Route.liquidate.signature.params
    [("account_key","risk")]
    [.transfer (.fixed 10) (.fixed 1) (.fixed 2) (.quoted unit)],
   [⟨10,.transfer 1 2 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [deposit,withdraw,liquidate]
def policy := PostedExamples.policy items
def fund := call deposit
def take := call withdraw
def pay := call liquidate

theorem picked :
    lookup policy (batch fund) = some deposit.approval ∧
    lookup policy (batch take) = some withdraw.approval ∧
    lookup policy (batch pay) = some liquidate.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _)))⟩

def act (s : State 3 3) (id : Fin 3) (i : Call) := applyCall manager.config allow s id 0 i
def funded := act start 0 (.deposit (2 * unit))
def taken := act funded 0 (.withdraw unit)
def paid := act taken 1 .liquidate

theorem steps :
    step policy manager start (batch fund) = some funded ∧
    step policy manager funded (batch take) = some taken ∧
    step policy manager taken (batch pay) = some paid := by
  have first : MarginPosted.route (batch fund).name = some .deposit := rfl
  have second : MarginPosted.route (batch take).name = some .withdraw := rfl
  have last : MarginPosted.route (batch pay).name = some .liquidate := rfl
  have actor (i : Item) : policy.resolve.account (policy.users i.approval.ticket.key).account = some 0 := rfl
  have credit : MarginPosted.read manager deposit.approval.ticket .deposit = some (0,.deposit (2 * unit)) := rfl
  have debit : MarginPosted.read manager withdraw.approval.ticket .withdraw = some (0,.withdraw unit) := rfl
  have exit : MarginPosted.read manager liquidate.approval.ticket .liquidate = some (1,.liquidate) := rfl
  simp only [step,picked.1,picked.2.1,picked.2.2,Option.bind_eq_bind,Option.bind_some,
    first,second,last,actor,credit,debit,exit]
  exact ⟨rfl,rfl,rfl⟩

theorem balances :
    outstanding funded.account = 3 * unit ∧ outstanding taken.account = 2 * unit ∧
    outstanding paid.account = unit ∧ (paid.account 0).map Account.owner = some 0 ∧
    (paid.account 1).map Account.exposure = some 0 ∧ (paid.account 1).map Account.liquidations = some 1 ∧
    paid.ledger.balance 10 0 = 2 * unit ∧ paid.ledger.balance 10 1 = 3 * unit ∧
    paid.ledger.balance 10 2 = unit ∧ paid.ledger.supply 10 = 6 * unit :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refused :
    step policy {manager with market := "other"} start (batch fund) = none ∧
    step policy {manager with other := fun key => key == "free"} start (batch fund) = none ∧
    step policy {manager with assetOps := fun _ => false} funded (batch take) = none ∧
    step policy {manager with config := { manager.config with tick := 2 * unit }} funded (batch take) = none ∧
    step policy manager start (batch take) = none ∧
    step policy manager paid (batch pay) = none := by
  simp only [step,picked.1,picked.2.1,picked.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied := call withdraw (fun _ _ => false)

def history (p : Population) : List (Step p 3) :=
  [.invoke fund,.invoke denied,.invoke take,.invoke pay]

theorem rollback (p : Population) :
    Ledger.run denied.inv.auth funded.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth funded.ledger denied.inv.ops = funded.ledger ∧
    posted start.ledger (history p) = [batch fund,batch take,batch pay] :=
  ⟨rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  simp only [(rollback p).2.2,scan,steps.1,steps.2.1,steps.2.2,Option.bind_some]

theorem checked (p : Population) : MarginPosted.Checked policy manager start (history p) paid :=
  MarginPosted.verified ready (replay p).1

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start
      (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 3)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,refused.2.2.2.2.2,Option.bind_none]

/-- Neutral on the ledger, but observably different in the book. -/
def cleared := {start with
  account := put start 2 {exposed with exposure := 0,healthBps := 10000 * unit,liquidations := 1}}

theorem zero_seizure :
    execute manager.config (fun _ _ => false) start 2 0 .liquidate = some cleared ∧
    cleared.ledger = start.ledger ∧ (start.account 2).map Account.exposure = some unit ∧
    (cleared.account 2).map Account.exposure = some 0 ∧
    (cleared.account 2).map Account.liquidations = some 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.MarginPostedExamples
