/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmPartial
import SoraSwap.DlmmAuditExamples
import SoraSwap.DlmmBudgetExamples

/-!
An observed seed has six uncharged units before its invocation and none
afterwards. A separate one-bin price calculation charges 1.18 of 1.25
base and delivers the entire 1.9 quote minimum.
-/
namespace SoraSwap.BudgetRemainderExamples
open AssetPermitQuotes (liquidity admit)
open AssetPermitExamples (users resolve)
open SwapIntentExamples (amount used small reduced venue)
open LiquidityPostedExamples (manager opening unit)
open DlmmAuditExamples (policy history before accepted deposit paidOnce replay)
open BudgetRemainder (remainder unfilled)
open SignerTimeline (Population)
open BodyBook (paid)
open WalletBounds (spent charges)

set_option exponentiation.threshold 512
set_option maxRecDepth 4096

def budget := DlmmBudget.cap policy manager 0 false

theorem pending :
    remainder opening 0 manager.pool.market.asset before budget = 6 * unit ∧
    remainder opening 0 manager.pool.market.asset history budget = 0 ∧
    unfilled opening 0 manager.pool.market.asset false history budget = 0 := by
  unfold budget
  have whole := BudgetRemainder.pool (w := 0) LiquidityPostedExamples.ready replay paidOnce
    (by decide) false
  have initial : LiquidityPostedExamples.start.ledger = opening := rfl
  have quote : manager.pool.market.asset false = 11 := rfl
  dsimp only at whole
  rw [initial,quote] at whole
  have result := DlmmAuditExamples.audited
  rw [result.2.2.2.1, result.2.2.2.2.2.1] at whole
  have early : BudgetRemainder.unused opening 0 manager.pool.market.asset before =
      RequestBook.book history := rfl
  refine ⟨?_,by clear result; omega⟩
  rw [remainder,early]
  exact result.2.2.2.1

def operations : List (Ledger.Op 3) := IndexedSwap.transfers 10 11 0 1 0 used small

def swap : MultiSigner.Call 3 :=
  let orig := LiquidityPostedExamples.swap
  {orig with inv := {orig.inv with ops := operations}}

def one (p : Population) : List (MultiSigner.Step p 3) := [.invoke swap]
def price := DlmmBudget.cap LiquidityPostedExamples.policy manager 0 true

deriving instance DecidableEq for SwapIntent.Quote

theorem partialQuote :
    SwapIntent.Priced (venue small reduced.ticket) .pool users resolve reduced.ticket
      ⟨0,amount,small,used,small⟩ ∧
    DlmmCash.Cash manager.pool.market.asset 1 liquidity (paid liquidity swap) 0
      (.swap true amount small false) ∧
    (paid liquidity swap).balance 10 0 = 7 * 10^26 ∧
    (paid liquidity swap).balance 11 0 = small := by
  have h : SwapIntent.price (venue small reduced.ticket) .pool users resolve reduced.ticket =
      some ⟨0,amount,small,used,small⟩ := by decide +kernel
  have checked := SwapIntent.priced h
  have ran : Ledger.run admit liquidity operations = some (paid liquidity swap) := rfl
  exact ⟨checked,DlmmCash.swap checked (checked.settled ran),rfl,rfl⟩

theorem requested :
    price (DlmmBudgetExamples.key LiquidityPostedExamples.trade) = amount := by
  unfold price DlmmBudget.cap
  rw [DlmmBudgetExamples.prices.2.1]
  rfl

theorem difference (p : Population) :
    spent liquidity 0 10 (one p) = used ∧
    unfilled liquidity 0 manager.pool.market.asset true (one p) price = 7 * 10^26 ∧
    0 < unfilled liquidity 0 manager.pool.market.asset true (one p) price := by
  have bill : charges liquidity 0 manager.pool.market.asset (one p) =
      [DlmmBudgetExamples.key LiquidityPostedExamples.trade] := by
    have loss : WalletBounds.Loss liquidity (paid liquidity swap) 0 manager.pool.market.asset :=
      ⟨true,by decide +kernel⟩
    have lab : BodyBook.label swap = some (DlmmBudgetExamples.key LiquidityPostedExamples.trade) := rfl
    simp only [one,charges,ite_eq_left loss,lab,Option.toList_some,List.cons_append,List.nil_append]
  have cost : spent liquidity 0 10 (one p) = used := by
    simp only [one,spent,WalletBounds.total,WalletBounds.debit,partialQuote.2.2.1,Nat.add_zero]
    decide +kernel
  have left : unfilled liquidity 0 manager.pool.market.asset true (one p) price = 7 * 10^26 := by
    have quote : manager.pool.market.asset true = 10 := rfl
    simp only [unfilled,bill,quote,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      requested]
    rfl
  exact ⟨cost,left,Nat.lt_of_lt_of_le (by decide : 0 < 7 * 10^26) (Nat.le_of_eq left.symm)⟩

end SoraSwap.BudgetRemainderExamples
