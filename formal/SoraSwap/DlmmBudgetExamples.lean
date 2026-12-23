/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmAudit
import SoraSwap.LiquidityPostedExamples

/-!
One wallet both provides liquidity and trades against it. Its opening
and closing balances agree. Check the charges, receipts, minimum and
the refusal after a provisionally admitted first leg separately.
-/
namespace SoraSwap.DlmmBudgetExamples
open LiquidityPostedExamples
open SwapIntentExamples (amount small received)
open PostedExamples (Item)
open PostedHistory (batch lookup lookup_iff)
open SignerTimeline (Population)
open WalletBounds (spent charges)
open DlmmBudget (minimum cap)
open BodyBook (Body)
open DlmmTerms (decode)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def key (i : Item) : Body := (i.approval.ticket.key,i.approval.ticket.request.body)

private theorem decoded {x : MultiSigner.Call 3} {i : Item}
    (h : lookup policy (batch x) = some i.approval) :
    WriterBody.decode policy.users i.approval.ticket.key i.approval.ticket.request.body =
      some (WriterBody.input i.approval.ticket) := by
  obtain ⟨_,_,eq,_,read⟩ := WriterBody.recovered (lookup_iff.mp h)
  rwa [eq]

theorem prices :
    decode policy manager 0 (key seed) = some (.deposit 0 (6 * unit)) ∧
    decode policy manager 0 (key trade) = some (.swap true amount small false) ∧
    decode policy manager 0 (key remove) = some .payout ∧
    decode policy manager 2 (key trade) = none := by
  have action {x : MultiSigner.Call 3} {i : Item}
      (ok : lookup policy (batch x) = some i.approval) :
      decode policy manager 0 (key i) = DlmmTerms.terms policy.resolve manager (WriterBody.input i.approval.ticket) := by
    have alice : policy.resolve.account (policy.users i.approval.ticket.key).account = some 0 := rfl
    simp only [decode,key,alice,ite_true,decoded ok,Option.bind_eq_bind,Option.bind_some]
  refine ⟨(action (i := seed) picked.1).trans ?_,(action (i := trade) picked.2.1).trans ?_,
    (action (i := remove) picked.2.2).trans ?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl

theorem billed (p : Population) :
    charges opening 0 manager.pool.market.asset (history p) = [key seed,key trade] ∧
    charges opening 2 manager.pool.market.asset (history p) = [] ∧
    spent opening 0 10 (history p) = amount ∧ spent opening 0 11 (history p) = 6 * unit ∧
    WalletBounds.received opening 0 10 (history p) = amount ∧
    WalletBounds.received opening 0 11 (history p) = 6 * unit ∧
    (MultiSigner.ledger opening (history p)).balance 10 0 = opening.balance 10 0 ∧
    (MultiSigner.ledger opening (history p)).balance 11 0 = opening.balance 11 0 := by
  have first : BodyBook.paid opening fund = funded.ledger := rfl
  have next : BodyBook.paid funded.ledger swap = traded.ledger := rfl
  have no : BodyBook.paid traded.ledger denied = traded.ledger := (rollback p).2.2.1
  have last : BodyBook.paid traded.ledger pay = paid.ledger := rfl
  have base : manager.pool.market.asset true = 10 := rfl
  have quote : manager.pool.market.asset false = 11 := rfl
  have l1 : WalletBounds.Loss opening funded.ledger 0 manager.pool.market.asset :=
    ⟨false,by decide +kernel⟩
  have l2 : WalletBounds.Loss funded.ledger traded.ledger 0 manager.pool.market.asset :=
    ⟨true,by decide +kernel⟩
  have l3 : ¬ WalletBounds.Loss traded.ledger paid.ledger 0 manager.pool.market.asset := by
    rintro ⟨b,h⟩
    cases b <;> exact (by decide +kernel : ¬ _) h
  have none (s : Ledger.State 3) (w : Fin 3) :
      ¬ WalletBounds.Loss s s w manager.pool.market.asset := by simp [WalletBounds.Loss]
  have same (w : Fin 3) (s t : Ledger.State 3) (b : t.balance 10 w = s.balance 10 w)
      (q : t.balance 11 w = s.balance 11 w) :
      ¬ WalletBounds.Loss s t w manager.pool.market.asset := by
    rintro ⟨side,loss⟩
    cases side <;> simp [base,quote,b,q] at loss
  have a := same 2 opening funded.ledger rfl rfl
  have b := same 2 funded.ledger traded.ledger rfl rfl
  have e := same 2 traded.ledger paid.ledger rfl rfl
  have labels : BodyBook.label fund = some (key seed) ∧ BodyBook.label swap = some (key trade) :=
    ⟨rfl,rfl⟩
  simp only [history,charges,spent,WalletBounds.received,WalletBounds.total,first,next,no,last,
    ite_eq_left l1,ite_eq_left l2,ite_eq_right l3,ite_eq_right (none _ _),ite_eq_right a,
    ite_eq_right b,ite_eq_right e,labels.1,labels.2,Option.toList_some,List.cons_append,List.nil_append]
  exact ⟨trivial,trivial,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slippage (p : Population) :
    minimum policy manager opening 0 false (history p) = small ∧
    minimum policy manager opening 0 true (history p) = 0 ∧
    ((charges opening 0 manager.pool.market.asset (history p)).map (cap policy manager 0 true)).sum =
      amount ∧
    ((charges opening 0 manager.pool.market.asset (history p)).map (cap policy manager 0 false)).sum =
      6 * unit := by
  simp only [minimum,(billed p).1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cap,
    DlmmBudget.floor,prices.1,prices.2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem applied (p : Population) :
    spent opening 0 10 (history p) ≤ amount ∧
    small ≤ WalletBounds.received opening 0 11 (history p) := by
  have base := DlmmBudget.executed (w := 0) ready (replay p).1 (by decide) true
  have quote := DlmmBudget.executed (w := 0) ready (replay p).1 (by decide) false
  rw [← (slippage p).2.2.1,← (slippage p).1]
  exact ⟨base.1,quote.2⟩

def quoteTrade := WriterBody.input (SwapIntentExamples.routed "0").ticket
def launch := WriterBody.input (AssetPermitExamples.approve "dlmm.dlmm_pool"
  "seed_launchpad_liquidity" LiquidityPosted.Route.launch.signature.params
  [("amount_in","1.25"),("min_out","1.9")] []).ticket

theorem direction :
    DlmmTerms.terms policy.resolve manager quoteTrade = some (.swap false amount small true) ∧
    DlmmTerms.terms policy.resolve manager launch = some (.deposit amount small) ∧
    DlmmTerms.terms policy.resolve manager {quoteTrade with address := "elsewhere"} = none ∧
    DlmmTerms.terms policy.resolve manager {quoteTrade with args :=
      [("amount_in","1.25"),("input_is_base","2"),("min_out","1.9")]} = none := by
  decide +kernel

end SoraSwap.DlmmBudgetExamples
