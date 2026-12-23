/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmExecutionBounds
import SoraSwap.DlmmPayment
import SoraSwap.LiquidityPostedExamples

/-! Check the numeric notices against three synthetic tagged calls. The
failed transfer between the swap and removal never enters the journal.
A separate two-bin example exercises the fee ceiling in both directions. -/
namespace SoraSwap.DlmmPaymentExamples
open LiquidityPostedExamples (unit seed trade remove manager policy opening start fund swap
  pay funded traded paid denied created swapped taken picked ready history)
open SwapIntentExamples (amount small received)
open SwapContinuityExamples (before)
open DlmmReturn (Notice)
open DlmmPayment (bill Paid accepted)
open DlmmExecutionBounds (Bounds count executed)
open PostedHistory (batch posted)
open SwapExecution (Pool execute fees deposits)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def issuance : Notice 3 :=
  ⟨seed.approval.ticket,0,.deposit 0 (6 * unit),6 * unit⟩

def execution : Notice 3 :=
  ⟨trade.approval.ticket,0,.swap true amount small false,received⟩

def withdrawal : Notice 3 :=
  ⟨remove.approval.ticket,0,.payout,amount + 4 * unit⟩

theorem bills :
    bill policy manager start (batch fund) = some (funded,issuance) ∧
    bill policy manager funded (batch swap) = some (traded,execution) ∧
    bill policy manager traded (batch pay) = some (paid,withdrawal) := by
  simp only [bill,created,swapped,taken,picked.1,picked.2.1,picked.2.2,
    Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

theorem settled :
    Paid policy manager start funded fund issuance ∧
    Paid policy manager funded traded swap execution ∧
    Paid policy manager traded paid pay withdrawal := by
  have first := (accepted ready bills.1).2
  have second := (accepted first.after bills.2.1).2
  exact ⟨first,second,(accepted second.after bills.2.2).2⟩

theorem returns :
    issuance.result = 6 * unit ∧ execution.result = 2 * unit ∧
    DlmmReturn.gain traded paid 0 true = 125 * 10^26 ∧
    DlmmReturn.gain traded paid 0 false = 4 * unit ∧
    withdrawal.result = 525 * 10^26 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem invalid :
    ¬ Paid policy manager funded traded swap {execution with result := small} ∧
    ¬ Paid policy manager funded traded swap
      {execution with terms := .swap true amount small true} ∧
    ¬ Paid policy manager traded paid pay {withdrawal with result := 4 * unit} ∧
    bill policy manager paid (batch pay) = none ∧
    bill policy {manager with assetOps := fun _ => false} start (batch fund) = none := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro other
    have eq : received = small :=
      congrArg Notice.result (DlmmPayment.single settled.2.1 other)
    exact (by decide +kernel : received ≠ small) eq
  · intro other
    have eq : DlmmTerms.Terms.swap true amount small false = .swap true amount small true :=
      congrArg Notice.terms (DlmmPayment.single settled.2.1 other)
    contradiction
  · intro other
    have eq : amount + 4 * unit = 4 * unit :=
      congrArg Notice.result (DlmmPayment.single settled.2.2 other)
    exact (by decide +kernel : amount + 4 * unit ≠ 4 * unit) eq
  · rw [bill,LiquidityPostedExamples.refused.1]; rfl
  · rw [bill,LiquidityPostedExamples.refused.2.1]; rfl

/-- The denied call and valid removal have the same batch payload.
Only the invocation that commits is eligible for billing. -/
theorem rollback (p : SignerTimeline.Population) :
    batch denied = batch pay ∧
    (Ledger.run denied.inv.auth traded.ledger (denied.inv.ops.take 1)).isSome = true ∧
    Ledger.run denied.inv.auth traded.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth traded.ledger denied.inv.ops = traded.ledger ∧
    posted opening (history p) = [batch fund,batch swap,batch pay] ∧
    bill policy manager traded (batch pay) = some (paid,withdrawal) ∧
    (Ledger.run pay.inv.auth paid.ledger pay.inv.ops).isSome = true ∧
    bill policy manager paid (batch pay) = none := by
  obtain ⟨first,rejected,same,committed⟩ := LiquidityPostedExamples.rollback p
  exact ⟨rfl,first,rejected,same,committed,bills.2.2,
    (LiquidityPostedExamples.duplicate p).1,invalid.2.2.2.1⟩

def ops := fund.inv.ops ++ swap.inv.ops ++ pay.inv.ops

theorem journal : FundingReport.Report opening paid.ledger ops :=
  FundingReport.report (FundingJournal.append
    (FundingJournal.append settled.1.funding.journal settled.2.1.funding.journal)
    settled.2.2.funding.journal)

/-- The vault already held four quote units before the six-unit deposit.
The first two deposited units return on removal. The rest stay in custody. -/
theorem positions :
    FundingRoute.route opening paid.ledger ops 11 (0,.boundary (2*unit - 1)) =
      some (0,.boundary (6*unit - 1)) ∧
    FundingRoute.route opening paid.ledger ops 11 (0,.boundary (2*unit)) =
      some (1,.boundary 0) ∧
    FundingRoute.root opening paid.ledger ops 11 (0,.boundary (4*unit - 1)) =
      some (1,.boundary (4*unit - 1)) ∧
    FundingPassage.inspect opening paid.ledger ops 11 (1,.row 4 (2*unit)) (0,.row 4 (2*unit)) =
      some ((0,.boundary 0),(0,.boundary (4*unit))) := by
  decide +kernel

theorem costs :
    Bounds before.pool amount amount execution.result ∧ fees before.pool amount = 0 ∧
    deposits before.pool amount = amount ∧ count before.pool amount = 1 := by
  have valid := (AssetPermitQuotes.bin (3 * received)).1
  have ok : execute before.pool amount small false = some (amount,execution.result) := by
    decide +kernel
  have actual : Bounds before.pool amount amount execution.result := executed valid ok
  have none := actual.charges.2.2.mpr rfl
  refine ⟨actual,none,?_,by decide +kernel⟩
  simpa only [none,Nat.add_zero] using actual.split

/-- A one-pip fee and one payable quantum at each of two bins.
The arithmetic example uses a common price in both snapshots. -/
def tiny (side : Bool) : Pool where
  cfg := ⟨side,none,none,0,0,0,1,by decide⟩
  read _ := ⟨10^28,by decide,1,1⟩
  ids := [0,1]
  active := 0
  step x := if x = BinIndex.first then 0 else if x = 0 then 1 else BinIndex.last
  initial := 10^28
  positive := by decide
  impactCap := 1
  limit := 2
  bounds := by decide

theorem valid (side : Bool) :
    BinIndex.Valid (tiny side).ids (tiny side).active (tiny side).step := by
  constructor <;> simp [tiny,BinIndex.Link,BinIndex.first,BinIndex.last,BinIndex.InRange]
  intro x hx
  have which : x = 0 ∨ x = 1 ∨ x = -200001 := by omega
  rcases which with rfl|rfl|rfl <;> decide

theorem rounded (side : Bool) :
    execute (tiny side) 4 2 true = some (4,2) ∧ fees (tiny side) 4 = 2 ∧
    Pricing.up (4 * (tiny side).cfg.fee) 1000000 = 1 ∧ count (tiny side) 4 = 2 ∧
    execute (tiny side) 4 3 true = none ∧ execute (tiny side) 5 2 true = none ∧
    execute (tiny side) 5 2 false = some (4,2) := by
  cases side <;> decide +kernel

theorem tight (side : Bool) :
    Bounds (tiny side) 4 4 2 ∧
    fees (tiny side) 4 + 1 = Pricing.up (4 * (tiny side).cfg.fee) 1000000 + count (tiny side) 4 ∧
    DlmmExecutionBounds.Band (tiny side) 4 2
      (DlmmExecutionBounds.low (tiny side)) (DlmmExecutionBounds.high (tiny side)) 10000 := by
  obtain ⟨ok,billed,once,len,_⟩ := rounded side
  have proof := executed (valid side) ok
  exact ⟨proof,by rw [billed,once,len],proof.capped (by decide : 1 ≠ 0)⟩

end SoraSwap.DlmmPaymentExamples
