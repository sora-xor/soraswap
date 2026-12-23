/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProductControl
import SoraSwap.ControlOrder
import SoraSwap.PerpsPostedExamples
import SoraSwap.SalePostedExamples
import SoraSwap.EscrowPostedExamples

/-!
Synthetic posted batches. Each example obtains both the controls and
any tick input from the same call to the payment replay.
-/
namespace SoraSwap.ProductControlExamples
open PaymentControl (make make_iff walk read ticks)
open ProductControl (perps twamm sales escrow)
open PostedHistory (batch)

set_option maxRecDepth 4096
set_option exponentiation.threshold 512

private theorem different {a b : AssetIntent.Ticket} (h : a.method ≠ b.method) : a ≠ b :=
  fun eq => h (congrArg AssetIntent.Ticket.method eq)

private theorem cons {n : Nat} (p : PaymentControl.Program n) {u v : p.State}
    {b : PostedHistory.Batch n} {bs} {a : AssetPermit.Approval n}
    {fields : PaymentControl.Data n} {tail}
    (approved : p.lookup b = some a) (paid : p.step u b = some v)
    (generated : p.build u a.ticket b = some fields) (rest : walk p v bs = some tail) :
    walk p u (b :: bs) = some (⟨a.ticket,b.ops.length,fields⟩ :: tail) := by
  simp only [walk,approved,paid,generated,rest,Option.bind_eq_bind,Option.bind_some]
  rfl

section
open PerpsPostedExamples

theorem manualPass :
    ∃ rows, make (perps policy later waiting) [batch manual] = some rows ∧
      read rows pass.approval.ticket "scan.position_id" 0 = some (.integer 1) ∧
      read rows pass.approval.ticket "scan.position_id" 1 = some (.integer 1) ∧
      read rows pass.approval.ticket "context::block_height()" 1 = some (.integer 3) ∧
      read rows pass.approval.ticket "context::block_height()" 2 = none := by
  refine ⟨[⟨pass.approval.ticket,2,{height := some 3, positions := [1,1]}⟩],?_,?_⟩
  · refine make_iff.mpr ⟨?_,by simp⟩
    exact cons (perps policy later waiting) picked.2.2.1 scans.1 rfl rfl
  simp only [PaymentControl.read,PaymentControl.find,List.find?_cons,decide_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem nativePass :
    ∃ rows, make (perps policy later waiting) [batch native] = some rows ∧
      read rows tick.approval.ticket "scan.position_id" 0 = some (.integer 1) ∧
      read rows tick.approval.ticket "context::block_height()" 0 = some (.integer 3) ∧
      read rows tick.approval.ticket "scan.position_id" 1 = none := by
  refine ⟨[⟨tick.approval.ticket,1,{height := some 3, positions := [1]}⟩],?_,?_⟩
  · refine make_iff.mpr ⟨?_,by simp⟩
    exact cons (perps policy later waiting) picked.2.2.2.1 scans.2.1 rfl rfl
  simp only [PaymentControl.read,PaymentControl.find,List.find?_cons,decide_true]
  exact ⟨rfl,rfl,rfl⟩
end

section
open TwammPostedExamples
open ControlOrder.Example (filled resolve order)

theorem scheduleTick :
    ∃ rows, make (twamm policy manager start) [batch fund,batch swap] = some rows ∧
      ticks rows schedule.approval.ticket = none ∧
      ticks rows tick.approval.ticket = some ⟨manager,funded⟩ ∧
      SourceBatch.tickPlan (ticks rows) tick.approval.ticket = some swap.inv.ops ∧
      read rows tick.approval.ticket "scan.twamm_slot" 0 = some (.integer 1) ∧
      read rows tick.approval.ticket "scan.twamm_slot" 3 = some (.integer 1) ∧
      read rows tick.approval.ticket "scan.twamm_slot" 4 = none ∧
      ControlOrder.check (resolve order none) rows = true := by
  have diff : schedule.approval.ticket ≠ tick.approval.ticket := different (by decide)
  refine ⟨[⟨schedule.approval.ticket,1,{}⟩,filled],?_,?_⟩
  · refine make_iff.mpr ⟨?_,by simp [filled,diff]⟩
    refine cons (twamm policy manager start) picked.1 begun rfl ?_
    exact cons (twamm policy manager start) picked.2.1 steps.1 rfl rfl
  simp only [filled,PaymentControl.read,ticks,PaymentControl.find,List.find?_cons,diff,
    decide_false,decide_true]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem repeatedTick :
    make (twamm policy manager start) [batch fund,batch swap,batch swap] = none := by
  simp only [make,walk,twamm,picked.1,picked.2.1,begun,steps.1,refused.1,
    Option.bind_eq_bind,Option.bind_some,Option.bind_none]
  rfl

/-- Even a program with no state transition rejects two uses of the same ticket. -/
theorem ambiguous :
    make (ProductControl.plain policy) [batch swap,batch swap] = none := by
  simp [make,walk,ProductControl.plain,picked.2.1]
end

section
open SalePostedExamples.Distribution

theorem allocation :
    ∃ rows, make (sales policy distribute opened) [batch vest,batch release] = some rows ∧
      read rows claim.approval.ticket "context::block_height()" 0 = some (.integer 15) ∧
      read rows claim.approval.ticket "context::block_height()" 1 = none ∧
      read rows withdraw.approval.ticket "context::block_height()" 0 = none := by
  have diff : claim.approval.ticket ≠ withdraw.approval.ticket := different (by decide)
  refine ⟨[⟨claim.approval.ticket,1,{height := some 15}⟩,⟨withdraw.approval.ticket,1,{}⟩],?_,?_⟩
  · refine make_iff.mpr ⟨?_,by simp [diff]⟩
    refine cons (sales policy distribute opened) picked.2.2.1 receipts.2.2.2.2.1 rfl ?_
    exact cons (sales policy distribute opened) picked.2.2.2 receipts.2.2.2.2.2.2.2.1 rfl rfl
  simp only [PaymentControl.read,PaymentControl.find,List.find?_cons,diff,decide_false,decide_true]
  exact ⟨rfl,rfl,rfl⟩
end

section
open EscrowPostedExamples.Conditional

theorem triggered :
    ∃ rows, make (escrow policy manager start) [batch fund,batch pay] = some rows ∧
      read rows deposit.ticket "trigger.escrow_id" 0 = none ∧
      read rows trigger.ticket "trigger.escrow_id" 0 = some (.name "order") ∧
      read rows trigger.ticket "trigger.escrow_id" 1 = none := by
  have diff : deposit.ticket ≠ trigger.ticket := different (by decide)
  refine ⟨[⟨deposit.ticket,1,{}⟩,⟨trigger.ticket,1,{trigger := some "order"}⟩],?_,?_⟩
  · refine make_iff.mpr ⟨?_,by simp [diff]⟩
    refine cons (escrow policy manager start) selected.1 steps.1 rfl ?_
    exact cons (escrow policy manager start) selected.2.1 steps.2.1 rfl rfl
  simp only [PaymentControl.read,PaymentControl.find,List.find?_cons,diff,decide_false,decide_true]
  exact ⟨rfl,rfl,rfl⟩
end

end SoraSwap.ProductControlExamples
