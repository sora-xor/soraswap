/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SaleOrigin
import SoraSwap.SalePostedExamples

namespace SoraSwap.SaleOriginExamples
open SalePostedExamples
open MultiSigner (Step)
open SaleOrigin (Close Funded)
open SignerTimeline (Population)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem closing : Close manager paid 10 closed.sales := ⟨by decide +kernel,0,0,true,rfl⟩

/-- The opening ticket table is empty. Both intervals are checked
    independently with the same field mappings and an explicit close. -/
theorem reversed (p : Population) :
    ∃ key b, Funded policy manager start (history p) key b ∧
      b.sale = 0 ∧ b.buyer = 0 ∧ b.paid = amount ∧ b.bought = 4 * 10^27 ∧
      recover.inv.ops = SalePosted.leg 10 manager.factory.account b.buyer b.paid ∧
      returned.ledger.balance 10 b.buyer = paid.ledger.balance 10 b.buyer + b.paid ∧
      ∀ who h w ops flag, ¬ SalePosted.Effect release returned who h (.pay key flag) w ops := by
  obtain ⟨k,b,a,pre,post,origin,prior,⟨row,seen,bound⟩,app,_,_,_,ops,credit,_,never⟩ :=
    SaleOrigin.reversal (l := []) (tail := []) (x := recover) (out := returned.ledger)
      (now := fun _ => 11) (grant := fun _ => true) ready rfl (replay p).1 closing
      (restored p) rfl rfl (by intro h; contradiction) rfl (fun _ => rfl)
  change some closed = some pre at prior
  cases prior
  have entry : paid.tickets k = some row := seen
  have slot : paid.tickets k =
      if k = 1 then some (SaleTickets.Projection.issue terms 0 0 amount) else none := rfl
  rw [slot] at entry
  split at entry
  · cases entry
    subst b
    exact ⟨k,_,origin,rfl,rfl,rfl,rfl,ops,credit,never⟩
  · contradiction

end SoraSwap.SaleOriginExamples
