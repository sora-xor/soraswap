/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xIntent
import SoraSwap.AssetPermitExamples

/-!
One synthetic hub with whole-token precision and ten percent fees. Use
the closing ledger and reserve book of each call to price the next one.
The HTTP fixtures supply a directory and approvals, with host admission
enabled for every line.
-/
namespace SoraSwap.N3xIntentExamples

open N3xIntent
open N3xExecution.Projection
open AssetPermitExamples (approve network users resolve run instantiate)
open AssetPermit (Approval Issued)
open AssetSignatures (all)

set_option exponentiation.threshold 512

def units (n : Nat) := n * 10^28

def cfg : Config 3 where
  hub := ⟨⟨units 1,units 1,units 1,units 1,by decide⟩,10,11,12,13,1,fun _ => 0⟩
  owner := 0
  target := ⟨2500,2500,5000,by decide⟩
  mintBps := 1000
  redeemBps := 1000
  mintBound := by decide
  redeemBound := by decide

def ctx : Context 3 := ⟨0,true,true,fun _ => true,fun _ _ => true⟩

def opening : Ledger.State 3 where
  policy asset := if asset = 13 then .unlimited else .closed
  supply asset := if asset = 10 ∨ asset = 11 then units 10 else if asset = 12 then units 20 else 0
  balance asset who := if who = 0 then
    if asset = 10 ∨ asset = 11 then units 10 else if asset = 12 then units 20 else 0
    else 0

def deposit (out : Nat) : Approval 3 :=
  approve "n3x.n3x_hub" "deposit_and_mint"
    [⟨"usdt_in",.quantity⟩,⟨"usdc_in",.quantity⟩,⟨"kusd_in",.quantity⟩]
    [("kusd_in","20"),("usdt_in","10"),("usdc_in","10")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "usdt_in"),
     .transfer (.fixed 11) .authority (.fixed 1) (.param "usdc_in"),
     .transfer (.fixed 12) .authority (.fixed 1) (.param "kusd_in"),
     .mint (.fixed 13) .authority (.quoted (units out))]

def burn : Approval 3 :=
  approve "n3x.n3x_hub" "burn_and_redeem" [⟨"n3x_amount",.quantity⟩] [("n3x_amount","36")]
    [.burn (.fixed 13) .authority (.param "n3x_amount"),
     .transfer (.fixed 10) (.fixed 1) .authority (.quoted (units 9)),
     .transfer (.fixed 11) (.fixed 1) .authority (.quoted (units 9)),
     .transfer (.fixed 12) (.fixed 1) .authority (.quoted (units 17))]

def claim (recipient : AssetInstruction.Account 3) : Approval 3 :=
  approve "n3x.n3x_hub" "claim_fees" [⟨"recipient",.account⟩] [("recipient","treasury")]
    [.transfer (.fixed 10) (.fixed 1) recipient (.quoted (units 1)),
     .transfer (.fixed 11) (.fixed 1) recipient (.quoted (units 1)),
     .transfer (.fixed 12) (.fixed 1) recipient (.quoted (units 3))]

def mintedPlan := depositPlan cfg emptyBook ctx.actor (units 10) (units 10) (units 20)
def burnedPlan := burnPlan cfg mintedPlan.book ctx.actor (units 36)
def paidPlan := claimPlan cfg.hub burnedPlan.book 2

def mintedLedger := Ledger.commit ctx.auth opening mintedPlan.ops
def burnedLedger := Ledger.commit ctx.auth mintedLedger burnedPlan.ops
def paidLedger := Ledger.commit ctx.auth burnedLedger paidPlan.ops

def accept (d : Snapshot 3) (a : Approval 3) :=
  review network users all resolve (fun _ => d) a

structure Applied (d : Snapshot 3) (a : Approval 3) (r : Route) (i : Input 3) (p : Plan 3)
    (s z : Ledger.State 3) : Prop where
  approved : accept d a = true
  issued : Issued network users all resolve [a] a.ticket.key a.ticket.request p.ops a
  quote : Priced d r users resolve a.ticket i p
  settled : Settlement d i p s z

private theorem applyPlan {d : Snapshot 3} {a : Approval 3} {r : Route} {i : Input 3} {p : Plan 3}
    {s z : Ledger.State 3} (name : a.ticket.signature.root = r.name)
    (order : run a = some p.ops) (quoted : price d r users resolve a.ticket = some (i,p))
    (ran : Ledger.run d.ctx.auth s p.ops = some z) : Applied d a r i p s z := by
  have accepted : accept d a = true := by
    simp [accept,review,name,named,quoted,← AssetPermitExamples.singleton,order]
  unfold run AssetPermitExamples.check at order
  obtain ⟨b,issued⟩ := AssetPermit.permits_iff.mp order
  cases List.mem_singleton.mp issued.record.1
  exact ⟨accepted,issued,priced quoted,(priced quoted).settled ran⟩

theorem funded :
    Applied ⟨cfg,ctx,emptyBook⟩ (deposit 36) .deposit (.deposit (units 10) (units 10) (units 20))
      mintedPlan opening mintedLedger := by
  refine applyPlan rfl ?_ rfl rfl
  unfold deposit
  rw [instantiate] <;> decide +kernel

theorem redeemed :
    Applied ⟨cfg,ctx,mintedPlan.book⟩ burn .burn (.burn (units 36))
      burnedPlan mintedLedger burnedLedger := by
  refine applyPlan rfl ?_ rfl rfl
  unfold burn
  rw [instantiate] <;> decide +kernel

theorem fees :
    Applied ⟨cfg,ctx,burnedPlan.book⟩ (claim (.param "recipient")) .claim (.claimFees 2)
      paidPlan burnedLedger paidLedger := by
  refine applyPlan rfl ?_ rfl rfl
  unfold claim
  rw [instantiate] <;> decide +kernel

theorem reconciled :
    N3xExecution.Invariant cfg paidPlan.book paidLedger (units 5) ∧
    mintedLedger.supply 13 = units 36 ∧ paidLedger.supply 13 = 0 ∧
    paidLedger.balance 10 0 = units 9 ∧ paidLedger.balance 11 0 = units 9 ∧
    paidLedger.balance 12 0 = units 17 ∧ paidLedger.balance 10 2 = units 1 ∧
    paidLedger.balance 11 2 = units 1 ∧ paidLedger.balance 12 2 = units 3 ∧
    reserves paidPlan.book = 0 := by
  have initial : N3xExecution.Invariant cfg emptyBook opening 0 :=
    N3xExecution.start rfl (fun _ => rfl)
  have afterMint := funded.settled.advances 0 initial
  have afterBurn := redeemed.settled.advances _ afterMint
  exact ⟨fees.settled.advances _ afterBurn,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Both erroneous templates compile against the signed fields. Independent
    review catches the wrong mint, a redirected claim and a repeated claim. -/
theorem refused :
    accept ⟨cfg,ctx,emptyBook⟩ (deposit 37) = false ∧
    accept ⟨cfg,ctx,burnedPlan.book⟩ (claim .authority) = false ∧
    accept ⟨cfg,ctx,paidPlan.book⟩ (claim (.param "recipient")) = false ∧
    accept ⟨cfg,{ctx with actor := 2},emptyBook⟩ (deposit 36) = false := by
  have wrongMint : run (deposit 37) = some
      (N3xLedger.send cfg.hub 0 1 (units 10) (units 10) (units 20) ++ [⟨13,.mint 0 (units 37)⟩]) := by
    unfold deposit
    rw [instantiate] <;> decide +kernel
  have wrongTo : run (claim .authority) = some
      (N3xLedger.send cfg.hub 1 0 (units 1) (units 1) (units 3)) := by
    unfold claim
    rw [instantiate] <;> decide +kernel
  have goodTo : run (claim (.param "recipient")) = some paidPlan.ops := by
    unfold run AssetPermitExamples.check
    exact AssetPermit.permits_iff.mpr ⟨_,fees.issued⟩
  have goodMint : run (deposit 36) = some mintedPlan.ops := by
    unfold run AssetPermitExamples.check
    exact AssetPermit.permits_iff.mpr ⟨_,funded.issued⟩
  simp only [accept,review,← AssetPermitExamples.singleton,wrongMint,wrongTo,goodTo,goodMint]
  decide +kernel

def denyMint : Context 3 :=
  { ctx with auth := fun _ o => decide (o.asset ≠ 13) }

/-- The approval still matches. Denying the final mint rolls back all
    three preceding transfers and the proposed reserve update. -/
theorem denied :
    accept ⟨cfg,denyMint,emptyBook⟩ (deposit 36) = true ∧
    ∃ mid, Ledger.run denyMint.auth opening
      (N3xLedger.send cfg.hub 0 1 (units 10) (units 10) (units 20)) = some mid ∧
      mid.balance 12 1 = units 20 ∧
      Ledger.step denyMint.auth mid ⟨13,.mint 0 (units 36)⟩ = none ∧
      commit cfg denyMint emptyBook opening (.deposit (units 10) (units 10) (units 20)) =
        (⟨emptyBook,[],none⟩,opening) := by
  have ordered := AssetPermit.compile_iff.mpr ⟨funded.issued.valid,funded.issued.issued⟩
  have ready : price ⟨cfg,denyMint,emptyBook⟩ .deposit users resolve (deposit 36).ticket =
      some (.deposit (units 10) (units 10) (units 20),mintedPlan) := rfl
  have name : (deposit 36).ticket.signature.root = Route.deposit.name := rfl
  refine ⟨by simp [accept,review,name,named,ordered,ready],_,rfl,rfl,rfl,?_⟩
  exact (N3xExecution.rollback (priced ready).prepared (right := [])
    (left := N3xLedger.send cfg.hub 0 1 (units 10) (units 10) (units 20))
    (op := ⟨13,.mint 0 (units 36)⟩) rfl rfl rfl).2

end SoraSwap.N3xIntentExamples
