/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmPosted
import SoraSwap.PostedExamples

/-!
The farm stakes and distributes the same asset. A top-up follows the
first stake by one slot, so that slot has no funded emission. Synthetic
request tags are independent of signer and native execution evidence.
-/
namespace SoraSwap.FarmPostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item allow call selected)
open FarmPosted (Manager signature clean step)
open FarmCalls (commit)
open MultiSigner (Step)
open PostedHistory (batch scan posted lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384

def unit := 10 ^ 28
def venue : FarmCustody.Venue 3 := ⟨1,10,10,unit,by decide,unit⟩
def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 7 * unit else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 6 * unit else if i = 1 then unit else 0⟩

def manager (height : Nat) : Manager 3 :=
  ⟨"farms.farm",venue,opening,fun t => match t.method with
    | "stake" => 4
    | "fund_rewards" => 5
    | "claim" => height
    | _ => 8⟩

def stake : Item :=
  ⟨approve "farms.farm" "stake" (signature .stake).params [("position","alpha"),("amount","2")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def fund : Item :=
  ⟨approve "farms.farm" "fund_rewards" (signature .fund).params [("amount","4")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (4 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def claim : Item :=
  ⟨approve "farms.farm" "claim" (signature .claim).params [("position","alpha")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted (2 * unit))],
   [⟨10,.transfer 1 0 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def unstake : Item :=
  ⟨approve "farms.farm" "unstake" (signature .unstake).params [("position","alpha"),("amount","2")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.param "amount")],
   [⟨10,.transfer 1 0 (2 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def items := [stake,fund,claim,unstake]
def policy := PostedExamples.policy items
def payOnly : Ledger.Admit 3 := fun l o => decide (l.balance 10 1 = 7 * unit ∧ o.asset = 10)
def first := call stake
def deposit := call fund
def pay := call claim payOnly
def exitCall := call unstake
def failed := call claim (fun _ _ => false)

theorem picked :
    lookup policy (batch first) = some stake.approval ∧
    lookup policy (batch deposit) = some fund.approval ∧
    lookup policy (batch pay) = some claim.approval ∧
    lookup policy (batch exitCall) = some unstake.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _)),
    selected distinct (.tail _ (.tail _ (.head _))) payOnly,
    selected distinct (.tail _ (.tail _ (.tail _ (.head _))))⟩

def start := FarmCalls.initial opening 3
def staked := commit venue start ⟨4,0,allow,.stake "alpha" (2 * unit)⟩
def funded := commit venue staked ⟨5,0,allow,.fundRewards (4 * unit)⟩
def paid := commit venue funded ⟨7,0,payOnly,.claim "alpha"⟩
def final := commit venue paid ⟨8,0,allow,.unstake "alpha" (2 * unit)⟩

theorem values :
    FarmPosted.route (batch first).name = some .stake ∧
    FarmPosted.route (batch deposit).name = some .fund ∧
    FarmPosted.route (batch pay).name = some .claim ∧
    FarmPosted.route (batch exitCall).name = some .unstake ∧
    FarmPosted.read stake.approval.ticket .stake = some (.stake "alpha" (2 * unit)) ∧
    FarmPosted.read fund.approval.ticket .fund = some (.fundRewards (4 * unit)) ∧
    FarmPosted.read claim.approval.ticket .claim = some (.claim "alpha") ∧
    FarmPosted.read unstake.approval.ticket .unstake = some (.unstake "alpha" (2 * unit)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem moves :
    step policy (manager 7) (clean start) (batch first) = some (clean staked) ∧
    step policy (manager 7) (clean staked) (batch deposit) = some (clean funded) ∧
    step policy (manager 7) (clean funded) (batch pay) = some (clean paid) ∧
    step policy (manager 7) (clean paid) (batch exitCall) = some (clean final) := by
  obtain ⟨r1,r2,r3,r4,v1,v2,v3,v4⟩ := values
  simp only [step,picked.1,picked.2.1,picked.2.2.1,picked.2.2.2,Option.bind_eq_bind,Option.bind_some,
    r1,r2,r3,r4,v1,v2,v3,v4]
  exact ⟨rfl,rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 3) :=
  [.invoke first,.invoke deposit,.invoke failed,.invoke pay,.invoke exitCall]

theorem replay (p : Population) :
    scan (step policy (manager 7)) (clean start) (posted opening (history p)) = some (clean final) ∧
    MultiSigner.ledger opening (history p) = final.ledger := by
  have list : posted opening (history p) =
      [batch first,batch deposit,batch pay,batch exitCall] := rfl
  refine ⟨?_,rfl⟩
  simp only [list,scan,moves.1,moves.2.1,moves.2.2.1,moves.2.2.2,Option.bind_some]

theorem checked (p : Population) :
    FarmPosted.Checked policy (manager 7) start (history p) (clean final) :=
  FarmPosted.verified (FarmPosted.initial _ _) (replay p).1

theorem amounts :
    funded.farm.budget = 4 * unit ∧ paid.totals.distributed = 2 * unit ∧
    final.farm.budget = unit ∧ final.totals.stake = 0 ∧
    FarmLedger.unpaid final.farm.index (FarmCustody.book (FarmCalls.rows final.positions)) = unit ∧
    final.ledger.balance 10 1 = 3 * unit ∧ final.ledger.balance 10 0 = 4 * unit ∧
    final.ledger.supply 10 = 7 * unit ∧ FarmCalls.address final.positions "alpha" = some (0,0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refusals :
    Ledger.run failed.inv.auth funded.ledger failed.inv.ops = none ∧
    step policy (manager 6) (clean funded) (batch pay) = none ∧
    step policy (manager 4) (clean funded) (batch pay) = none ∧
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    step policy (manager 7) (clean paid) (batch pay) = none ∧
    step policy {manager 7 with address := "other"} (clean start) (batch first) = none := by
  obtain ⟨r1,_,r3,_,v1,_,v3,_⟩ := values
  simp only [step,picked.1,picked.2.2.1,Option.bind_eq_bind,Option.bind_some,r1,v1,r3,v3]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.FarmPostedExamples
