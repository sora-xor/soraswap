/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionDelivery
import SoraSwap.FeeCases

/-! Synthetic ordinary Network rejections, measured after business rollback.
The pipeline transfer and Nexus burn draw from the same asset and owner.
All frame sizes and policy inputs here are fixtures. -/
namespace SoraSwap.RejectionCases

open FeeCases (unit rates layout index accept)
open RejectionMeter (Meter Record)
open RejectionSource (Source Fresh Attempt)
open RejectionOutput (Report Terminal)
open RejectionDelivery (Observation outcome inspect Bound)
open RejectionBudget (Origin Detail)
open FeeLimits (Bill)

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def funds : Ledger.State 2 := {FeeCases.before with
  supply := fun _ => 2000 * unit
  balance := fun _ i => if i = 0 then 2000 * unit else 0}

def cap : Bill := ⟨[1],250 * unit,[1],513 * unit⟩
def bill : Bill := ⟨[1],240 * unit,[1],513 * unit⟩
def source : Source := ⟨⟨[1],[2],[3],1,7,1,8⟩,[4],[4],[0],42,512,.charged,
  FeeDraft.recommend {FeeCases.start with gas := some 25} cap,rates,[1],[1],some 2⟩
def fresh : Fresh := ⟨source.owner,7,some [1],some [4],some [4],0,false,true⟩
def controls : RejectionOverlay.Controls :=
  ⟨fresh,⟨false,false,512,292⟩,false,false,true,true,true,false,false,true⟩
def origin : Origin := ⟨1,false,false⟩
def terminal : Terminal :=
  ⟨⟨origin,⟨4448,4968,135,385,385⟩,1,true,true⟩,origin,⟨4448,385,292⟩,
   "rejected","fee refused",true,true,false,true⟩
def unpaid : Terminal := {terminal with sizes := ⟨256,128,0⟩}
def record : Record := ⟨[0],[9],100⟩
def meter : Meter := ⟨some ⟨0,20⟩,some record,100,0,true⟩
def attempt : Attempt := ⟨.ordinary,true,false,7,27,100⟩

-- Seven units of callback work reach the block after the direct meter closes.
def call : Observation 2 :=
  ⟨source,attempt,controls,layout,accept,funds,meter,terminal,
    [.reserve ⟨1000,7,0⟩ record,.vm 20,.close,.vm 7],some 25,[9]⟩

def receipt := RejectionReceipt.make source ⟨0,20⟩ 120 bill
def report : Report 2 :=
  ⟨Ledger.commit accept funds (FeeLedger.ops layout none bill),some record,
    ⟨origin,.original "rejected",some receipt,4583,2⟩,some bill⟩

theorem linked : Bound call report := by
  refine ⟨?_,?_,?_,?_,FeeDraft.ordered cap⟩
  · rfl
  · decide +kernel
  · unfold FeeSchedule.policy FeeDecimal.Valid
    decide +kernel
  · exact ⟨fun _ => rfl,rfl,rfl⟩

theorem actual_receipt : RejectionReceipt.Valid source 292 receipt := by
  exact (RejectionDelivery.retained linked (v := receipt) rfl).choose_spec.2.1

structure Snapshot where
  payer : Nat
  receiver : Nat
  supply : Nat
  paid : Option Bill
  controller : Option Record
  evidence : Option (Nat × Nat × Nat)
  detail : Detail
  bytes : Nat
  deriving DecidableEq

def read (z : Observation 2) :=
  (outcome z).map fun y => Snapshot.mk
    (y.ledger.balance (index [1]) 0) (y.ledger.balance (index [1]) 1)
    (y.ledger.supply (index [1])) y.paid y.controller
    (y.output.receipt.map fun r => (r.gas,r.instructions,r.value)) y.output.detail y.output.bytes

def paid : Snapshot :=
  ⟨1247 * unit,240 * unit,1487 * unit,some bill,some record,
    some (120,0,513 * unit),.original "rejected",4583⟩
def skipped : Snapshot :=
  ⟨2000 * unit,0,2000 * unit,none,none,none,.original "rejected",391⟩

theorem direct :
    read call = some paid ∧ RejectionSource.blockUsed attempt = 134 := by
  decide +kernel

def pinBill : Bill := ⟨[1],728 * unit,[1],513 * unit⟩
def pin : Observation 2 := {call with
  source := {source with intent := FeeDraft.recommend ManifestFees.draft pinBill}
  attempt := {attempt with completed := 264}
  meter := {meter with work := some ⟨1,264⟩}
  trace := [.reserve ⟨1000,7,0⟩ record,.native 1 264,.close]
  cap := none}

theorem registration :
    read pin = some ⟨759 * unit,728 * unit,1487 * unit,some pinBill,some record,
      some (364,1,513 * unit),.original "rejected",4583⟩ ∧
    (outcome pin).any (inspect pin) = true := by
  decide +kernel

def denyBurn : Ledger.Admit 2 := fun _ op =>
  match op.action with
  | .burn .. => false
  | _ => true

theorem atomic :
    (RejectionWrites.pipeline source layout denyBurn funds bill).map
      (fun s => s.balance (index [1]) 1) = some (240 * unit) ∧
    read {call with auth := denyBurn, terminal := unpaid} =
      some {skipped with detail := .original "fee refused"} := by
  decide +kernel

theorem deferred :
    (outcome {call with attempt := {attempt with reason := .deferred}}).isNone = true ∧
    (outcome {call with controls := {controls with deferred := true}}).isNone = true ∧
    (outcome {call with controls := {controls with quotaRejected := true}}).isNone = true := by
  decide +kernel

theorem excluded :
    read {call with attempt := {attempt with effectLimit := true}, terminal := unpaid} =
      some skipped ∧
    RejectionSource.blockUsed {attempt with effectLimit := true} = 134 ∧
    RejectionSource.blockUsed {attempt with reason := .blockLimit} = 7 ∧
    RejectionSource.blockUsed {attempt with reason := .outputLimit} = 134 ∧
    RejectionSource.take .charged {attempt with reason := .internal} (some meter) = .skip ∧
    RejectionSource.take .charged {attempt with reason := .failedPenalty} (some meter) = .skip := by
  decide +kernel

def idle : Observation 2 := {call with
  attempt := {attempt with completed := 0, recordGas := 0}
  meter := {RejectionMeter.start with closed := true}
  terminal := unpaid
  trace := [.close]}

def zero : Observation 2 := {idle with
  meter := {idle.meter with work := some ⟨0,0⟩}
  terminal := terminal
  trace := [.vm 0,.close]}

theorem recorded :
    read idle = some skipped ∧
    read zero = some ⟨1487 * unit,0,1487 * unit,some {bill with gasAmount := 0},none,
      some (0,0,513 * unit),.original "rejected",4583⟩ ∧
    RejectionSource.take .charged attempt none = .skip ∧
    RejectionSource.take .charged attempt (some {meter with closed := false}) = .abort := by
  decide +kernel

def conditional : Observation 2 := {call with source := {source with exemption := .successOnly}}

theorem success_only :
    read conditional = some ⟨1487 * unit,0,1487 * unit,some {bill with gasAmount := 0},some record,
      some (120,0,513 * unit),.original "rejected",4583⟩ ∧
    read {conditional with auth := denyBurn, terminal := unpaid} = some skipped ∧
    read {call with source := {source with exemption := .exempt}, terminal := unpaid} =
      some skipped := by
  decide +kernel

def gasOnly : Observation 2 := {call with
  source := {source with rates := {rates with base := ⟨0,0⟩, perByte := ⟨0,0⟩}}
  terminal := unpaid}

theorem gas_without_burn :
    read gasOnly = some ⟨1760 * unit,240 * unit,2000 * unit,some {bill with nexusAmount := 0},
      some record,none,.original "rejected",391⟩ ∧
    (outcome gasOnly).any (inspect gasOnly) = true := by
  decide +kernel

theorem swapped :
    (outcome {call with terminal := {terminal with origin := {origin with index := 2}}}).isNone = true ∧
    (outcome {call with controls := {controls with overlay := {fresh with worldSpace := 8}}}).isNone = true ∧
    inspect {call with terminal := {terminal with origin := {origin with index := 2}}} report = false ∧
    inspect {call with publicController := [8]} report = false ∧
    inspect {call with terminal := {terminal with sizes := ⟨4448,385,291⟩}} report = false ∧
    inspect {call with attempt := {attempt with recordGas := 99}} report = false := by
  decide +kernel

def budget (width : Nat) : Terminal :=
  {terminal with reservation := {terminal.reservation with
    budget := ⟨width,4968,135,min width 385,min width 385⟩}}

theorem terminal_fit :
    read {call with terminal := budget 385} = some {paid with detail := .omitted, bytes := 520} ∧
    (outcome {call with terminal := budget 384}).isNone = true ∧
    (outcome {call with terminal := {terminal with pending := true}}).isNone = true ∧
    (outcome {call with terminal := {terminal with prepared := false}}).isNone = true := by
  decide +kernel

end SoraSwap.RejectionCases
