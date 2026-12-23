/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeDraft
import SoraSwap.FeeDelivery

/-! Synthetic fee scenarios. The byte meter changes after a draft
acquires limits. Only the accepted fee ledger effects are modeled. -/
namespace SoraSwap.FeeCases

open FeeLimits (Bill allowed charges)
open FeeLedger (ops Layout)
open ManifestFees (Intent Charge total)
open FeeDraft (Host quote)
open FeeAssessment (Config assess)
open FeeSchedule (Rates Meter)
open Ledger (State)

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def unit := 10^28
def rates : Rates := ⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩
def config : Config := ⟨false,some 2,[1],0,rates,[1]⟩
def start : Intent := ⟨none,some 5,[]⟩
def real : Meter := ⟨2,0,3,0⟩
def quoted : Bill := ⟨[1],10*unit,[1],3*unit⟩
def request := FeeDraft.recommend start quoted
def finalBill : Bill := ⟨[1],6*unit,[1],3*unit⟩
def before : State 2 := ⟨fun _ => .unlimited,fun _ => 14*unit,
  fun _ i => if i = 0 then 14*unit else 0⟩
def accept : Ledger.Admit 2 := fun _ _ => true

def index : SigningFiles.Bytes → Nat
  | [] => 0
  | x :: xs => 256 * index xs + x.toNat + 1

theorem unique (xs ys : SigningFiles.Bytes) : index xs = index ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [index]
  | cons x xs ih =>
    cases ys with
    | nil => simp [index]
    | cons y ys =>
      rw [index,index,List.cons.injEq,← ih,← UInt8.toNat_inj]
      have := x.toNat_lt
      have := y.toNat_lt
      omega

def layout : Layout 2 := ⟨index,unique,fun i => [i.val.toUInt8],0,1,0,1,0⟩

def host : Host 2 :=
  ⟨fun i => some ⟨if i.limits.isEmpty then 1 else 2,0,5,0⟩,rates,[1],[[1]],
    fun _ => some 2,fun _ => layout,before,fun _ _ => unit⟩

theorem repriced : quote host start = some (request,quoted) := by
  decide +kernel

theorem overlap : assess config real request = some finalBill ∧
    total [1] (charges finalBill) = 9*unit ∧ total [1] request.limits = 13*unit ∧
    FeeFunding.funded (13*unit) unit (13*unit) = false ∧
    FeeFunding.funded (14*unit) unit (13*unit) = true := by
  decide +kernel

theorem reject :
    assess config {real with direct := 6} request = none ∧
    assess {config with currency := [2]} real request = none ∧
    assess {config with pipelineRate := none} real request = none ∧
    assess config real {request with sponsor := some ([2],1)} = none ∧
    assess config real start = none := by
  decide +kernel

theorem storage :
    PinPricing.quote ⟨true,⟨1,0⟩,0,1,0,1,1⟩ = some PinPricing.quantum ∧
    PinPricing.quote ⟨false,⟨1,9⟩,0,1,0,1296000,1⟩ = some PinPricing.quantum ∧
    PinPricing.quote ⟨false,⟨1,9⟩,0,1,0,1295999,1⟩ = some 0 ∧
    PinPricing.quote ⟨true,⟨1,0⟩,1,1,5,5,1⟩ = none ∧
    PinPricing.quote ⟨true,⟨1,0⟩,2^63,8,0,2^63,1⟩ = none := by
  decide +kernel

def after (v : Bill) := Ledger.commit accept before (ops layout none v)

theorem wallet :
    (after finalBill).balance (index [1]) 0 = 5*unit ∧
    (after finalBill).balance (index [1]) 1 = 6*unit ∧
    (after finalBill).supply (index [1]) = 11*unit := by
  decide +kernel

theorem extra :
    let bill := Bill.mk [1] 0 [1] 0
    let paid := Ledger.commit accept before (ops layout (some ⟨[1],unit⟩) bill)
    assess {config with skip := true} real start = some bill ∧
    total [1] start.limits = 0 ∧ paid.balance (index [1]) 0 = 13*unit ∧
    paid.balance (index [1]) 1 = unit ∧ paid.supply (index [1]) = 14*unit := by
  decide +kernel

end SoraSwap.FeeCases
