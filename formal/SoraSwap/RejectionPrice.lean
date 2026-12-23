/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionSource

/-! The fresh settlement has no open meter. Direct gas already
includes the controller record once. A success-only exemption
suppresses the pipeline component on failure. Pricing precedes
limit checks and writes. -/
namespace SoraSwap.RejectionPrice

open RejectionSource (Source)
open RejectionMeter (Work)
open FeeSchedule (Meter amount max64 policy nexus)
open FeeAssessment (Config)
open FeeLimits (Bill)

inductive Result where
  | invalid | free | priced (bill : Bill)
  deriving DecidableEq

def config (x : Source) : Config :=
  ⟨false,x.rate,x.pipelineAsset,0,x.rates,x.currency⟩

def meter (x : Source) (w : Work) (gas : Nat) : Meter := ⟨x.bytes,w.count,gas,0⟩

def enabled (x : Source) :=
  x.exemption != .successOnly && FeeAssessment.enabled (config x) x.intent

def gasFee (x : Source) (m : Meter) :=
  if x.exemption = .successOnly then some 0 else FeeAssessment.gasFee (config x) m x.intent

def plan (x : Source) (w : Work) (gas : Nat) :=
  let m := meter x w gas
  match nexus x.rates m with
  | none => Result.invalid
  | some q =>
    if !(enabled x && gas != 0) && q == 0 then .free else
    match gasFee x m with
    | none => .invalid
    | some g => .priced ⟨x.pipelineAsset,g,x.currency,q⟩

def root (x : Source) (w : Work) (gas : Nat) :=
  FeeDecimal.units x.rates.base + FeeDecimal.units x.rates.perByte * x.bytes +
    FeeDecimal.units x.rates.perInstruction * w.count + FeeDecimal.units x.rates.perGas * gas

variable {x : Source} {w : Work} {q : Nat} {b : Bill}

theorem priced : plan x w q = .priced b ↔
    nexus x.rates (meter x w q) = some b.nexusAmount ∧
    (enabled x ∧ q ≠ 0 ∨ b.nexusAmount ≠ 0) ∧
    gasFee x (meter x w q) = some b.gasAmount ∧ b.gasAsset = x.pipelineAsset ∧
    b.nexusAsset = x.currency := by
  cases b
  unfold plan
  dsimp only
  cases h : nexus x.rates (meter x w q) <;>
    cases g : gasFee x (meter x w q) <;> simp <;> grind

theorem no_charge : plan x w q = .free ↔
    nexus x.rates (meter x w q) = some 0 ∧ (enabled x = false ∨ q = 0) := by
  unfold plan
  dsimp only
  cases h : nexus x.rates (meter x w q) <;>
    cases g : gasFee x (meter x w q) <;> simp <;> grind

theorem root_amount (valid : policy x.rates) (small : q ≤ max64)
    (ok : plan x w q = .priced b) : b.nexusAmount = root x w q ∧
    FeeDecimal.Fits b.nexusAmount := by
  have paid := (priced.mp ok).1
  refine ⟨?_,FeeSchedule.supported valid paid⟩
  have h := ((FeeSchedule.exact valid).mp paid).2.2.2
  simpa [amount,FeeSchedule.gas,meter,Nat.min_eq_right small,root] using h

theorem pipeline_amount (small : q ≤ max64) (ok : plan x w q = .priced b) :
    if enabled x then ∃ rate, x.rate = some rate ∧ rate ≤ max64 ∧
      b.gasAmount = q * rate * 10^28 else b.gasAmount = 0 := by
  have g := (priced.mp ok).2.2.1
  by_cases e : x.exemption = .successOnly
  · simp [gasFee,e] at g
    simp [enabled,e,g]
  · rw [gasFee,ite_eq_right e,FeeAssessment.gas_exact] at g
    simp [FeeAssessment.GasDue,meter,enabled,e,config,Nat.min_eq_right small] at g ⊢
    exact g

theorem sole (skip : x.exemption = .successOnly) (ok : plan x w q = .priced b) :
    b.gasAmount = 0 ∧ 0 < b.nexusAmount := by
  obtain ⟨_,why,g,_⟩ := priced.mp ok
  simp [gasFee,enabled,skip] at g why
  exact ⟨g.symm,Nat.pos_of_ne_zero why⟩

theorem assessed (ok : plan x w q = .priced b) (authority : x.intent.sponsor = none)
    (ordinary : x.exemption = .charged) (covered : FeeLimits.allowed x.intent.limits b = true) :
    FeeAssessment.assess (config x) (meter x w q) x.intent = some b := by
  obtain ⟨n,_,g,h,t⟩ := priced.mp ok
  have r : FeeAssessment.rootFee (config x) (meter x w q) = some b.nexusAmount := n
  simp [gasFee,ordinary] at g
  cases b
  dsimp only at h t g r
  subst_vars
  simp [FeeAssessment.assess,authority,g,r,config,covered] at *

end SoraSwap.RejectionPrice
