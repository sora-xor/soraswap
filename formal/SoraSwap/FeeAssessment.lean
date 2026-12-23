/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeSchedule
import SoraSwap.FeeLimits

/-! Successful authority-paid settlement. The pipeline switch and
Nexus pricing read the same pre-block fee policy. Keep the
two controller readings separate, including when they happen to agree. -/
namespace SoraSwap.FeeAssessment

open SigningFiles (Bytes)
open ManifestFees (Intent Canonical total)
open FeeLimits (Bill find allowed charges)
open FeeSchedule (Meter Rates max64 pipeline gas nexus policy amount)

open ManifestFees (Charge Kind)
open FeeLimits (covers)
open FeeDecimal (Decimal units Valid exceeds)

theorem comparator {ls : List Charge} {k : Kind} {a asset : Bytes} {x y : Decimal}
    (hx : Valid x) (hy : Valid y)
    (found : find ls k = some ⟨k,asset,units y⟩) :
    covers ls ⟨k,a,units x⟩ = true ↔ asset = a ∧ exceeds x y = false := by
  simp [covers,found,← Bool.not_eq_true,FeeDecimal.exceeds_iff hx.1 hy.1]

structure Config where
  skip : Bool
  pipelineRate : Option Nat
  pipelineAsset : Bytes
  pipelineController : Nat
  nexusRates : Rates
  currency : Bytes

def gasMeter (c : Config) (m : Meter) := {m with controller := c.pipelineController}

def enabled (c : Config) (i : Intent) :=
  !c.skip && (find i.limits .pipelineGas).isSome && c.nexusRates.perGas.m == 0

def gasFee (c : Config) (m : Meter) (i : Intent) : Option Nat := do
  if enabled c i then
    let rate ← c.pipelineRate
    if rate ≤ max64 then return pipeline (gasMeter c m) rate else none
  else return 0

def rootFee (c : Config) (m : Meter) :=
  if c.skip then some 0 else nexus c.nexusRates m

def assess (c : Config) (m : Meter) (i : Intent) : Option Bill := do
  if i.sponsor.isSome then none else
  let g ← gasFee c m i
  let n ← rootFee c m
  let b := Bill.mk c.pipelineAsset g c.currency n
  if allowed i.limits b then return b else none

def GasDue (c : Config) (m : Meter) (i : Intent) (q : Nat) :=
  if enabled c i then
    ∃ rate, c.pipelineRate = some rate ∧ rate ≤ max64 ∧
      q = min max64 (m.direct + c.pipelineController) * rate * 10^28
  else q = 0

def RootDue (c : Config) (m : Meter) (q : Nat) :=
  if c.skip then q = 0 else
    m.bytes ≤ max64 ∧ m.instructions ≤ max64 ∧
    FeeDecimal.Supported (FeeDecimal.units c.nexusRates.base) (FeeSchedule.terms c.nexusRates m) ∧
    q = amount c.nexusRates m

structure Accepted (c : Config) (m : Meter) (i : Intent) (b : Bill) : Prop where
  authority : i.sponsor = none
  pipelineId : b.gasAsset = c.pipelineAsset
  nexusId : b.nexusAsset = c.currency
  gasDue : GasDue c m i b.gasAmount
  rootDue : RootDue c m b.nexusAmount
  limits : allowed i.limits b = true

variable {c : Config} {m : Meter} {i : Intent} {b : Bill} {q : Nat}

theorem gas_exact : gasFee c m i = some q ↔ GasDue c m i q := by
  unfold gasFee GasDue
  split
  · cases h : c.pipelineRate <;>
      simp [pipeline,gasMeter,gas] <;> grind
  · simp [eq_comm]

theorem root_exact (valid : policy c.nexusRates) :
    rootFee c m = some q ↔ RootDue c m q := by
  unfold rootFee RootDue
  split
  · simp [eq_comm]
  · exact FeeSchedule.exact valid

theorem exact (valid : policy c.nexusRates) :
    assess c m i = some b ↔ Accepted c m i b := by
  constructor
  · intro ok
    unfold assess at ok
    split at ok
    · contradiction
    rename_i payer
    obtain ⟨g,h,t⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n,k,u⟩ := Option.bind_eq_some_iff.mp t
    dsimp only at u
    split at u
    · cases u
      exact ⟨by simpa using payer,rfl,rfl,gas_exact.mp h,(root_exact valid).mp k,by assumption⟩
    · contradiction
  · rintro ⟨payer,id1,id2,g,n,allow⟩
    rcases b with ⟨ga,v,na,w⟩
    dsimp at id1 id2
    subst ga na
    simp [assess,payer,gas_exact.mpr g,(root_exact valid).mpr n,allow]

theorem covered (valid : policy c.nexusRates) (ok : assess c m i = some b)
    (canonical : Canonical i.limits) (a : Bytes) :
    total a (charges b) ≤ total a i.limits := by
  exact FeeLimits.bounded canonical ((exact valid).mp ok).limits a

theorem zero (valid : policy c.nexusRates) (ok : assess c m i = some b)
    (exempt : c.skip = true) : charges b = [] := by
  have g := ((exact valid).mp ok).gasDue
  have n := ((exact valid).mp ok).rootDue
  simp [GasDue,RootDue,enabled,exempt] at g n
  simp [charges,FeeLimits.row,g,n]

set_option exponentiation.threshold 512 in
theorem representable (ok : assess c m i = some b) (valid : policy c.nexusRates) :
    FeeDecimal.Fits b.gasAmount ∧ FeeDecimal.Fits b.nexusAmount := by
  have z : FeeDecimal.Fits 0 := FeeDecimal.at_scale (d := 0) (n := 0) (by decide) (by decide)
  have g := ((exact valid).mp ok).gasDue
  have n := (root_exact valid).mpr ((exact valid).mp ok).rootDue
  constructor
  · unfold GasDue at g
    split at g
    · obtain ⟨rate,_,le,h⟩ := g
      rw [h]
      exact (FeeSchedule.product (gasMeter c m) le).2.1
    · exact g.symm ▸ z
  · unfold rootFee at n
    split at n
    · exact (Option.some.inj n) ▸ z
    · exact FeeSchedule.supported valid n

theorem exclusive (valid : policy c.nexusRates) (ok : assess c m i = some b)
    (positive : 0 < b.gasAmount) :
    c.skip = false ∧ c.nexusRates.perGas.m = 0 ∧
    b.nexusAmount = FeeDecimal.units c.nexusRates.base +
      FeeDecimal.units c.nexusRates.perByte * m.bytes +
      FeeDecimal.units c.nexusRates.perInstruction * m.instructions := by
  have g := ((exact valid).mp ok).gasDue
  have n := ((exact valid).mp ok).rootDue
  unfold GasDue at g
  split at g
  · rename_i e
    simp [enabled] at e
    simp [RootDue,e.1.1] at n
    exact ⟨e.1.1,e.2,by simp [n.2.2.2,amount,FeeDecimal.units,e.2]⟩
  · omega

end SoraSwap.FeeAssessment
