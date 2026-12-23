/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorPayment
import SoraSwap.RejectionWrites

/-! A sponsored receipt names the selected program and revision.
A body signed for an account debit cannot authorize this constructor.
The receipt witnesses only the Nexus component. -/
namespace SoraSwap.SponsorReceipt

open SigningFiles (Bytes)
open RejectionSource (Source)
open RejectionReceipt (Receipt arithmetic)
open FeeLimits (Bill covers allowed)
open SponsorPolicy (Request Op)
open FeeSchedule (Meter nexus gas)
open FeeAssessment (Config)
open ManifestFees (Intent)

structure Selection where
  program : Bytes
  revision : Nat
  ops : List Op

def request (x : Source) (d : Selection) : Request :=
  ⟨d.program,d.revision,x.authority,x.height,some x.owner.space,x.intent,d.ops⟩

def selected (x : Source) (d : Selection) :=
  x.intent.sponsor == some (d.program,d.revision)

def make (x : Source) (d : Selection) (m : Meter) (b : Bill) : Receipt :=
  {RejectionReceipt.make x ⟨m.instructions,m.direct⟩ (gas m) b with
    payer := .program d.program
    revision := some d.revision}

def issue (x : Source) (d : Selection) (m : Meter) (b : Bill) :=
  if b.nexusAmount = 0 then none else some (make x d m b)

def validate (x : Source) (size : Nat) (r : Receipt) :=
  r.version == 2 && r.entry == x.entry && r.height == x.height && x.height != 0 &&
  r.value != 0 && r.lease.isNone && r.burn && decide (size ≤ RejectionBudget.portable) &&
  (x.intent.sponsor.any fun (p,v) => r.payer == .program p && r.revision == some v) &&
  covers x.intent.limits ⟨.nexus,r.asset,r.value⟩ && r.bytes == x.bytes && arithmetic r

def Valid (x : Source) (size : Nat) (r : Receipt) :=
  r.version = 2 ∧ r.entry = x.entry ∧ r.height = x.height ∧ 0 < x.height ∧
  0 < r.value ∧ r.lease = none ∧ r.burn = true ∧ size ≤ RejectionBudget.portable ∧
  (∃ p v, x.intent.sponsor = some (p,v) ∧ r.payer = .program p ∧ r.revision = some v) ∧
  covers x.intent.limits ⟨.nexus,r.asset,r.value⟩ = true ∧ r.bytes = x.bytes ∧
  FeeDecimal.Supported (FeeDecimal.units r.rates.base)
    (FeeSchedule.terms r.rates (RejectionReceipt.metering r)) ∧
  r.value = FeeSchedule.amount r.rates (RejectionReceipt.metering r)

variable {x : Source} {d : Selection} {m : Meter} {b : Bill} {r : Receipt} {size : Nat}

theorem exact : validate x size r = true ↔ Valid x size r := by
  simp [validate,Valid,Option.any_eq_true,RejectionReceipt.arithmetic,
    FeeDecimal.wide_iff,FeeSchedule.formula,Nat.pos_iff_ne_zero,and_assoc]

theorem exclusive (ok : validate x size r) : RejectionReceipt.validate x size r = false := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨p,v,h,_⟩,_⟩ := exact.mp ok
  simp [RejectionReceipt.validate,h]

theorem fields (ok : issue x d m b = some r) :
    0 < b.nexusAmount ∧ r.payer = .program d.program ∧ r.revision = some d.revision ∧
    r.space = x.owner.space ∧ r.lane = x.owner.lane ∧ r.rates = x.rates ∧
    r.instructions = m.instructions ∧ r.gas = gas m ∧ r.asset = b.nexusAsset ∧
    r.value = b.nexusAmount := by
  simp [issue] at ok
  obtain ⟨amount,rfl⟩ := ok
  exact ⟨Nat.pos_of_ne_zero amount,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem valid (auth : selected x d) (rates : FeeSchedule.policy x.rates)
    (price : nexus x.rates m = some b.nexusAmount) (bytes : m.bytes = x.bytes)
    (covered : allowed x.intent.limits b) (height : 0 < x.height)
    (small : size ≤ RejectionBudget.portable) (ok : issue x d m b = some r) :
    validate x size r = true := by
  have cost := ((FeeSchedule.exact rates).mp price).2.2
  have pay : covers x.intent.limits ⟨.nexus,b.nexusAsset,b.nexusAmount⟩ := by
    rw [FeeLimits.allowed,FeeLimits.charges,List.all_append,Bool.and_eq_true] at covered
    have root := covered.2
    simpa [FeeLimits.row,Nat.ne_of_gt (fields ok).1] using root
  have present := (fields ok).1
  simp only [issue,ite_eq_right (Nat.ne_of_gt present),Option.some.injEq] at ok
  subst r
  refine exact.mpr ⟨rfl,rfl,rfl,height,present,rfl,rfl,small,
    ⟨_,_,beq_iff_eq.mp auth,rfl,rfl⟩,pay,rfl,?_⟩
  simpa [RejectionReceipt.metering,make,RejectionReceipt.make,FeeSchedule.terms,
    FeeSchedule.amount,gas,bytes,Nat.min_assoc] using cost

def price (x : Source) (skip : Bool) (controller : Nat) (m : Meter) :=
  let cfg : Config := ⟨skip,x.rate,x.pipelineAsset,controller,x.rates,x.currency⟩
  FeeAssessment.assess cfg m {x.intent with sponsor := none}

theorem assessment {skip : Bool} {controller : Nat} (policy : FeeSchedule.policy x.rates) :
    price x skip controller m = some b ↔
    let cfg : Config := ⟨skip,x.rate,x.pipelineAsset,controller,x.rates,x.currency⟩
    b.gasAsset = x.pipelineAsset ∧ b.nexusAsset = x.currency ∧
    FeeAssessment.GasDue cfg m x.intent b.gasAmount ∧
    FeeAssessment.RootDue cfg m b.nexusAmount ∧ allowed x.intent.limits b := by
  rw [price,FeeAssessment.exact policy]
  constructor
  · intro h
    exact ⟨h.pipelineId,h.nexusId,h.gasDue,h.rootDue,h.limits⟩
  · rintro ⟨a,c,g,q,k⟩
    exact ⟨rfl,a,c,g,q,k⟩

theorem root {skip : Bool} {controller : Nat} (policy : FeeSchedule.policy x.rates)
    (priced : price x skip controller m = some b) (ok : issue x d m b = some r) :
    skip = false ∧ nexus x.rates m = some b.nexusAmount := by
  have amount := (fields ok).1
  have h := (assessment policy |>.mp priced).2.2.2.1
  cases skip
  · exact ⟨rfl,(FeeSchedule.exact policy).mpr h⟩
  · simp [FeeAssessment.RootDue] at h; omega

end SoraSwap.SponsorReceipt
