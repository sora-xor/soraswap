/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorHistory
import SoraSwap.SponsorRejection

/-! Derive combined transaction coverage from the observed quote meter,
using the same fee assets, rates and signed component selection. The
quote bounds both gas readings, which may differ on a successful call.
This argument only uses a quote whose two components were repriced. -/
namespace SoraSwap.SponsorQuote

open RejectionSource (Source)
open SponsorReceipt (price request Selection)
open SponsorAdmission (covered)
open FeeSchedule (Meter Rates max64 gas amount)
open FeeLimits (Bill)
open FeeAssessment (Config GasDue RootDue)
open SponsorHistory (Row Verified)
open SponsorPayment (Host Store)
open SponsorSettlement (Result)

def Bounds (q m : Meter) (controller : Nat) :=
  m.bytes ≤ q.bytes ∧ m.instructions ≤ q.instructions ∧ gas m ≤ gas q ∧
    min max64 (m.direct + controller) ≤ gas q

def estimate (x : Source) (q : Meter) := price x false q.controller q

def Under (q b : Bill) :=
  b.gasAsset = q.gasAsset ∧ b.nexusAsset = q.nexusAsset ∧
  b.gasAmount ≤ q.gasAmount ∧ b.nexusAmount ≤ q.nexusAmount

variable {q m : Meter} {x : Source} {quote b : Bill} {controller : Nat}

theorem components (h : Under quote b) : covered quote b = true := by
  rw [covered,FeeLimits.both]
  obtain ⟨g,n,lg,ln⟩ := h
  unfold FeeDraft.components FeeLimits.row
  split <;> split <;> simp [FeeLimits.find,List.find?] <;> grind

theorem monotone (r : Rates) (bounded : Bounds q m controller) :
    amount r m ≤ amount r q := by
  obtain ⟨size,count,cost,_⟩ := bounded
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _)
    (Nat.mul_le_mul_left _ count)) (Nat.mul_le_mul_left _ cost)

def cfg (x : Source) (skip : Bool) (controller : Nat) : Config :=
  ⟨skip,x.rate,x.pipelineAsset,controller,x.rates,x.currency⟩

theorem pipeline {skip : Bool} {g k : Nat}
    (a : GasDue (cfg x false q.controller) q x.intent k)
    (p : GasDue (cfg x skip controller) m x.intent g)
    (bounded : min max64 (m.direct + controller) ≤ gas q) : g ≤ k := by
  unfold GasDue at a p
  split at p
  · rename_i enabled
    have regular : FeeAssessment.enabled (cfg x false q.controller) x.intent := by
      simp [FeeAssessment.enabled,cfg] at enabled ⊢; grind
    rw [ite_eq_left regular] at a
    obtain ⟨rate,got,_,rfl⟩ := p
    obtain ⟨rate',used,_,rfl⟩ := a
    have eq : rate = rate' := Option.some.inj (got.symm.trans used)
    subst rate'
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bounded)
  · simp [p]

theorem successful {skip : Bool} (policy : FeeSchedule.policy x.rates)
    (priced : estimate x q = some quote)
    (actual : price x skip controller m = some b) (bounded : Bounds q m controller) :
    covered quote b := by
  obtain ⟨g₁,n₁,a,r,_⟩ := (SponsorReceipt.assessment policy).mp priced
  obtain ⟨g₂,n₂,p,t,_⟩ := (SponsorReceipt.assessment policy).mp actual
  apply components
  refine ⟨g₂.trans g₁.symm,n₂.trans n₁.symm,pipeline a p bounded.2.2.2,?_⟩
  simp [RootDue] at r t
  have le := monotone x.rates bounded
  split at t <;> grind

theorem failed {work : RejectionMeter.Work} {g : Nat} (policy : FeeSchedule.policy x.rates)
    (priced : estimate x q = some quote)
    (actual : RejectionPrice.plan x work g = .priced b)
    (bounded : Bounds q (RejectionPrice.meter x work g) 0) : covered quote b := by
  obtain ⟨g₁,n₁,a,r,_⟩ := (SponsorReceipt.assessment policy).mp priced
  obtain ⟨root,_,gasPrice,asset,other⟩ := RejectionPrice.priced.mp actual
  apply components
  refine ⟨asset.trans g₁.symm,other.trans n₁.symm,?_,?_⟩
  · unfold RejectionPrice.gasFee at gasPrice
    split at gasPrice
    · rw [← Option.some.inj gasPrice]; exact Nat.zero_le _
    · exact pipeline (x := x) (skip := false) (q := q) (m := RejectionPrice.meter x work g)
        (controller := 0) a (FeeAssessment.gas_exact.mp gasPrice) bounded.2.2.2
  · simp [RootDue] at r
    rw [((FeeSchedule.exact policy).mp root).2.2.2,r.2.2.2]
    exact monotone _ bounded

variable {n : Nat} {h : Host n} {d : Selection} {s : Store n} {y : Result n}
  {ps : List SigningFiles.Bytes} {admission : SponsorPolicy.Policy} {snapshot : SponsorCapacity.Book}

structure Quoted (h : Host n) (x : Source) (d : Selection) (admission : SponsorPolicy.Policy)
    (snapshot : SponsorCapacity.Book) (q : Meter) (quote : Bill) : Prop where
  policy : FeeSchedule.policy x.rates
  canonical : ManifestFees.Canonical x.intent.limits
  priced : estimate x q = some quote
  accepted : SponsorAdmission.accepts admission h.terms (request x d) snapshot quote

theorem delivered {r : RejectionWrites.Preparation} {skip : Bool}
    (ok : Quoted h x d admission snapshot q quote) (mem : d.program ∈ ps)
    (done : SponsorSettlement.success h x d s r m skip controller = some y)
    (bounded : Bounds q m controller) :
    Verified h.layout ps s ⟨h,request x d,admission,snapshot,quote,y.bill⟩ y.store := by
  obtain ⟨paid,price⟩ := SponsorSettlement.completed done ok.policy
  exact ⟨rfl,mem,ok.canonical,ok.accepted,successful ok.policy ok.priced price bounded,paid.paid⟩

theorem rejection {c : SponsorRejection.Context n} {w : RejectionMeter.Work} {g : Nat}
    (ok : Quoted (SponsorRejection.host c) c.input.source c.choice admission snapshot q quote)
    (mem : c.choice.program ∈ ps) (paid : SponsorRejection.Applied c y w g)
    (bounded : Bounds q (RejectionPrice.meter c.input.source w g) 0) :
    Verified c.input.layout ps (SponsorRejection.before c)
      ⟨SponsorRejection.host c,request c.input.source c.choice,admission,snapshot,quote,y.bill⟩ y.store := by
  exact ⟨rfl,mem,ok.canonical,ok.accepted,failed ok.policy ok.priced paid.price bounded,
    paid.completion.paid⟩

end SoraSwap.SponsorQuote
