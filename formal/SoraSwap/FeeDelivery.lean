/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeOwner
import SoraSwap.FeeAssessment
import SoraSwap.PinPricing
import SoraSwap.FeeBrowser
import SoraSwap.ManifestReceipt

/-! From a signed payload to the fee movements of one successful ordinary
transaction. The codecs, validated native inputs, scope resolution and
actual ledger trace are observations. The browser state here starts
after the contract body. Registration includes the storage payment. -/
namespace SoraSwap.FeeDelivery

open SigningFiles (Bytes)
open FeeSchedule (pinMeter callMeter policy Meter)
open FeeLimits (Bill)
open FeeAssessment (assess Accepted Config)
open FeeLedger (Layout Owned Storage ops)
open FeeOwner (Effects)
open Ledger (Admit State run)
open ManifestSigning (Job Post Tools Payload)
open ManifestFees (Quote Canonical)
open SigningBoundary (Seed)
open BrowserSubmission (Delivery)

structure Frame where
  payload : Bytes
  witness : Bytes

def metered (f : Frame) := f.payload.length + f.witness.length

def width (f : Frame) := metered f ≤ FeeSchedule.max64

inductive Class where
  | hot | warm | cold

structure Manifest where
  bytes : Nat
  replicas : Nat
  retention : Nat
  tier : Class

structure PinHost where
  frame : Payload → Seed → Frame
  decode : Bytes → Option Manifest
  blockMillis : Nat
  settlement : Nat
  byteBilling : Bool
  tariff : Class → FeeDecimal.Decimal
  currency : Bytes
  controller : Nat

def tariff (h : PinHost) (x : Manifest) : PinPricing.Plan :=
  ⟨h.byteBilling,h.tariff x.tier,x.bytes,x.replicas,h.blockMillis / 1000,x.retention,h.settlement⟩

def pin (h : PinHost) (post : Post) :=
  pinMeter (metered (h.frame post.payload post.witness))
    post.payload.registration.manifest.length h.controller

def suitable (h : PinHost) (x : Manifest) :=
  FeeDecimal.Valid (h.tariff x.tier) ∧ 0 < FeeDecimal.units (h.tariff x.tier) ∧
  0 < h.settlement ∧ h.blockMillis ≤ FeeSchedule.max64

structure CallHost where
  frame : Bytes → Seed → Frame
  direct : Nat
  controller : Nat

def call (h : CallHost) (payload : Bytes) (witness : Seed) :=
  callMeter (metered (h.frame payload witness)) h.direct h.controller

variable {n : Nat} {l : Layout n} {s u : State n} {auth : Admit n} {cfg : Config} {b : Bill}
    {j : Job} {q : Quote} {post : Post} {tools : Tools} {k : Seed} {file : Bytes}
    {h : PinHost} {x : Manifest} {v : Nat}

structure Registration (h : PinHost) (j : Job) (post : Post) (x : Manifest) (v : Nat)
    (cfg : Config) (b : Bill) (l : Layout n) (s u : State n) (auth : Admit n) : Prop where
  schedule : suitable h x
  canonical : h.decode j.pin.manifest = some x
  priced : PinPricing.quote (tariff h x) = some v
  measured : width (h.frame post.payload post.witness)
  valid : policy cfg.nexusRates
  charged : assess cfg (pin h post) post.payload.fee = some b
  payer : Owned l post.payload.registration.authority (some ⟨h.currency,v⟩)
  moved : run auth s (ops l (some ⟨h.currency,v⟩) b) = some u

structure Published (h : PinHost) (j : Job) (post : Post) (q : Quote) (x : Manifest) (v : Nat)
    (cfg : Config) (b : Bill) (l : Layout n) (s u : State n) : Prop where
  payload : post.payload = ⟨j.pin,q.intent⟩
  signed : ManifestFees.Authorized j.pin.authority q
  gas : FeeSchedule.gas (pin h post) =
    min FeeSchedule.max64 (200 + j.pin.manifest.length + h.controller)
  arithmetic : PinPricing.Admissible (tariff h x) ∧ PinPricing.cost (tariff h x) = v
  minimum : h.byteBilling = true → PinPricing.quantum ≤ v
  checked : Accepted cfg (pin h post) q.intent b
  effects : Effects l j.pin.authority (some ⟨h.currency,v⟩) b q.components s u

theorem publication (sent : ManifestSigning.submit tools j file q = some post)
    (live : Registration h j post x v cfg b l s u auth) :
    Published h j post q x v cfg b l s u := by
  obtain ⟨_,_,reg⟩ := ManifestSigning.submitted.mp sent
  obtain ⟨ok,_,_,payload,_⟩ := ManifestSigning.accepted reg
  have check := (FeeAssessment.exact live.valid).mp live.charged
  have payer := live.payer
  rw [payload] at check payer
  have allow := check.limits
  change FeeLimits.allowed q.intent.limits b = true at allow
  rw [ok.1] at allow
  exact ⟨payload,ok,by rw [pin,FeeSchedule.pin_gas,payload],PinPricing.exact.mp live.priced,
    fun bill => PinPricing.minimum live.priced bill live.schedule.2.1,check,
    FeeOwner.effects live.moved payer ok.2.1 allow⟩

theorem guarded {a : KeyCustody.Staged} {o : ManifestReceipt.Output}
    (link : ManifestReceipt.Linked tools j q post k a o)
    (live : Registration h j post x v cfg b l s u auth) :
    ManifestReceipt.Protected k o ∧ ManifestSigning.Bound tools j.pin k ∧
    Published h j post q x v cfg b l s u := by
  exact ⟨link.guards,link.authority,publication
    (ManifestSigning.submitted.mpr ⟨k,link.file,link.sent⟩) live⟩

variable {c : SignedCalls.Context} {p : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
    {ticket : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String} {image fee : Bytes}
    {args : Option Bytes} {ch : CallHost}

def authority (d : Delivery c) := (CallPayload.restore d.exchange.draft.payload).authority

def meter (ch : CallHost) (d : Delivery c) :=
  call ch d.exchange.draft.payload (EdPublic.derive c.sk)

structure Contract (ch : CallHost) (d : Delivery c) (cfg : Config) (b : Bill)
    (l : Layout n) (s u : State n) (auth : Admit n) : Prop where
  measured : width (ch.frame d.exchange.draft.payload (EdPublic.derive c.sk))
  valid : policy cfg.nexusRates
  charged : assess cfg (meter ch d) (FeeBrowser.decoded d.exchange.draft.payload) = some b
  payer : Owned l (authority d) none
  moved : run auth s (ops l none b) = some u

theorem browser (signed : PayloadReceipt.Signed p chain d ticket vs sig image args fee)
    (live : Contract ch d cfg b l s u auth) :
    authority d = AccountHeader.identifier (EdPublic.derive c.sk).val ∧
    FeeBrowser.Authentic d.prep.stable.fee ∧
    Accepted cfg (meter ch d) (FeeBrowser.decoded d.exchange.localPayload) b ∧
    Effects l (authority d) none b (FeeBrowser.limits d.prep.stable.fee) s u := by
  obtain ⟨limit,same,good,canonical⟩ := FeeBrowser.recover signed
  have check := (FeeAssessment.exact live.valid).mp live.charged
  have effects := FeeOwner.effects live.moved live.payer canonical check.limits
  rw [limit] at effects
  rw [same]
  exact ⟨by rw [authority,← signed.linked.submitted,CallPayload.recovered signed.linked.fits]
            exact signed.owner,good,check,effects⟩

end SoraSwap.FeeDelivery
