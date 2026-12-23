/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionAudit
import SoraSwap.FeeDelivery

/-! Bind the evidence to one ordinary Network input. Authenticate the
input, frame lengths, trace and layout separately. The source ordinal
equals the input index for this caller. Controller bytes denote the
public controller derived from the checked witness. -/
namespace SoraSwap.RejectionDelivery

open SigningFiles (Bytes)
open RejectionMeter (Meter Event start direct)
open RejectionSource (Source Attempt)
open RejectionOverlay (Controls Posting)
open RejectionOutput (Terminal Report complete Applied)
open RejectionAudit (Safe)
open Ledger (State Admit)
open FeeLedger (Layout Owned)
open ManifestFees (Canonical)
open BrowserSubmission (Delivery)

variable {n : Nat}

structure Observation (n : Nat) where
  source : Source
  attempt : Attempt
  controls : Controls
  layout : Layout n
  auth : Admit n
  initial : State n
  meter : Meter
  terminal : Terminal
  trace : List Event
  cap : Option Nat
  publicController : Bytes

def outcome (z : Observation n) :=
  complete z.source z.attempt z.controls z.layout z.auth z.initial z.meter z.terminal

def expectedSize (z : Observation n) (y : Report n) :=
  if y.output.receipt.isSome then z.controls.preparation.frame else 0

def controllerBound (z : Observation n) :=
  (RejectionOrigin.authorityRecords z.trace).all fun recd =>
    recd.authority == z.source.authority && recd.controller == z.publicController

def inspect (z : Observation n) (y : Report n) :=
  z.terminal.origin.index == z.source.owner.ordinal && decide (z.source.owner.ordinal < 2^32) &&
  z.terminal.sizes.receipt == expectedSize z y && z.attempt.recordGas == z.meter.controller &&
  RejectionMeter.run z.cap start z.trace == some z.meter && controllerBound z

structure Bound (z : Observation n) (y : Report n) : Prop where
  returned : outcome z = some y
  inspected : inspect z y = true
  policy : FeeSchedule.policy z.source.rates
  payer : Owned z.layout z.source.authority none
  canonical : Canonical z.source.intent.limits

def Posted (z : Observation n) (y : Report n) (p : Posting n) :=
  Applied z.source z.attempt z.controls z.layout z.auth z.initial z.meter z.terminal y p

variable {z : Observation n} {y : Report n} {p : Posting n}

theorem inspected (ok : inspect z y) :
    z.terminal.origin.index = z.source.owner.ordinal ∧ z.source.owner.ordinal < 2^32 ∧
    z.terminal.sizes.receipt = expectedSize z y ∧ z.attempt.recordGas = z.meter.controller ∧
    RejectionMeter.run z.cap start z.trace = some z.meter ∧ controllerBound z := by
  simpa [inspect,and_assoc] using ok

theorem reported (ok : Bound z y) :
    Safe z.layout z.source z.initial (some y) ∧
    ((y.ledger = z.initial ∧ y.controller = none ∧ y.output.receipt = none ∧ y.paid = none) ∨
      ∃ p, Posted z y p) := by
  have safe : Safe z.layout z.source z.initial (outcome z) :=
    RejectionAudit.safe ok.canonical ok.payer _ _ _ _ _ _
  rw [ok.returned] at safe
  exact ⟨safe,RejectionOutput.split_result ok.returned⟩

theorem credential (ok : Bound z y) (paid : Posted z y p) :
    y.output.origin.index = z.source.owner.ordinal ∧
    y.controller.toList = RejectionOrigin.authorityRecords z.trace ∧
    (∀ recd, y.controller = some recd → recd.authority = z.source.authority ∧
      recd.controller = z.publicController) ∧
    p.gas = ((direct z.trace).map RejectionMeter.charge).sum + z.attempt.recordGas ∧
    p.gas ≤ FeeSchedule.max64 := by
  obtain ⟨ordinal,_,_,record,ran,controllers⟩ := inspected ok.inspected
  have eq := (RejectionAudit.detail paid).2.1
  have ctrl := (RejectionOrigin.restored ran paid).1
  have used := (RejectionMeter.measured ran).2.1
  have attempted := (RejectionSource.chosen.mp paid.funded.selected).2.2.2.2.1
  simp [RejectionMeter.used,attempted] at used
  obtain ⟨small,cost⟩ := RejectionSource.gas.mp paid.funded.gas
  refine ⟨by rw [eq,ordinal],ctrl,?_,by rw [cost,record,used],cost.symm ▸ small⟩
  intro recd h
  rw [h] at ctrl
  simpa [controllerBound,← ctrl] using controllers

theorem retained {v : RejectionReceipt.Receipt} (ok : Bound z y)
    (yes : y.output.receipt = some v) :
    ∃ p, Posted z y p ∧ RejectionReceipt.Valid z.source z.terminal.sizes.receipt v ∧
      v.space = z.source.owner.space ∧ v.lane = z.source.owner.lane ∧
      v.rates = z.source.rates ∧ v.gas = p.gas ∧ v.instructions = p.work.count ∧
      v.value = p.bill.nexusAmount ∧ v.asset = p.bill.nexusAsset := by
  rcases (reported ok).2 with no | ⟨p,paid⟩
  · rw [no.2.2.1] at yes; contradiction
  have size := (inspected ok.inspected).2.2.1
  simp [expectedSize,yes] at size
  rw [size]
  exact ⟨p,paid,RejectionAudit.evidence paid ok.policy yes⟩

structure Linked (z : Observation n) (y : Report n) : Prop where
  returned : outcome z = some y
  checked : inspect z y = true
  policy : FeeSchedule.policy z.source.rates
  payer : Owned z.layout z.source.authority none

variable {tools : ManifestSigning.Tools} {j : ManifestSigning.Job} {post : ManifestSigning.Post}
    {q : ManifestFees.Quote} {file : Bytes}

theorem publisher (sent : ManifestSigning.submit tools j file q = some post)
    (ok : Linked z y) (who : z.source.authority = post.payload.registration.authority)
    (intent : z.source.intent = post.payload.fee) :
    Bound z y ∧ z.source.authority = j.pin.authority ∧ z.source.intent.limits = q.components ∧
    ∀ id, FeeOwner.balance z.layout j.pin.authority z.initial id ≤
      FeeOwner.balance z.layout j.pin.authority y.ledger id + ManifestFees.total id q.components := by
  obtain ⟨reg,_,_,limits,_⟩ := ManifestSigning.signed_limits sent
  obtain ⟨_,_,done⟩ := ManifestSigning.submitted.mp sent
  have canon := (ManifestSigning.accepted done).1.2.1
  rw [reg] at who
  rw [← intent] at limits
  have bound : Bound z y := ⟨ok.returned,ok.checked,ok.policy,ok.payer,by rw [limits]; exact canon⟩
  refine ⟨bound,who,limits,?_⟩
  rw [← who,← limits]
  exact (reported bound).1.loss

variable {c : SignedCalls.Context} {profile : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
    {t : AssetIntent.Ticket} {vs : AssetValues.Values} {sig : String} {image fee : Bytes}
    {args : Option Bytes}

theorem browser (signed : PayloadReceipt.Signed profile chain d t vs sig image args fee)
    (ok : Linked z y) (who : z.source.authority = FeeDelivery.authority d)
    (intent : z.source.intent = FeeBrowser.decoded d.exchange.draft.payload) :
    Bound z y ∧ z.source.authority = AccountHeader.identifier (EdPublic.derive c.sk).val ∧
    z.source.intent = FeeBrowser.decoded d.exchange.localPayload ∧
    z.source.intent.limits = FeeBrowser.limits d.prep.stable.fee ∧
    Safe z.layout z.source z.initial (some y) := by
  obtain ⟨eq,same,_,canonical⟩ := FeeBrowser.recover signed
  have bound : Bound z y := ⟨ok.returned,ok.checked,ok.policy,ok.payer,intent.symm ▸ canonical⟩
  refine ⟨bound,?_,intent.trans same.symm,by rw [intent,eq],(reported bound).1⟩
  rw [who,FeeDelivery.authority,← signed.linked.submitted,CallPayload.recovered signed.linked.fits]
  exact signed.owner

end SoraSwap.RejectionDelivery
