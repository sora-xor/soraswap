/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorRejection
import SoraSwap.RejectionBinding

/-! Direct sponsored rejections with external signed-source evidence.
The browser and publisher paths currently produce only account-paid
intents. They cannot be used as sponsor authorizations. -/
namespace SoraSwap.SponsorAudit

open SigningFiles (Bytes)
open RejectionBinding (External Signed)
open SponsorRejection (Context Report before host finish split_result)
open RejectionReceipt (Receipt)
open RejectionMeter (Work direct)
open SponsorReceipt (Selection)
open ManifestFees (Canonical total)
open FeeLimits (charges)

variable {n : Nat} {c : Context n} {v : Report n} {e : External}

def project (v : Report n) : RejectionOutput.Report n :=
  ⟨v.store.ledger,v.controller,v.output,v.bill⟩

structure Bound (c : Context n) (v : Report n) (e : External) : Prop where
  done : finish c = some v
  inspected : RejectionDelivery.inspect c.input (project v)
  external : RejectionBinding.check c.input e
  rates : FeeSchedule.policy c.input.source.rates
  limits : Canonical c.input.source.intent.limits

theorem account (h : Signed e) : e.intent.sponsor = none := by
  cases h with
  | call => rfl
  | pin _ _ _ link =>
    dsimp [RejectionBinding.registration]
    rw [link.payload]
    exact congrArg ManifestFees.Intent.sponsor link.exactFees.1

theorem selected (ok : Bound c v e) :
    e.intent.sponsor = some (c.choice.program,c.choice.revision) := by
  have h := (RejectionBinding.exact.mp ok.external).intent
  rw [← h]
  apply Classical.byContradiction
  intro bad
  have no := SponsorRejection.no_fallback (c := c) bad
  rw [ok.done] at no
  contradiction

theorem separate (signed : Signed e) (checked : RejectionBinding.check c.input e) :
    finish c = none := by
  apply SponsorRejection.no_fallback
  rw [(RejectionBinding.exact.mp checked).intent,account signed]
  simp

theorem restored (ok : Bound c v e) {r : RejectionMeter.Record} (kept : v.controller = some r) :
    r.authority = e.authority ∧ r.controller = e.controller ∧
    RejectionOrigin.authorityRecords c.input.trace = [r] := by
  obtain ⟨_,_,_,_,ran,controller⟩ := RejectionDelivery.inspected ok.inspected
  rcases split_result ok.done with no | ⟨y,w,g,applied,_,ctrl,_⟩
  · rw [no.2.1] at kept; contradiction
  have record := RejectionOrigin.origin rfl ran
  rw [← ctrl,kept] at record
  have same : RejectionOrigin.authorityRecords c.input.trace = [r] := record.symm
  have source := RejectionBinding.exact.mp ok.external
  refine ⟨?_,?_,same⟩ <;>
    simp [RejectionDelivery.controllerBound,same,source.who,source.controller] at controller <;>
    first | exact controller.1 | exact controller.2

theorem evidence (ok : Bound c v e) {r : Receipt} (seen : v.output.receipt = some r) :
    SponsorReceipt.Valid c.input.source c.input.terminal.sizes.receipt r ∧
    r.payer = .program c.choice.program ∧ r.revision = some c.choice.revision ∧
    r.entry = CallPayload.transactionId e.raw ∧
    r.bytes = e.frame.payload.length + e.frame.witness.length ∧
    r.space = c.input.source.owner.space ∧ r.lane = c.input.source.owner.lane ∧
    r.rates = c.input.source.rates ∧
    r.instructions = ((direct c.input.trace).map RejectionMeter.count).sum ∧
    r.gas = ((direct c.input.trace).map RejectionMeter.charge).sum + c.input.attempt.recordGas := by
  rcases split_result ok.done with no | ⟨y,w,g,paid,_,_,kept,_⟩
  · rw [no.2.2.1] at seen; contradiction
  obtain ⟨_,_,len,record,ran,_⟩ := RejectionDelivery.inspected ok.inspected
  simp [RejectionDelivery.expectedSize,project,seen] at len
  obtain ⟨valid,id,rev,space,lane,rates,count,gas,_⟩ :=
    SponsorSettlement.receipt paid.completion ok.rates (kept.symm.trans seen)
  have matchInput := RejectionBinding.exact.mp ok.external
  have ⟨_,entry,_,_,_,_,_,_,_,_,bytes,_⟩ := valid
  obtain ⟨_,number,actual,small⟩ := RejectionSource.basis ran paid.selectedWork paid.gas
  have measured := (RejectionMeter.measured ran).2.2.2.1
  refine ⟨len.symm ▸ valid,id,rev,entry.trans matchInput.entry,bytes.trans matchInput.bytes,
    space,lane,rates,count.trans number,?_⟩
  rw [gas,RejectionPrice.meter,FeeSchedule.gas]
  simp only [Nat.add_zero,Nat.min_eq_right small]
  rw [actual,record,measured]

theorem safe (ok : Bound c v e) (a : Bytes) :
    (v.store.book c.choice.program a).vault +
      (v.bill.map fun b => total a (charges b)).getD 0 = (c.book c.choice.program a).vault ∧
    (v.bill.map fun b => total a (charges b)).getD 0 ≤ total a e.intent.limits ∧
    v.store.ledger.supply (c.input.layout.index a) +
      RejectionAudit.asset c.input.layout v.output.receipt a =
      c.input.initial.supply (c.input.layout.index a) ∧
    ∀ i, c.input.layout.owner i ≠ c.custody →
      c.input.initial.balance (c.input.layout.index a) i ≤
        v.store.ledger.balance (c.input.layout.index a) i := by
  rcases split_result ok.done with ⟨store,_,none,bill⟩ | ⟨y,w,g,paid,store,_,receipt,bill,_⟩
  · simp [store,none,bill,before,RejectionAudit.asset]
  rw [store,bill,receipt,← (RejectionBinding.exact.mp ok.external).intent]
  obtain ⟨eq,le,other⟩ := SponsorSettlement.signed_total paid.completion ok.limits a
  exact ⟨eq,le,SponsorSettlement.supply paid.completion a,other⟩

end SoraSwap.SponsorAudit
