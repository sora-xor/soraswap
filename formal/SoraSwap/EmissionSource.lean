/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionWriter
import SoraSwap.ExportProof

/-! Authenticate observations at native delivery indices. The issuer
proof derives byte fidelity and transaction placement from the writer.
Custody and history are independent assumptions on actual deliveries. -/
namespace SoraSwap.EmissionSource
open EmissionInput (Projection Delivery Checked capture document)
open EmissionWriter (Reserve emit)
open ExportProof (Observation Issuer Native)
open ExportGate (Envelope Accepted Policy)
open ExportRecord (Record)
open QuantityCoverage (Authority)

def cut (p : Projection) : KeyedReceipt.Cut := ⟨p.pin,true,p.parent,p.result⟩

structure History (a : Authority) (seen : Observation) (p : Projection) : Prop where
  counts : a.counts (cut p) p.deliveries.length p.deliveries.length
  success : ∀ (i : Nat) (d : Delivery), p.deliveries[i]? = some d →
    a.success (cut p) i i d.payload d.signature
  events : a.emitted (cut p) p.events
  archive : a.archive (cut p) (capture p.deliveries) (p.checked.map Checked.call)
  joint : ∀ (i : Nat) (d : Delivery) (x : Checked),
    p.deliveries[i]? = some d → p.checked[i]? = some x →
    a.owns (cut p) i d.payload d.signature x.call
  trace : seen (cut p) ⟨p.executionHeader,p.entries.map EmissionInput.trace⟩
    (p.checked.map EmissionInput.column)

def Written (p : Projection) (e : Envelope) :=
  ∃ (limit : Nat) (reserve : Reserve), emit p limit reserve = some e.wire

/-- A signature attributed to this delivery must correspond to a real
issuance. The verified writer controls what the issuer may sign. -/
structure Channel (a : Authority) (seen : Observation) (key : SigningBoundary.Seed)
    (delivery : Envelope) where
  issued : Envelope → Projection → Prop
  custody : EdDelivery.Evidence key delivery.wire delivery.signature → ∃ p, issued delivery p
  writer : ∀ item p, issued item p → Written p item
  acquired : ∀ item p, issued item p → History a seen p

variable {a : Authority} {seen : Observation} {p q : Projection} {e : Envelope}
  {policy : Policy} {key : SigningBoundary.Seed} {r : Record}

theorem native (h : History a seen p) : Native a seen (document p) := by
  refine ⟨⟨h.counts,?_⟩,h.events,h.archive,?_,h.trace⟩
  · intro row mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    change (capture p.deliveries).rows[i]? = some row at hit
    rw [EmissionInput.position] at hit
    obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact h.success i d found
  · intro i row y hit entry
    change (capture p.deliveries).rows[i]? = some row at hit
    change (p.checked.map Checked.call)[i]? = some y at entry
    rw [EmissionInput.position] at hit
    rw [List.getElem?_map] at entry
    obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨x,atCall,rfl⟩ := Option.map_eq_some_iff.mp entry
    exact h.joint i d x found atCall

theorem encoded (w : Written p e) : ExportRecord.write (document p) = e.wire := by
  obtain ⟨_,_,ok⟩ := w
  exact (EmissionWriter.success.mp ok).2.2.2.symm

theorem reconstruct (pass : Accepted policy e r) :
    ∃ x, EmissionRecovery.recover r = some x ∧ Written x e ∧ document x = r ∧
      ∀ y, Written y e → EmissionIdentity.Same x y := by
  have checked := EmissionRecovery.exact.mpr
    (show EmissionRecovery.possible (ExportRecord.write r) by rw [pass.bytes]; exact pass.writable)
  obtain ⟨x,found,ran⟩ := EmissionRecovery.checked checked
  have eq := (EmissionWriter.acceptedRecord ran).mp (ExportRecord.roundtrip _)
  refine ⟨x,found,⟨(ExportRecord.write r).length,(fun _ _ => true),?_⟩,eq.symm,?_⟩
  · rw [← pass.bytes]
    exact ran
  · rintro y ⟨_,_,other⟩
    rw [← pass.bytes] at other
    exact (EmissionWriter.identical ran other).mp rfl

theorem original (w : Written p e) (pass : Accepted policy e r) : r = document p :=
  ExportRecord.unique.mp (pass.bytes.trans (encoded w).symm)

theorem agree (x : Written p e) (y : Written q e) : EmissionIdentity.Same p q := by
  obtain ⟨_,_,left⟩ := x
  obtain ⟨_,_,right⟩ := y
  exact (EmissionWriter.identical left right).mp rfl

def issuer (ch : Channel a seen key e) : Issuer a seen key e where
  issued item := ∃ p, ch.issued item p
  custody := ch.custody
  faithful item ok := by
    obtain ⟨p,recorded⟩ := ok
    exact ⟨document p,encoded (ch.writer _ _ recorded),native (ch.acquired _ _ recorded)⟩

theorem source (ch : Channel a seen policy.key e) (pass : Accepted policy e r) :
    ∃ x, ch.issued e x ∧ Written x e ∧ History a seen x ∧ r = document x ∧
      ∀ y, ch.issued e y → EmissionIdentity.Same x y := by
  obtain ⟨x,logged⟩ := ch.custody pass.signed
  have ran := ch.writer e x logged
  exact ⟨x,logged,ran,ch.acquired _ _ logged,original ran pass,
    fun y h => agree ran (ch.writer _ y h)⟩

theorem verified (ch : Channel a seen policy.key e) (pass : Accepted policy e r)
    {u v : KeyedWorld.World} {pages : ExportProof.Witness}
    (safe : ExportProof.Safe r pages u v) (binding : ExportProof.binding r.events = true) :
    QuantityCoverage.Authentic a (ExportProof.evidence r pages) r.events u v :=
  ExportProof.authentic (issuer ch) pass safe binding

end SoraSwap.EmissionSource
