/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RecordProof
import SoraSwap.ArgumentOperands

/-! Construct the expected argument schema and, for numeric-only tickets, the complete optional record. These are local reconstructions using the approved delivery. -/
namespace SoraSwap.RecordBinding

open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetValues (Values)
open AssetOperands (Link)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open EntrySchema (Small material hash)
open RecordProof (Encoded project verify)
open NumericCoverage (onlyNumbers)
open ArgumentObject (bytes)

variable {n : Nat} {t u : Ticket} {vs ws : Values} {c : Context} {d : Delivery c}
  {b : Binding} {op : Ledger.Op n} {ρ : Resolution n} {raw : Bytes}

structure Record (t : Ticket) (vs : Values) (raw : Bytes) : Prop where
  encoded : Encoded t.signature.params vs raw
  recovered : NumericRecovery.recover t.signature.params (project raw) = some (bytes t.args)
  atIndex : ∀ (i : Nat) key v, vs[i]? = some (key,v) →
    ∃ k x, NumericRecord.Packet vs i v k x ∧
      (EntryRecord.restore raw).2[i]? = some (NumericFrame.envelope x)

structure Certified (d : Delivery c) (t : Ticket) (vs : Values) : Prop where
  declared : t.signature ∈ AssetSignatures.all
  fits : Small t.signature.params
  args : ArgumentHash.text (bytes t.args) = d.prep.stable.payloadDigest
  schema : t.signature.params ≠ [] →
    ∃ digest, PayloadHash.Conforms (material t.signature.params) digest ∧
      hash t.signature.params = DetachedSigning.Projection.mark digest
  absent : t.signature.params = [] → d.prep.payload = none ∧ RecordData.output t.signature.params vs = none
  numeric : onlyNumbers t.signature.params = true → t.signature.params ≠ [] →
    ∃ r, Record t vs r

theorem establish (declared : t.signature ∈ AssetSignatures.all)
    (proof : ArgumentOperands.Bound d ρ t vs b op) : Certified d t vs := by
  have small := EntrySchema.live _ declared
  refine ⟨declared,small,proof.verified.stable,fun _ => (EntrySchema.computed small).2,?_,?_⟩
  · intro nil
    have empty := (NumericCoverage.empty proof.numbers).mpr nil
    have typed := proof.reconstructed
    rw [empty,nil] at typed
    have no : bytes t.args = bytes [] := (Option.some.inj typed).symm
    have same := (ArgumentObject.canonical proof.verified.inputs.check.good
      (show ArgumentObject.Good [] by simp [ArgumentObject.Good])).mp no
    rw [← proof.verified.supplied,List.perm_nil.mp same]
    exact ⟨rfl,by simp [RecordData.output,nil]⟩
  · intro only present
    obtain ⟨r,ok⟩ := RecordProof.issued proof.numbers small
      (RecordData.live _ declared only) only present
    refine ⟨r,ok,by rw [ok.content,proof.reconstructed],?_⟩
    intro i key v hit
    obtain ⟨k,x,packet,stored⟩ := NumericCoverage.pointers proof.numbers only _ _ _ hit
    refine ⟨k,x,packet,?_⟩
    rw [← ok.content,project,List.getElem?_map] at stored
    obtain ⟨y,eq,matchAtom⟩ := Option.map_eq_some_iff.mp stored
    rw [eq,NumericRecord.Atom.pointer.inj matchAtom]

theorem Record.unique {other : Bytes} (one : Record t vs raw) (two : Record t vs other) :
    raw = other :=
  (RecordProof.injective one.encoded two.encoded).mpr rfl

theorem same (one : Record t vs raw) (two : Record u ws raw)
    (params : t.signature.params = u.signature.params) :
    vs = ws ∧ bytes t.args = bytes u.args := by
  have a := one.encoded.accepted
  have b := one.recovered
  rw [params,two.encoded.accepted] at a
  rw [params,two.recovered] at b
  exact ⟨(Option.some.inj a).symm,(Option.some.inj b).symm⟩

theorem amount {slot key : String} {q : Nat}
    (proof : ArgumentOperands.Bound d ρ t vs b op) (packet : Record t vs raw)
    (member : (slot,.quantity q) ∈ AssetOperands.fields op) (link : Link t.signature b slot key) :
    ∃ i x, OperandEvidence.Evidence ρ t vs key (.quantity q) i (.quantity q) ∧
      (EntryRecord.restore raw).2[i]? = some (NumericFrame.envelope x) ∧
      NumericFrame.parse (NumericFrame.envelope x) = some x ∧
      x.kind = .quantity ∧ (q : Int) = x.m * 10^(28 - x.scale) ∧ 0 ≤ x.m ∧ x.scale ≤ 28 := by
  obtain ⟨i,x,ev,_,parsed,units,positive,scale⟩ := proof.quantity member link
  obtain ⟨_,y,other,actual⟩ := packet.atIndex _ _ _ ev.entry
  have eq := NumericScalar.unique parsed.valid other.valid (parsed.decoded.trans other.decoded.symm)
  subst y
  exact ⟨i,x,ev,actual,parsed.checked,parsed.typed,units,positive,scale⟩

end SoraSwap.RecordBinding
