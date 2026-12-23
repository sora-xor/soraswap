/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedRecord
import SoraSwap.RecordBinding

/-! Compare optional entry bytes with the same approved ticket. Failure to admit an identifier rejects every candidate, including an absent record. -/
namespace SoraSwap.MixedBinding

open IdSyntax (Profile)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetValues (Values)
open AssetOperands (Link Operand)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open ArgumentOperands (Bound canonical)
open ArgumentObject (bytes)
open MixedRows (Allowed)
open MixedRecord (Encoded build project)

def expected (p : Profile) (chain : UInt16) (t : Ticket) : Option (Option Bytes) := do
  let vs ← AssetValues.decode (canonical t) t.signature.params
  build p chain t.signature.params vs

def inspect (p : Profile) (chain : UInt16) (t : Ticket) (candidate : Option Bytes) :=
  decide (expected p chain t = some candidate)

def recover (p : Profile) (chain : UInt16) (ps : List AssetABI.Param) (raw : Bytes) :=
  (project p chain raw).bind (NumericRecovery.recover ps)

structure Record (p : Profile) (chain : UInt16) (t : Ticket) (vs : Values) (raw : Bytes) : Prop where
  encoded : Encoded p chain t.signature.params vs raw
  recovered : recover p chain t.signature.params raw = some (bytes t.args)

variable {c : Context}

structure Certified (chain : UInt16) (d : Delivery c) (t : Ticket) (vs : Values) : Prop where
  input : t.request = d.sent.req
  digest : ArgumentHash.text (bytes t.args) = d.prep.stable.payloadDigest
  missing : ∀ p, inspect p chain t none = true ↔ t.signature.params = []
  complete : ∀ p, (∃ candidate, inspect p chain t candidate = true) ↔ Allowed p chain vs
  compare : ∀ p raw, inspect p chain t (some raw) = true ↔ Record p chain t vs raw

variable {n : Nat} {p : Profile} {chain : UInt16} {t u : Ticket} {vs ws : Values}
  {d : Delivery c} {b : Binding} {op : Ledger.Op n} {ρ : Resolution n} {raw other : Bytes}

theorem establish (chain : UInt16) (declared : t.signature ∈ AssetSignatures.all)
    (proof : Bound d ρ t vs b op) : Certified chain d t vs := by
  have ok := MixedRows.parsed proof.typed
  have small := EntrySchema.live _ declared
  have reduce (p : Profile) (bs : Option Bytes) :
      inspect p chain t bs = true ↔ build p chain t.signature.params vs = some bs := by
    simp only [inspect,decide_eq_true_eq,expected,proof.typed,Option.bind_eq_bind,Option.bind_some]
  refine ⟨proof.input,proof.verified.stable,fun q =>
    (reduce q none).trans (MixedRecord.absent proof.numbers),?_,?_⟩
  · intro q
    constructor
    · rintro ⟨candidate,yes⟩
      obtain ⟨ts,got,_⟩ := Option.map_eq_some_iff.mp ((reduce q _).mp yes)
      exact (MixedRows.exists_iff ok).mp ⟨_,got⟩
    · intro allowed
      obtain ⟨ts,got⟩ := (MixedRows.exists_iff ok).mpr allowed
      exact ⟨_,(reduce q _).mpr (Option.map_eq_some_iff.mpr ⟨_,got,rfl⟩)⟩
  · intro q raw
    rw [reduce,MixedRecord.exact ok proof.numbers small]
    refine ⟨fun encoded => ⟨encoded,?_⟩,Record.encoded⟩
    rw [recover,project,encoded.content.read,Option.bind_some,proof.reconstructed]

theorem Certified.refused (ok : Certified chain d t vs) (invalid : ¬ Allowed p chain vs)
    (candidate : Option Bytes) : inspect p chain t candidate = false := by
  cases yes : inspect p chain t candidate with
  | false => rfl
  | true => exact False.elim (invalid ((ok.complete p).mp ⟨_,yes⟩))

theorem Certified.unique (ok : Certified chain d t vs) {a b : Option Bytes}
    (one : inspect p chain t a = true) (two : inspect p chain t b = true) :
    Allowed p chain vs ∧ a = b := by
  refine ⟨(ok.complete p).mp ⟨_,one⟩,?_⟩
  exact Option.some.inj ((of_decide_eq_true one).symm.trans (of_decide_eq_true two))

theorem same (one : Record p chain t vs raw) (two : Record p chain u ws raw)
    (params : t.signature.params = u.signature.params) :
    vs = ws ∧ bytes t.args = bytes u.args := by
  have a := one.encoded.accepted
  have b := one.recovered
  rw [params,two.encoded.accepted] at a
  rw [params,two.recovered] at b
  exact ⟨(Option.some.inj a).symm,(Option.some.inj b).symm⟩

theorem linked {slot key : String} {v : Operand n}
    (proof : Bound d ρ t vs b op) (packet : Record p chain t vs raw)
    (member : (slot,v) ∈ AssetOperands.fields op) (link : Link t.signature b slot key) :
    ∃ i x row, OperandEvidence.Evidence ρ t vs key v i x ∧
      (canonical t).lookup key = some x.text ∧ (EntryRecord.restore raw).2[i]? = some row ∧
      MixedAtom.Verified p chain x row ∧
      ∀ j y, OperandEvidence.Evidence ρ t vs key v j y → j = i ∧ y = x := by
  obtain ⟨i,x,ev,lookup,unique⟩ := proof.linked _ _ member _ link
  obtain ⟨row,stored,verified⟩ := packet.encoded.content.atIndex _ _ _ ev.entry
  exact ⟨i,x,row,ev,lookup,stored,verified,unique⟩

end SoraSwap.MixedBinding
