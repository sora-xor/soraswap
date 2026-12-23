/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OperandEvidence
import SoraSwap.ArgumentVerifier
import SoraSwap.NumericRecovery

/-! Re-read the canonical bytes using the same verified ABI. The
permutation into native key order preserves every lookup, every typed
argument and every forwarded ledger operand. -/
namespace SoraSwap.ArgumentOperands

open AssetABI (Signature Complete)
open AssetAccess (Entry)
open AssetIntent (Ticket Valid)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetOperands (fields Link)
open AssetValues (decode Values)
open ArgumentObject (bytes render ordered recover)
open OperandEvidence (Provenance Evidence)
open ArgumentDelivery (Approved)
open BrowserSubmission (Delivery)
open SignedCalls (Context)

variable {entries : List Entry} {sigs : List Signature} {t : Ticket} {c : Context}
  {d : Delivery c} {vs : Values} {n : Nat} {ρ : Resolution n} {b : Binding}
  {op : Ledger.Op n} {network : List UInt8} {users : MultiSigner.Directory}

/-- Decode the exact text whose UTF-8 bytes were hashed. -/
def canonical (t : Ticket) := recover (render t.args)

theorem lookup (abi : Complete entries sigs) (ok : Valid network users sigs t) (k : String) :
    (canonical t).lookup k = t.args.lookup k := by
  have good := (ArgumentObject.ticket abi ok).1
  obtain ⟨nd,keys⟩ := abi.safe _ ok.declared
  rw [canonical,ArgumentObject.recovered good]
  have order := ArgumentObject.ordered_perm t.args
  have args := (ok.payload abi).2.1
  have checked : AssetPayload.read t.signature (AssetPayload.encode (ordered t.args)) =
      some (ordered t.args) :=
    (AssetPayload.read_iff keys).mpr ⟨(order.map Prod.fst).trans args,rfl⟩
  apply Option.ext
  intro v
  rw [AssetPayload.lookup nd keys checked,AssetPayload.lookup nd keys ok.read]
  exact order.mem_iff

theorem typed (abi : Complete entries sigs) (ok : Valid network users sigs t)
    (params : List AssetABI.Param) : decode (canonical t) params = decode t.args params := by
  induction params with
  | nil => rfl
  | cons p ps ih => rw [decode,decode,lookup abi ok,ih]

structure Bound (d : Delivery c) (ρ : Resolution n) (t : Ticket) (vs : Values)
    (b : Binding) (op : Ledger.Op n) : Prop where
  verified : Approved d t.args
  input : t.request = d.sent.req
  fields : ∀ key, (canonical t).lookup key = t.args.lookup key
  typed : decode (canonical t) t.signature.params = some vs
  numbers : NumericRecord.Checked t.signature.params vs
  reconstructed : NumericRecovery.recover t.signature.params (NumericRecord.atoms vs) =
    some (bytes t.args)
  digest : ∃ output, ArgumentHash.Conforms (bytes t.args) output ∧
    ArgumentHash.hex output = d.prep.stable.payloadDigest
  linked : ∀ slot v, (slot,v) ∈ AssetOperands.fields op → ∀ key, Link t.signature b slot key →
    ∃ i x, Evidence ρ t vs key v i x ∧ (canonical t).lookup key = some x.text ∧
      ∀ j y, Evidence ρ t vs key v j y → j = i ∧ y = x

theorem establish (abi : Complete entries sigs) (valid : Valid network users sigs t)
    (approved : Approved d t.args) (same : t.request = d.sent.req)
    (source : Provenance ρ t vs b op) : Bound d ρ t vs b op := by
  have size := (ArgumentHash.text_conforms.mpr approved.inputs.check.computed).1
  refine ⟨approved,same,lookup abi valid,(typed abi valid _).trans source.decoded,
    NumericRecord.checked source.decoded,NumericRecovery.canonical abi valid source.decoded,
    ArgumentHash.text_conforms.mp ⟨size,approved.stable⟩,?_⟩
  intro slot v mem key link
  obtain ⟨i,x,proof,only⟩ := source.unique slot v mem key link
  exact ⟨i,x,proof,(lookup abi valid key).trans proof.signed,only⟩

/-- For every parameter forwarded as principal, read the exact numeric
    pointer at its ABI position and recover the same ledger amount. -/
theorem Bound.quantity {slot key : String} {q : Nat} (proof : Bound d ρ t vs b op)
    (member : (slot,.quantity q) ∈ AssetOperands.fields op) (link : Link t.signature b slot key) :
    ∃ i x, Evidence ρ t vs key (.quantity q) i (.quantity q) ∧
      (canonical t).lookup key = some (AssetNumber.magnitude q) ∧
      NumericRecord.Packet vs i (.quantity q) .quantity x ∧
      (q : Int) = x.m * 10^(28 - x.scale) ∧ 0 ≤ x.m ∧ x.scale ≤ 28 := by
  obtain ⟨i,v,seen,read,_⟩ := proof.linked _ _ member _ link
  obtain rfl := seen.quantity.1
  obtain ⟨x,packet⟩ := proof.numbers.numericAt _ _ _ seen.entry .quantity rfl
  have nonneg := packet.valid.2.2.2.1 packet.typed
  have equality := packet.decoded
  rw [NumericScalar.value,packet.typed] at equality
  have eq : (NumericScalar.units x).toNat = q := AssetValues.Value.quantity.inj equality
  have pos : 0 ≤ NumericScalar.units x := Int.mul_nonneg nonneg
    (Int.pow_nonneg (by decide : (0 : Int) ≤ 10))
  exact ⟨i,x,seen,read,packet,by rw [← eq]; exact Int.toNat_of_nonneg pos,
    nonneg,packet.valid.2.1⟩

theorem change {c' : Context} {d' : Delivery c'} {u : Ticket} {ws : Values}
    {b' : Binding} {op' : Ledger.Op n} {k : String}
    (one : Bound d ρ t vs b op) (two : Bound d' ρ u ws b' op')
    (same : d.prep.stable.payloadDigest = d'.prep.stable.payloadDigest)
    (diff : t.args.lookup k ≠ u.args.lookup k) :
    bytes t.args ≠ bytes u.args ∧ ArgumentHash.digest (bytes t.args) = ArgumentHash.digest (bytes u.args) := by
  have a := one.verified.inputs.check.good
  have b := two.verified.inputs.check.good
  refine ⟨?_,ArgumentHash.text_iff.mp (one.verified.stable.trans (same.trans two.verified.stable.symm))⟩
  intro eq
  have orderedEq := ArgumentObject.same_order a ((ArgumentObject.canonical a b).mp eq)
  apply diff
  rw [← one.fields,← two.fields,canonical,canonical,ArgumentObject.recovered a,ArgumentObject.recovered b,orderedEq]

end SoraSwap.ArgumentOperands
