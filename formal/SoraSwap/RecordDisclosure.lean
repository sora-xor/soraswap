/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RecordBinding

/-! Exact information available from a reconstructed numeric record at a fixed public parameter list. No signer, secret or account directory is an input to these readers. -/
namespace SoraSwap.RecordDisclosure

open AssetABI (Param)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetValues (Values)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open ArgumentObject (bytes render recover)
open ArgumentOperands (Bound canonical)
open RecordBinding (Record)
open RecordProof (project verify)

def fields (params : List Param) (raw : Bytes) :=
  (NumericRecovery.recover params (project raw)).bind fun bs =>
    (String.fromUTF8? ⟨bs.toArray⟩).map recover

def lookup (params : List Param) (raw : Bytes) (key : String) :=
  (fields params raw).bind fun args => args.lookup key

def digest (params : List Param) (raw : Bytes) :=
  (NumericRecovery.recover params (project raw)).map ArgumentHash.text

variable {n m : Nat} {t u : Ticket} {vs ws : Values} {c c' : Context}
  {d : Delivery c} {e : Delivery c'} {a b : Binding} {op : Ledger.Op n} {step : Ledger.Op m}
  {ρ : Resolution n} {σ : Resolution m} {raw other : Bytes}

theorem reading (record : Record t vs raw) :
    fields t.signature.params raw = some (canonical t) ∧ verify t.signature.params raw = some vs := by
  have back : String.fromUTF8? ⟨(bytes t.args).toArray⟩ = some (render t.args) := by
    simp [bytes,ClientEcho.utf8,String.fromUTF8?]
    exact (render t.args).isValidUTF8
  refine ⟨?_,record.encoded.accepted⟩
  rw [fields,record.recovered,Option.bind_some,back,Option.map_some]
  rfl

theorem disclosed (ok : Bound d ρ t vs a op) (record : Record t vs raw) :
    (∀ key, lookup t.signature.params raw key = t.args.lookup key) ∧
    digest t.signature.params raw = some d.prep.stable.payloadDigest := by
  constructor
  · intro key
    rw [lookup,(reading record).1,Option.bind_some,ok.fields]
  · rw [digest,record.recovered,Option.map_some,ok.verified.stable]

theorem exact (one : Bound d ρ t vs a op) (r : Record t vs raw)
    (two : Bound e σ u ws b step) (s : Record u ws other)
    (params : t.signature.params = u.signature.params) :
    raw = other ↔ t.args.Perm u.args := by
  have first := one.verified.inputs.check.good
  have second := two.verified.inputs.check.good
  constructor
  · rintro rfl
    exact (ArgumentObject.canonical first second).mp (RecordBinding.same r s params).2
  · intro perm
    have sorted : canonical t = canonical u := by
      rw [canonical,canonical,ArgumentObject.recovered first,ArgumentObject.recovered second,
        ArgumentObject.same_order first perm]
    have v := one.typed
    rw [sorted,params,two.typed] at v
    have encoded := r.encoded.generated
    rw [params,← Option.some.inj v,s.encoded.generated] at encoded
    exact (Option.some.inj encoded).symm

theorem effect (one : Bound d ρ t vs a op) (r : Record t vs raw)
    (two : Bound e σ u ws b step) (s : Record u ws other)
    (params : t.signature.params = u.signature.params) (same : raw = other) :
    (∀ key, t.args.lookup key = u.args.lookup key) ∧
    d.prep.stable.payloadDigest = e.prep.stable.payloadDigest := by
  obtain ⟨names,hash⟩ := disclosed one r
  obtain ⟨names',hash'⟩ := disclosed two s
  rw [params,same,hash'] at hash
  exact ⟨fun key => by rw [← names,← names',params,same],(Option.some.inj hash).symm⟩

end SoraSwap.RecordDisclosure
