/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedBinding

/-! Exact information available from a reconstructed record at a fixed public parameter list, profile and chain. No signer, secret or account directory is an input to these readers. -/
namespace SoraSwap.MixedDisclosure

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
open MixedBinding (Record)
open MixedRecord (verify)
open IdSyntax (Profile)

def fields (p : Profile) (chain : UInt16) (params : List Param) (raw : Bytes) :=
  (MixedBinding.recover p chain params raw).bind fun bs =>
    (String.fromUTF8? ⟨bs.toArray⟩).map recover

def lookup (p : Profile) (chain : UInt16) (params : List Param) (raw : Bytes) (key : String) :=
  (fields p chain params raw).bind fun args => args.lookup key

def digest (p : Profile) (chain : UInt16) (params : List Param) (raw : Bytes) :=
  (MixedBinding.recover p chain params raw).map ArgumentHash.text

variable {p : Profile} {chain : UInt16} {n m : Nat} {t u : Ticket} {vs ws : Values} {c c' : Context}
  {d : Delivery c} {e : Delivery c'} {a b : Binding} {op : Ledger.Op n} {step : Ledger.Op m}
  {ρ : Resolution n} {σ : Resolution m} {raw other : Bytes}

theorem reading (record : Record p chain t vs raw) :
    fields p chain t.signature.params raw = some (canonical t) ∧ verify p chain t.signature.params raw = some vs := by
  have back : String.fromUTF8? ⟨(bytes t.args).toArray⟩ = some (render t.args) := by
    simp [bytes,ClientEcho.utf8,String.fromUTF8?]
    exact (render t.args).isValidUTF8
  refine ⟨?_,record.encoded.accepted⟩
  rw [fields,record.recovered,Option.bind_some,back,Option.map_some]
  rfl

theorem disclosed (ok : Bound d ρ t vs a op) (record : Record p chain t vs raw) :
    (∀ key, lookup p chain t.signature.params raw key = t.args.lookup key) ∧
    digest p chain t.signature.params raw = some d.prep.stable.payloadDigest := by
  constructor
  · intro key
    rw [lookup,(reading record).1,Option.bind_some,ok.fields]
  · rw [digest,record.recovered,Option.map_some,ok.verified.stable]

theorem exact (one : Bound d ρ t vs a op) (r : Record p chain t vs raw)
    (two : Bound e σ u ws b step) (s : Record p chain u ws other)
    (params : t.signature.params = u.signature.params) :
    raw = other ↔ t.args.Perm u.args := by
  have first := one.verified.inputs.check.good
  have second := two.verified.inputs.check.good
  constructor
  · rintro rfl
    exact (ArgumentObject.canonical first second).mp (MixedBinding.same r s params).2
  · intro perm
    have sorted : canonical t = canonical u := by
      rw [canonical,canonical,ArgumentObject.recovered first,ArgumentObject.recovered second,
        ArgumentObject.same_order first perm]
    have v := one.typed
    rw [sorted,params,two.typed] at v
    have encoded := r.encoded.generated
    rw [params,← Option.some.inj v,s.encoded.generated] at encoded
    exact (Option.some.inj (Option.some.inj encoded)).symm

theorem effect (one : Bound d ρ t vs a op) (r : Record p chain t vs raw)
    (two : Bound e σ u ws b step) (s : Record p chain u ws other)
    (params : t.signature.params = u.signature.params) (same : raw = other) :
    (∀ key, t.args.lookup key = u.args.lookup key) ∧
    d.prep.stable.payloadDigest = e.prep.stable.payloadDigest := by
  obtain ⟨names,hash⟩ := disclosed one r
  obtain ⟨names',hash'⟩ := disclosed two s
  rw [params,same,hash'] at hash
  exact ⟨fun key => by rw [← names,← names',params,same],(Option.some.inj hash).symm⟩

/-- Account bytes can be re-rendered for any selected chain. The original
spelling can only be read at its own discriminant. -/
theorem account {bs : Bytes} (valid : I105.Projection.valid bs = true)
    (p : Profile) (a b : UInt16) :
    let id := Identifier.Id.account bs
    (Identifier.text a id = Identifier.text b id ↔ a = b) ∧
    (Identifier.read p a .account (Identifier.text b id) = some id ↔ a = b) ∧
    MixedAtom.restore p a (IdentifierFrame.envelope id) = some (.literal (Identifier.value a id)) ∧
    MixedAtom.restore p b (IdentifierFrame.envelope id) = some (.literal (Identifier.value b id)) := by
  have ok : Identifier.Valid p (.account bs) := valid
  have read : Identifier.read p a .account (Identifier.text b (.account bs)) = some (.account bs)
      ↔ a = b := by rw [Identifier.text,Identifier.account_chain valid,and_iff_left rfl]
  refine ⟨?_,read,MixedAtom.restored ok _,MixedAtom.restored ok _⟩
  exact ⟨fun eq => read.mp (Identifier.exact.mpr ⟨ok,rfl,eq⟩),by rintro rfl; rfl⟩

end SoraSwap.MixedDisclosure
