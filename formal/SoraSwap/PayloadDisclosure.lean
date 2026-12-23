/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadReceipt

/-! Recover both copies of the approved argument bytes independently from the raw submitted transaction. The metadata path needs neither the ABI nor a signing key. -/
namespace SoraSwap.PayloadDisclosure

open IdSyntax (Profile)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open AssetIntent (Ticket)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open PayloadBinding (Certificate Linked inspect parts rebuild)
open CallPayload (bare restore)
open PayloadReceipt (Signed)
open CallBinding (make)
open ArgumentObject (bytes)
open ArgumentOperands (Bound)
open AssetInstruction (Resolution)
open AssetBinding (Binding)

def fromRecord (p : Profile) (chain : UInt16) (ps : List AssetABI.Param) (raw : Bytes) :=
  CallDisclosure.payload p chain ps (restore raw).call

def fromMetadata (raw : Bytes) := PayloadMetadata.payload (restore raw).metadata

variable {n : Nat} {c c' : Context} {p : Profile} {chain : UInt16} {d : Delivery c} {e : Delivery c'}
  {t u : Ticket} {vs ws : Values} {sig sig' : String} {image fee file cost : Bytes}
  {args other : Option Bytes} {ρ : Resolution n} {b : Binding} {op : Ledger.Op n}

theorem restored (ok : Signed p chain d t vs sig image args fee) :
    restore d.exchange.draft.payload = parts d t image args fee := by
  rw [← ok.linked.submitted,CallPayload.recovered ok.linked.fits]

theorem metadata (ok : Signed p chain d t vs sig image args fee) :
    fromMetadata d.exchange.draft.payload = bytes t.args := by
  have len := ok.linked.fits.2.2.2.2.2.2.2
  have small := PayloadFields.small (xs := CallPayload.fields (parts d t image args fee)) len
  have hit : (parts d t image args fee).metadata ∈ CallPayload.fields (parts d t image args fee) :=
    List.mem_iff_getElem?.mpr ⟨7,rfl⟩
  rw [fromMetadata,restored ok]
  exact PayloadMetadata.disclosed (x := make t image args) (small _ hit)

theorem both (source : Bound d ρ t vs b op) (ok : Signed p chain d t vs sig image args fee) :
    fromRecord p chain t.signature.params d.exchange.draft.payload =
      some (fromMetadata d.exchange.draft.payload) ∧
    ArgumentHash.text (fromMetadata d.exchange.draft.payload) = d.prep.stable.payloadDigest := by
  rw [metadata ok,fromRecord,restored ok]
  exact ⟨CallDisclosure.recovered source ok.linked.approved,source.verified.stable⟩

theorem same (one : Signed p chain d t vs sig image args fee)
    (two : Signed p chain e u ws sig' file other cost)
    (eq : d.exchange.draft.payload = e.exchange.draft.payload) :
    bytes t.args = bytes u.args ∧ t.request.network = u.request.network ∧
    AccountHeader.identifier (EdPublic.derive c.sk).val =
      AccountHeader.identifier (EdPublic.derive c'.sk).val ∧
    d.prep.stable.created = e.prep.stable.created ∧ d.prep.stable.ttl = e.prep.stable.ttl ∧
    d.prep.stable.gas = e.prep.stable.gas ∧
    PayloadFee.rows d.prep.stable.fee = PayloadFee.rows e.prep.stable.fee := by
  have h := restored one
  rw [eq,restored two] at h
  have payment : cost = fee := congrArg CallPayload.Parts.fee h
  have limits := two.limits
  rw [payment,one.limits] at limits
  refine ⟨by rw [← metadata one,← metadata two,eq],?_,?_,
    congrArg CallPayload.Parts.created h.symm,congrArg CallPayload.Parts.ttl h.symm,Prod.mk.inj limits⟩
  · rw [← one.network.1,← two.network.1,h]
  · rw [← one.owner,← two.owner,h]

theorem independent (pk : c.pk = c'.pk) (net : d.sent.req.network = e.sent.req.network)
    (address : t.address = u.address) (method : t.method = u.method)
    (abi : t.signature.params = u.signature.params) (fields : t.args = u.args)
    (code : d.prep.stable.code.codeHash = e.prep.stable.code.codeHash)
    (created : d.prep.stable.created = e.prep.stable.created)
    (ttl : d.prep.stable.ttl = e.prep.stable.ttl)
    (gas : d.prep.stable.fee.gas = e.prep.stable.fee.gas)
    (charges : PayloadFee.rows d.prep.stable.fee = PayloadFee.rows e.prep.stable.fee) :
    rebuild p chain d t image = rebuild p chain e u image := by
  simp only [rebuild,MixedBinding.expected,ArgumentOperands.canonical,parts,PayloadBinding.quote,make,pk,net,
    address,method,abi,fields,code,created,ttl,gas,charges]
  rfl

end SoraSwap.PayloadDisclosure
