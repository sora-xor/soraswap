/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterKey
import SoraSwap.BrowserDisclosure
import SoraSwap.AssetDisclosure

/-!
What the earliest browser release actually shows. The shape guarantee
concerns payload names. The argument values, transaction, fees, public
identifier and signatures are visible. No secrecy of these data is assumed.
-/
namespace SoraSwap.WriterDisclosure
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open BrowserDisclosure (visible released publish transport)
open NestedDisclosure (decoded Occurs classify)
open AssetIntent (Ticket)
open Privacy (Tree)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {j k : Nat} {t : Ticket} {req : Accepted}
  {d : Delivery (p.context j)} {entries : List AssetAccess.Entry}

structure Fields (p : Population) (t : Ticket) (j : Nat) (d : Delivery (p.context j)) : Prop where
  body : (visible d).payload = AssetPayload.encode t.args
  authority : some (visible d).authority = t.fields "authority"
  contract : (visible d).address = t.address
  method : (visible d).entrypoint = t.method
  publicKey : (visible d).verificationKey = (p.verification t.key).val
  wire : d.wire = publish (p.json j) (visible d) (released d)
  payload : ∀ depth, 2 ≤ depth →
    let view := decoded String.toLower depth (visible d).payload
    Privacy.SafeRequest view ∧
      (∀ key ∈ Privacy.Source.requestKeys, ∀ value, ¬ Occurs key value view) ∧
      (∀ key value, Occurs key value view ↔
        ∃ arg ∈ t.args, classify id arg.1 = key ∧ Tree.text arg.2 = value)

theorem verified {users : MultiSigner.Directory} {network : CanonicalRequest.Bytes}
    (abi : AssetABI.Complete entries AssetSignatures.all)
    (valid : AssetIntent.Valid network users AssetSignatures.all t)
    (same : t.request = req.val) (codec : p.fields j = BodyCodec.decode)
    (signed : WriterKey.Signed (p := p) users t.key req (WriterBody.input t) j d) :
    Fields p t j d := by
  have read : t.fields = (p.context j).fields d.sent.req.body := by
    rw [AssetIntent.Ticket.fields,same,signed.request,← codec]
    rfl
  have evidence := BrowserDisclosure.verified d
  have payload : (visible d).payload = t.fields "payload" := by
    rw [read,evidence.payload]
    rfl
  refine ⟨payload.trans (valid.payload abi).1.symm,?_,?_,?_,?_,
    BrowserDisclosure.reconstruct d,?_⟩
  · rw [read,evidence.authority]; rfl
  · exact Option.some.inj (evidence.address.symm.trans (read ▸ valid.address))
  · exact Option.some.inj (evidence.entry.symm.trans (read ▸ valid.entry))
  · rw [signed.publicKey]; rfl
  intro depth enough
  rw [payload]
  have shape := AssetDisclosure.checked abi valid AssetDisclosure.ascii_lower depth enough
  exact ⟨shape.clean,shape.missing,shape.occurs⟩

/-- Keeping the disclosed fields and the two released signatures fixed
    fixes the complete HTTP body and headers, even across different
    signer populations. Equality of secrets is not a premise. -/
theorem sameTransport {q : Population} {other : Ticket} {e : Delivery (q.context k)}
    (one : Fields p t j d) (two : Fields q other k e)
    (json : p.json j = q.json k) (fields : visible d = visible e)
    (sigs : released d = released e) : transport d.wire = transport e.wire := by
  rw [one.wire,two.wire,json,fields,sigs]

end SoraSwap.WriterDisclosure
