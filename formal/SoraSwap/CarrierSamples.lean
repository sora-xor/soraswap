/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallPayloadSamples
import SoraSwap.CarrierSources

namespace SoraSwap.CarrierSamples
open SigningFiles (Bytes)
open AssetPayload (Fields)
open CarrierSources (ids Source)
open CallPayload (transactionId)

def label (c : Char) := String.ofList (List.replicate 63 c)

/-- Extra finite decisions for the largest synthetic token sale. The
native comparison also parses and round-trips this exact domain. -/
def profile : IdSyntax.Profile :=
  { IdentifierSamples.profile with
    uts46 := fun s => IdentifierSamples.profile.uts46 s || s == label 'a' || s == label 'b' }

def live := CallPayloadSamples.withProfile profile

theorem boundary : IdSyntax.Label profile (label 'a') ∧ IdSyntax.Label profile (label 'b') := by
  decide +kernel

theorem exactLabels (s : String) : profile.uts46 s = true ↔
    s = "soraswap" ∨ s = "universal" ∨ s = label 'a' ∨ s = label 'b' := by
  simp [profile,IdentifierSamples.profile,or_assoc]

theorem hashes {chain : UInt16} {root address : String} {fields : Fields}
    {net authority fee md raw message id : Bytes} {created ttl gas : Nat}
    {rows : List (Nat × String × Nat × Nat)}
    (ok : live chain root fields address net authority created ttl gas rows fee md raw message id = true) :
    PayloadHash.signing raw = message ∧ transactionId raw = id ∧
    ∀ result, ∀ left right : List Source,
      ids (left ++ .tracked ⟨raw,result⟩ :: right) = ids left ++ id :: ids right := by
  simp only [live,CallPayloadSamples.withProfile,Option.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,⟨_,sign⟩,key⟩ := ok
  exact ⟨sign,key,by simp [ids,CarrierSources.identify,key]⟩

end SoraSwap.CarrierSamples
