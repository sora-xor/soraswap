/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentHash
import SoraSwap.PayloadHash
import SoraSwap.ClientEcho

/-! Artifact identity binds the complete supplied image, including its execution header, under the IVM artifact domain. Equality is only claimed up to the marked digest. -/
namespace SoraSwap.CallArtifact

open SigningFiles (Bytes)
open ArgumentHash (hex)
open DetachedSigning.Projection (mark)

def domain : Bytes := ClientEcho.utf8 "iroha:ivm:contract-artifact:v1" ++ [0]
def message (image : Bytes) := domain ++ image
def code (image : Bytes) := PayloadHash.signing (message image)
def literal (image : Bytes) := hex (code image)

def Valid (image : Bytes) := (message image).length < 2^128

instance (image : Bytes) : Decidable (Valid image) := by unfold Valid; infer_instance

variable {image other : Bytes} {s : String}

theorem whole : message image = message other ↔ image = other := by
  simp [message]

theorem size (image : Bytes) : (code image).length = 32 :=
  PayloadHash.signing_length _

theorem low (image : Bytes) : ∃ front last, front.length = 31 ∧
    code image = front ++ [last] ∧ last.toNat % 2 = 1 := by
  obtain ⟨front,b,n,_,eq,odd⟩ := PayloadHash.marked (message image)
  exact ⟨front,_,n,eq,odd⟩

theorem exact :
    Valid image ∧ literal image = s ↔
    ∃ out, PayloadHash.Conforms (message image) out ∧ hex (mark out) = s := by
  constructor
  · rintro ⟨ok,rfl⟩
    exact ⟨_,(PayloadHash.exact ..).mpr ⟨ok,rfl⟩,rfl⟩
  · rintro ⟨out,h,eq⟩
    obtain ⟨ok,rfl⟩ := (PayloadHash.exact ..).mp h
    exact ⟨ok,eq⟩

theorem same : literal image = literal other ↔ code image = code other :=
  ⟨ArgumentHash.hex_injective,congrArg hex⟩

theorem comparison : literal image = literal other ↔
    PayloadHash.digest (message image) = PayloadHash.digest (message other) ∨
    DetachedSigning.LastBit (PayloadHash.digest (message image)) (PayloadHash.digest (message other)) :=
  same.trans (PayloadHash.pair ..)

end SoraSwap.CallArtifact
