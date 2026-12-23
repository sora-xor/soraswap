/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdReuse
import SoraSwap.EdDelivery

/-! What accepting the same canonical signature text on two messages implies.
A collision here is equality after reduction modulo the group order. -/
namespace SoraSwap.SignatureReuse
open EdDelivery (Evidence Checked verify verify_iff)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SignatureEncoding (candidate candidate_iff)
open SigningResult.Projection (RunTool)
open EdReuse (input reduced Collides)

variable {pk sk : Seed} {msg other raw : Bytes} {sig : String} {tool : RunTool}

theorem evidence (ok : Checked tool sk pk msg sig) : Evidence pk msg sig := by
  obtain ⟨bs,_,_,_,_,text,_,proof,_⟩ := ok
  exact ⟨bs,(candidate_iff.mp text).2,proof⟩

theorem recover (ok : Evidence pk msg sig) (decoded : candidate sig = some raw) :
    EdVerify.Verified pk msg raw := by
  obtain ⟨bs,eq,valid⟩ := ok
  obtain rfl := Option.some.inj ((candidate_iff.mpr ⟨valid.1,eq⟩).symm.trans decoded)
  exact valid

theorem recheck (binding : EdPublic.Conforms sk pk)
    (first : Evidence pk msg sig) (decoded : candidate sig = some raw) :
    verify pk other sig = true ↔ (input pk other raw).length < 2^125 ∧
      reduced pk msg raw = reduced pk other raw := by
  rw [verify_iff,← EdReuse.reuse binding (recover first decoded)]
  exact ⟨fun ok => recover ok decoded,fun ok => ⟨raw,(candidate_iff.mp decoded).2,ok⟩⟩

def Collision (pk : Seed) (msg other : Bytes) (sig : String) : Prop :=
  ∃ raw, candidate sig = some raw ∧ EdVerify.Verified pk msg raw ∧
    EdVerify.Verified pk other raw ∧ Collides pk msg other raw

theorem explain (binding : EdPublic.Conforms sk pk)
    (first : Evidence pk msg sig) (second : Evidence pk other sig) :
    msg = other ∨ Collision pk msg other sig := by
  by_cases same : msg = other
  · exact .inl same
  obtain ⟨bs,eq,valid⟩ := first
  have dec := candidate_iff.mpr ⟨valid.1,eq⟩
  have next := recover second dec
  exact .inr ⟨bs,dec,valid,next,EdReuse.collision binding valid next same⟩

theorem exact (binding : EdPublic.Conforms sk pk) (first : Evidence pk msg sig) :
    verify pk other sig = true ↔ msg = other ∨ Collision pk msg other sig := by
  rw [verify_iff]
  constructor
  · exact explain binding first
  · rintro (rfl | ⟨bs,dec,_,proof,_⟩)
    · exact first
    · exact ⟨bs,(candidate_iff.mp dec).2,proof⟩

theorem distinct (hit : Collision pk msg other sig) : msg ≠ other := by
  obtain ⟨_,_,_,_,ne,_⟩ := hit
  exact fun eq => ne (eq ▸ rfl)

end SoraSwap.SignatureReuse
