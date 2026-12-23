/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientIdentity
import SoraSwap.RequestSigning

/-! Pin the typed signing network to the Taira selection in the client
identity model. The chain UUID, account discriminant and signed network
bytes are distinct inputs. -/
namespace SoraSwap.WireNetwork

open RequestSigning.Projection (Network network)
open ClientIdentity (Identity Present Request)
open SigningFiles (Bytes)
open CanonicalRequest (Accepted signed)

def taira : Network :=
  ⟨[0x82,0x53,0x1C,0xE8,0xEA,0xE8,0xBF,0xF6,
    0xBE,0xEC,0xA4,0x69,0x8B,0xFD,0x13,0xA3,
    0xBC,0x8B,0xEC,0x5F,0x0E,0xE0,0xD2,0x3D,
    0x42,0x8C,0x97,0xFC,0x17,0xAB,0x0F,0x3B],rfl⟩

theorem literal : RequestSigning.identifier taira = ClientIdentity.Source.taira.network := by
  decide +kernel

theorem parsed : network ClientIdentity.Source.taira.network = some taira := by
  exact RequestSigning.network_iff.mpr literal.symm

theorem same {n m : Network} (eq : n.bytes = m.bytes) : n = m := by
  cases n
  cases m
  cases eq
  rfl

theorem selected {env : Present} {q : Request} {result : Identity}
    (ok : ClientIdentity.select ClientIdentity.Source.taira env q = some result) :
    result.chain = "fc56984b-2be7-431d-840e-21514d1883f0" ∧
    result.discriminant = 369 ∧ network result.network = some taira ∧
    q.chain = result.chain ∧ q.chain ≠ "809574f5-fee7-5e69-bfcf-52451e42d50f" ∧
    ClientIdentity.readNetwork q = some (RequestSigning.identifier taira) ∧
    ClientIdentity.NoOverrides env := by
  obtain ⟨⟨clear,chain,source,_⟩,rfl⟩ := (ClientIdentity.selected _ _ _).mp ok
  refine ⟨rfl,rfl,parsed,chain,?_,?_,clear⟩
  · rw [chain]
    decide
  · rw [literal]
    exact (ClientIdentity.exact_source _ _).mpr source

theorem separate {r s : Accepted} (diff : r.val.network ≠ s.val.network)
    (sha : Bytes → Bytes) : signed sha r.val ≠ signed sha s.val := by
  exact fun eq => diff ((CanonicalRequest.signed_iff r.property s.property sha).mp eq).1

end SoraSwap.WireNetwork
