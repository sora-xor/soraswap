/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.I105Horner
import SoraSwap.Authority

/-! The I105 authority and the hexadecimal account header encode the same
identifier. Only the I105 text also selects the chain discriminant. -/
namespace SoraSwap.WireAuthority

open AccountHeader (identifier)
open Authority.Projection (authority)
open I105Horner.Projection (nativeText)
open I105Readings.Projection (decode resolve)
open SigningBoundary (Seed)
open SignedCalls (Context Sent)

theorem canonical (chain : UInt16) (pk : Seed) :
    nativeText chain (identifier pk.val) = authority chain pk ∧
    ∀ d id, decode d (authority chain pk) = some id ↔
      d = chain ∧ id = identifier pk.val := by
  refine ⟨(I105Horner.authority chain pk).1,?_⟩
  intro d id
  rw [I105Readings.decode_eq,I105Payload.native_eq,authority]
  exact I105.parse_render_iff (I105.ed_valid pk.val)

theorem resolved (chain : UInt16) (pk : Seed) :
    resolve (authority chain pk) = some (chain,identifier pk.val) := by
  rw [I105Readings.resolve_iff,← I105Readings.decode_eq]
  exact ((canonical chain pk).2 _ _).mpr ⟨rfl,rfl⟩

theorem wrong {d chain : UInt16} (pk : Seed) (different : d ≠ chain) :
    decode d (authority chain pk) = none := by
  rw [I105Readings.decode_eq,I105Payload.native_eq,authority]
  exact I105.wrong_chain (I105.ed_valid pk.val) different

variable {c : Context} {s : Sent c} {sig : String} {chain : UInt16}

theorem headers (proof : s.Evidence sig) :
    (∃ text, c.fields s.req.body "public_key_hex" = some text ∧
      SigningKeys.Projection.decode text.toList = some c.pk.val) ∧
    SignatureEncoding.decode s.wire.headers.publicKey = some c.pk.val ∧
    s.wire.headers.account = AccountHeader.hex (identifier c.pk.val) := by
  exact ⟨proof.controller,proof.headerKey,
    proof.headerAccount.trans (RequestSigning.account_digits c.pk.val)⟩

theorem linked (proof : s.Evidence sig)
    (body : c.fields s.req.body "authority" = some (authority chain c.pk)) :
    s.exchange.selected = authority chain c.pk ∧
    ∀ d id, decode d s.exchange.selected = some id ↔
      d = chain ∧ s.wire.headers.account = AccountHeader.hex id := by
  have same := Option.some.inj (proof.authority.symm.trans body)
  refine ⟨same,?_⟩
  intro d id
  rw [same,(canonical chain c.pk).2,(headers proof).2.2]
  exact and_congr_right fun _ =>
    ⟨fun eq => congrArg AccountHeader.hex eq.symm,fun eq => (AccountHeader.hex_injective eq).symm⟩

end SoraSwap.WireAuthority
