/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignedCalls

/-! Exact public spellings emitted by the detached request builder.
The conclusions concern successful sends before transport. -/
namespace SoraSwap.WireSpelling

open SignedCalls (Context Sent)
open SigningFiles (Bytes)

variable {c : Context}

theorem canonical (s : Sent c) :
    s.wire.headers.publicKey = SignatureEncoding.encode c.pk.val ∧
    c.fields s.req.body "public_key_hex" = some (String.ofList (SigningKeys.digits false c.pk.val)) := by
  obtain ⟨_,proof⟩ := s.evidence
  rw [proof.body,DetachedSigning.reconstruct s.ok]
  simp only [DetachedSigning.publish,DetachedSigning.visible,RequestSigning.normalized c.pk s.controller,
    (SigningKeys.decode_digits false c.pk.val).1,Option.getD_some]
  exact ⟨trivial,rfl⟩

theorem matches_iff (s : Sent c) (header body : String) (timestamp nonce : Bytes) :
    (s.wire.headers.publicKey = header ∧ c.fields s.req.body "public_key_hex" = some body ∧
      s.wire.headers.timestamp = timestamp ∧ s.wire.headers.nonce = nonce) ↔
    (header = SignatureEncoding.encode c.pk.val ∧
      body = String.ofList (SigningKeys.digits false c.pk.val) ∧
      timestamp = CanonicalRequest.decimal s.req.timestamp ∧ nonce = s.req.nonce) := by
  obtain ⟨_,proof⟩ := s.evidence
  rw [(canonical s).1,(canonical s).2,Option.some.injEq,proof.freshnessFields.1,proof.freshnessFields.2]
  exact and_congr eq_comm (and_congr eq_comm (and_congr eq_comm eq_comm))

end SoraSwap.WireSpelling
