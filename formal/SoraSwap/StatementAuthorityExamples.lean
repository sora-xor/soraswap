/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementAuthority
import SoraSwap.EdVectors

/-!
Synthetic read authorization for the published RFC 8032 §7.1 test 1
key pair. The signature covers the complete 269-byte statement challenge.
The repeated octets are fixture values for the server inputs.
-/
namespace SoraSwap.StatementAuthorityExamples
open StatementMessage (Claim encode)
open StatementAuthority (Attempt accepts)

def word (n : UInt8) : StateRoot.Word := ⟨List.replicate 32 n,by simp⟩

def claim : Claim where
  network := List.replicate 32 51
  chain := 369
  opening := word 1
  audience := word 2
  channel := word 3
  nonce := word 4
  issued := 100
  expires := 200
  account := 0
  definition := 7
  scope := none
  publicKey := EdVectors.public1
  snapshot := word 5

def signature : String :=
  "lwgYpawQynf+P4dOII/yb8R4nqIMWv9jFQNWX77umjN5l7cTpRT3ynF7bgh7CvGciFSCaxYIvqrGOmpEd2X1Dg=="

def attempt : Attempt := ⟨⟨word 2,word 3,150⟩,⟨word 4,signature⟩⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem accepted : accepts claim attempt = true := by
  refine StatementAuthority.accepts_iff.mpr ⟨rfl,rfl,rfl,by decide,by decide,
    StatementAuthority.key_iff.mp (StatementAuthority.derived EdVectors.conforms.1),
    EdDelivery.verify_iff.mp ?_⟩
  decide +kernel

theorem expired :
    accepts claim {attempt with context := {attempt.context with now := 200}} = false := by
  decide +kernel

theorem wrongChannel :
    accepts claim {attempt with context := {attempt.context with channel := word 6}} = false := by
  decide +kernel

/-- The original signature covers the unscoped definition. A scoped
    balance with scope ID zero is a different request. -/
theorem wrongScope : accepts {claim with scope := some 0} attempt = false := by
  rw [Bool.eq_false_iff]
  intro ok
  have signed := (StatementAuthority.accepts_iff.mp ok).signed
  have bad : EdDelivery.verify EdVectors.public1 (encode {claim with scope := some 0})
      signature = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans (EdDelivery.verify_iff.mpr signed))

end SoraSwap.StatementAuthorityExamples
