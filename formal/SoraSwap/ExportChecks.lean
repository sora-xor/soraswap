/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionExample
import SoraSwap.ExportProof

/-! Synthetic interoperability tests stop at the private transport
boundary. This fixture carries no usable wallet or live receipt. -/
namespace SoraSwap.ExportChecks
open ExportGate (Policy Envelope receive)
open ExportSample (sample wire signature publicKey cut deliveries clock word rust)
open ExportCodec (parse nat)

set_option maxRecDepth 131072
set_option maxHeartbeats 60000000

def policy : Policy := ⟨publicKey,cut,2150⟩
def envelope : Envelope := ⟨wire,signature⟩

theorem delivered : receive policy envelope = some sample := by
  apply ExportGate.accepted.mpr
  exact ⟨by decide +kernel,by decide +kernel,StatementAuthority.key_iff.mp ExportSample.signed.1,
    EdDelivery.verify_iff.mp ExportSample.signed.2,rust,rfl,rfl,by decide +kernel,
    by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,EmissionExample.representable⟩

theorem differentRoot :
    receive {policy with expected := {cut with result := word 9}} envelope = none :=
  ExportGate.wrongCut (r := sample) rust fun eq =>
    (by decide +kernel : cut.result ≠ word 9) (congrArg KeyedReceipt.Cut.result eq)

theorem shortLimit : receive {policy with budget := 2149} envelope = none :=
  ExportGate.overBudget (by decide +kernel)

theorem identity : receive {policy with key := EdEncoding.pack EdCurve.neutral} envelope = none :=
  ExportGate.wrongKey fun ok => by
    have h := StatementAuthority.key_iff.mpr ok
    rw [StatementAuthority.reject_identity] at h
    contradiction

theorem oversizedSlot (p : Policy) (sig : String) :
    receive p ⟨ExportRecord.write (EmissionInput.document (EmissionExample.message (2^64))),sig⟩ =
      none :=
  ExportGate.impossible EmissionExample.noSubstitute

theorem unsigned : receive policy {envelope with signature := ""} = none :=
  ExportGate.wrongSignature (by rw [← EdDelivery.verify_iff]; decide +kernel)

/-- Flip the last bit of the final permission, keeping the same byte count. -/
theorem changedPermission :
    receive policy {envelope with wire := wire.dropLast ++ [114]} = none :=
  ExportGate.wrongSignature (by rw [← EdDelivery.verify_iff]; decide +kernel)

theorem extra (p : Policy) :
    receive p {envelope with wire := wire ++ [0]} = none := by
  apply ExportGate.malformed
  exact rust ▸ ExportRecord.noRemainder sample (extra := [0]) (by decide)

theorem wrongDomain : receive policy {envelope with wire := 0 :: wire} = none :=
  ExportGate.malformed (by decide +kernel)

theorem noncanonical : ExportCodec.readNat [128,0] = some (0,[]) ∧
    parse nat [128,0] = none ∧ parse nat [128] = none ∧ parse nat [128,1] = some 128 := by
  decide +kernel

theorem malformedBody :
    parse ExportCodec.bool [2] = none ∧ parse ExportEffects.change [3] = none ∧
    parse (ExportList.optional nat) [2] = none ∧ parse ExportCodec.word [1,0] = none ∧
    parse (ExportList.many nat) [2,1] = none := by decide +kernel

theorem incomplete :
    ExportGate.layout policy {sample with transactions := {deliveries with outputCount := 1}} = false ∧
    ExportGate.layout policy {sample with clock := {clock with traces := clock.traces.reverse}} = false ∧
    ExportGate.layout policy {sample with paths := []} = false ∧
    ExportGate.layout policy {sample with entries := sample.entries.reverse} = false := by
  decide +kernel

end SoraSwap.ExportChecks
