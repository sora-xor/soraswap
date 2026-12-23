/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverMove
import SoraSwap.CodeC10ReserveFunding

/-! Check both scalar openings against a single synthetic root at the
signed cover address. The expected values come from the payment frames. -/
namespace CoverState
open SoraSwap
open GuestCover (senderId)
open CoverPayment (ticket resolution)
open CodeC10ReserveStore
open StateRoot (key sharedBits)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 512

def packet : CodeC10ReservePacket.Packet :=
  ⟨IdentifierFrame.envelope senderId, IdentifierFrame.envelope (CodeC10PrincipalChecks.user 18),
   IdentifierFrame.envelope CodeC10PrincipalChecks.coin, CodeC10PrincipalChecks.amount⟩

def db : StatePoint.Store :=
  some (.fork 0 (sharedBits (key (accountPath ticket)) 0)
    (.entry (accountPath ticket) (accountValue packet))
    (.entry (assetPath ticket) (assetValue packet)))

def proofs := StateOpening.openings db (journal ticket packet)

theorem fits : StatePoint.size db < 2^64 := by decide

theorem safe : ¬ StateJournal.ConflictAt db proofs := by
  unfold StateJournal.ConflictAt StateRoot.Conflict
  decide +kernel

theorem rooted :
    check (CodeC10PrincipalValue.context IdentifierSamples.profile CoverPayment.chain resolution)
      ticket packet (1 : Fin 2) 7 (StatePoint.commitment db) proofs = true := by decide +kernel

theorem missing :
    check (CodeC10PrincipalValue.context IdentifierSamples.profile CoverPayment.chain resolution)
      ticket packet (1 : Fin 2) 7 (StatePoint.commitment db) (proofs.take 1) = false := by
  decide +kernel

theorem wrongValue :
    check (CodeC10PrincipalValue.context IdentifierSamples.profile CoverPayment.chain resolution)
      ticket { packet with destination := packet.source } (0 : Fin 2) 7
      (StatePoint.commitment db) proofs = false := by decide +kernel

open Lean in
run_elab do
  for name in #[`CoverState.fits, `CoverState.safe, `CoverState.rooted,
                `CoverState.missing, `CoverState.wrongValue] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end CoverState
