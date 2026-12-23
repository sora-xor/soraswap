/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverPoints
import SoraSwap.CodeC10ReservePrivacy

/-! Reconstruct the ordered service boundaries of the retained cover guest. -/
namespace CoverState
open SoraSwap
open GuestCover (guest payment senderId observation)
open GuestPrincipal (quantity)
open CoverPayment hiding packet
open IdentifierSamples (profile)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 512

def reader := CodeC10PrincipalValue.context profile chain resolution

open CodeC10ReserveTrace (image scheduleOf schedule guards publication accounting)
open CodeC10StateTrace (trace)

theorem complete : guest.done.isSome = true := by decide +kernel
theorem layout : image guest.image.file := by decide +kernel
theorem started : (trace guest).isSome := by decide +kernel
def edges := (trace guest).get started
theorem sequence : scheduleOf edges = schedule := by decide +kernel
theorem conditions : guards guest edges := by decide +kernel
theorem sent : publication edges := by decide +kernel
theorem recorded : accounting edges guest.image.file := by decide +kernel
theorem atPayment : edges[14]?.isSome := by decide +kernel
def edge := edges[14]?.get atPayment

open Lean in
run_elab do
  for name in #[`CoverState.complete, `CoverState.layout, `CoverState.sequence,
                `CoverState.conditions, `CoverState.sent, `CoverState.recorded, `CoverState.atPayment] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end CoverState
