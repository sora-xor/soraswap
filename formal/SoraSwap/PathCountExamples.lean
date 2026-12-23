/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathPayments

/-! Exercise the reviewed contract bodies and the count and order policy. -/
namespace SoraSwap.PathCountExamples
open AssetPath (Runs)
open PathCounts (permits)
open PathDisclosure (code)
open PathSpectrum (sizes)

def tick := AssetRoutes.«dlmm_hooks.hook_manager.native_twamm_tick»
def vault := "vaults.manager.deposit"
def lock := "bridge.sccp_bridge.lock_to_remote"
def inbound := "bridge.sccp_bridge.finalize_inbound"

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem tickCounts (n : Nat) :
    (∃ word, Runs AmountRoute.root tick word ∧ word.length = n) ↔
    n = 0 ∨ 2 ≤ n ∧ n ≤ 256 := by
  have checked : sizes tick = [(0,0),(2,256)] := by decide +kernel
  rw [← PathSpectrum.sizes_iff,checked]
  simp [PathIntervals.Has,or_and_right,exists_or]

theorem tickOrder :
    permits AmountRoute.root [] = true ∧
    permits AmountRoute.root [.transfer] = false ∧
    permits AmountRoute.root [.transfer,.transfer] = true ∧
    permits AmountRoute.root (List.replicate 256 .transfer) = true ∧
    permits AmountRoute.root (List.replicate 257 .transfer) = false ∧
    permits AmountRoute.root [.transfer,.mint] = false := by
  decide +kernel

theorem deposit :
    permits vault [] = false ∧ permits vault [.transfer,.mint] = true ∧
    permits vault [.mint,.transfer] = false ∧ permits vault [.transfer,.transfer] = false := by
  decide +kernel

theorem ambiguous :
    permits lock [.transfer] = true ∧ permits lock [.burn] = true ∧
    permits inbound [.transfer] = true ∧ permits inbound [.mint] = true ∧
    (code lock [.transfer]).1 = (code lock [.burn]).1 ∧
    (code inbound [.transfer]).1 = (code inbound [.mint]).1 ∧
    code lock [.transfer] ≠ code lock [.burn] ∧ code inbound [.transfer] ≠ code inbound [.mint] := by
  decide +kernel

/-- A quote and a stopped route contribute no completed payment. Repeated
    identical completed routes remain separate. -/
theorem repeated :
    PathPayments.fills [(.config,some (.venue true)),(.quote true 10 0,some (.amount 7)),
      (.route true 10 5,some (.amount 7)),(.route true 10 5,none),
      (.route true 10 5,some (.amount 7))] = [⟨true,10,5,7⟩,⟨true,10,5,7⟩] := by
  decide +kernel

end SoraSwap.PathCountExamples
