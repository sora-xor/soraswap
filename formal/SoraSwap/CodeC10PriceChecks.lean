/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PriceDebit
import SoraSwap.CodeC10PrincipalChecks

/-! Charge the public windows of the checked synthetic caller. -/
namespace SoraSwap.CodeC10PriceChecks
open CodeC10PrincipalChecks (ctx fixture move stop registered minted burned transferred)
open CodeC10PrincipalFrame (Frame issue)
open CodeC10GuestQueue (Window)
open CodeC10HostFrame (Request)
open CodeC10PriceSchedule (schedule reserve bytes check)
open CodeC10PriceDebit (debit Fits Payment)
open CodeC10ReturnGas (maximum)
set_option maxRecDepth 20000

-- Reuse the exact windows from the principal checks, including their register banks.
private def window {w : Window} {r : Request 2} (_ : issue ctx fixture w = some r) := w

theorem prices :
    check ctx fixture (window registered) = some ⟨406080,200⟩ ∧
    check ctx fixture (window minted) = some ⟨411136,150⟩ ∧
    check ctx fixture (window burned) = some ⟨411136,150⟩ ∧
    check ctx fixture (move 0) = some ⟨180,180⟩ := by
  simp only [check,window,registered,minted,burned,transferred,bind,pure,Option.bind_some]
  decide +kernel

private def charge (w : Window) (before : Nat) :=
  let p := schedule fixture w
  debit maximum before p.quoted (.success p.actual)

-- The smallest admitted balance still returns the unused reservation.
theorem boundaries :
    charge (window registered) 406084 = .shortQuote 406079 ∧
    charge (window registered) 406085 = .paid 405880 ∧
    charge (window minted) 411140 = .shortQuote 411135 ∧
    charge (window minted) 411141 = .paid 410986 ∧
    charge (window burned) 411140 = .shortQuote 411135 ∧
    charge (window burned) 411141 = .paid 410986 ∧
    charge (move 0) 184 = .shortQuote 179 ∧
    charge (move 0) 185 = .paid 0 := by decide +kernel

theorem refusal :
    charge (move 0) 4 = .shortOpcode 4 ∧
    debit 411150 411150 411136 (.rejected none) = .stopped 9 ∧
    debit 411150 411150 411136 (.rejected (some 150)) = .stopped 410995 ∧
    debit 185 185 180 (.success 181) = .exceeded ∧
    debit 185 185 180 (.rejected (some 181)) = .exceeded := by decide +kernel

theorem ceiling :
    reserve 0 = 397312 ∧ reserve 891 = 454336 ∧
    reserve ((maximum - 397312) / 64) = maximum - 63 ∧
    reserve ((maximum - 397312) / 64 + 1) = maximum ∧
    reserve maximum = maximum ∧
    charge (move 0) maximum = .paid (maximum - 185) := by decide +kernel

-- Two occurrences at the same window each pay the instruction and host costs.
theorem repeated :
    let price := schedule fixture (window minted)
    let first : Payment := ⟨411296,price⟩
    let second : Payment := ⟨first.next,price⟩
    Fits 411296 411296 first ∧ first.next = 411141 ∧
    Fits 411296 first.next second ∧ second.next = 410986 ∧
    ¬ Fits 411296 second.next ⟨second.next,price⟩ ∧
    ¬ Fits 411296 first.next first := by decide +kernel

-- The header sum counts aliases. Matching the price alone cannot
-- turn three asset pointers into a typed mint.
theorem aliases :
    let w : Window := ⟨0x22,fun _ => (move 0).regs 12⟩
    bytes fixture w = 216 ∧ schedule fixture w = ⟨411136,150⟩ ∧
    check ctx fixture w = none := by decide +kernel

private def privateByte (i : Nat) : Frame :=
  {fixture with target := {fixture.target with labels := [⟨i,i+1⟩]}}

theorem hidden :
    check ctx (privateByte (stop-1)) (move 0) = none ∧
    check ctx (privateByte 67) (window registered) = none ∧
    check ctx {fixture with target := {fixture.target with tags := [14]}} (move 0) = none :=
  by decide +kernel

end SoraSwap.CodeC10PriceChecks
