/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Settlement

/-!
Shared by both pinned Lean toolchains. The other payer's amount is
already converted into ledger units, including any fee. A successful
local inbound must retire exactly that much custody with no local packet.
The identity and provenance of the remote record are checked separately.
-/
namespace SoraSwap.BridgeReconciliation
open Settlement (Registry State Call Controls settle operation)
open Ledger (Op Admit)

variable {n : Nat}

def check (c : Registry n) (s t : State n) (e : Call n) (units : Nat)
    (packet : Option (Op n)) : Bool :=
  !e.outgoing && !s.consumed e.id && t.consumed e.id && packet.isNone &&
    decide (0 < units) &&
    t.locked (c.key e.route) + units == s.locked (c.key e.route)

variable {c : Registry n} {s t : State n} {p : Controls n} {e : Call n} {auth : Admit n}
  {caller recipient : Fin n}

theorem exact_amount (paid : settle c p auth s e = some t)
    (inbound : e.direction = .receive caller recipient)
    (localAsset : c.homeDomain (c.key e.route) = 0) (units : Nat) :
    check c s t e units (operation c e) = true ↔
      recipient = c.vault (c.key e.route) ∧ e.amount = units := by
  obtain ⟨_,fresh,used,_⟩ := Settlement.incoming_guard paid inbound
  have positive := (Settlement.route_guard paid).2.2.2
  have flow := Settlement.locked_delta paid (c.key e.route)
  simp [Settlement.localFlow,Call.outgoing,inbound,localAsset] at flow
  by_cases same : recipient = c.vault (c.key e.route)
  · simp [check,operation,fresh,used,Call.outgoing,inbound,localAsset,same]
    omega
  · simp [check,operation,inbound,localAsset,same]

theorem retired (paid : settle c p auth s e = some t)
    (inbound : e.direction = .receive caller recipient)
    (localAsset : c.homeDomain (c.key e.route) = 0) {units : Nat}
    (passed : check c s t e units (operation c e) = true) :
    t.ledger = s.ledger ∧ t.consumed e.id = true ∧
    t.locked (c.key e.route) + units = s.locked (c.key e.route) := by
  have same := ((exact_amount paid inbound localAsset units).mp passed).1
  have idle : t.ledger = s.ledger := by
    simpa [localAsset,same] using Settlement.inbound_exact paid inbound
  simp only [check,Bool.and_eq_true,beq_iff_eq] at passed
  exact ⟨idle,passed.1.1.1.2,passed.2⟩

end SoraSwap.BridgeReconciliation
