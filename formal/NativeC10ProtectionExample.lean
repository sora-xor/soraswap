/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Protection
import NativeC10PrivacyExample

/-!
The retained four-call example admits direct payment. A separate synthetic
log inserts a round trip between the transfer and burn. Both participants
end with the same balances as before the round trip, but each is charged
an extra gross debit. This second log exercises the observer in isolation.
-/
namespace SoraSwap.NativeC10ProtectionExample
open NativeC10Protection (check)
open NativeC10Privacy (View)
open NativeC10PrivacyExample (host view secondMint unresolved attached)
open NativeC10Example (batch)
open NativeC10Host.Example (layout)
open NativeProgramExample (opening creation)
open NativeFunding (payer vault transfer)
open NativeHandlerIssuance (mintEvent burnEvent)
open SignedFunding (unit)

def journal := batch.filterMap fun e => CodeC10HostQueue.project e.instruction
def allow (protect : Iroha.AccountId → Bool) (budget : Nat) (tr : View 2) :=
  check layout protect (fun _ => budget) opening.numeric.ledger journal tr

theorem approved :
    allow (fun _ => true) 0 view = true ∧
    allow (fun _ => false) unit secondMint = false ∧
    allow (fun _ => false) unit unresolved = false := by
  refine ⟨?_,?_,rfl⟩
  · rw [attached]
    decide +kernel
  · unfold allow check
    rw [NativeC10PrivacyExample.rollback.1]

def roundTrip : List Iroha.LedgerEvent :=
  [creation,mintEvent,transfer,.move vault payer unit,transfer,burnEvent]

def modified : View 2 := ⟨host batch,some ⟨none,roundTrip⟩⟩

theorem refunded :
    NativeC10Charges.extra opening.numeric.ledger (journal.map layout.event) roundTrip payer = unit ∧
    NativeC10Charges.extra opening.numeric.ledger (journal.map layout.event) roundTrip vault = unit ∧
    allow (fun _ => false) unit modified = true ∧
    allow (fun _ => false) (unit - 1) modified = false ∧
    allow (fun a => decide (a = payer.account)) unit modified = false ∧
    allow (fun a => decide (a = vault.account)) unit modified = false := by
  decide +kernel

end SoraSwap.NativeC10ProtectionExample
