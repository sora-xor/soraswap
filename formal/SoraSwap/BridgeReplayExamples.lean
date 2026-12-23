/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeBatch
import SoraSwap.BridgeAuthority
import SoraSwap.BridgeRegistryExamples

/-!
Pay a listing fee and use two different routes for locking and releasing.
Replay the full ledger with the fee, and the settlement-only state machine
starting with the post-fee balance. No native SCCP admission is asserted.
-/
namespace SoraSwap.BridgeRegistryExamples
open BridgePublic

def opening : Ledger.State 7 where
  balance c who := if c = 100 ∧ who = 4 then 15 else 0
  supply c := if c = 100 then 15 else 0
  policy c := if c = 100 then .unlimited else .absent

def allow : Ledger.Admit 7 := fun _ _ => true

def pay (a b : Fin 7) (q : Nat) : Ledger.Op 7 := ⟨100,.transfer a b q⟩

def paid := Ledger.commit allow opening [pay 4 5 2]
def escrowed := Ledger.commit allow paid [pay 4 5 10]
def closing := Ledger.commit allow escrowed [pay 5 6 4]

theorem opening_backed : Ledger.Backed opening := by
  intro c
  by_cases eq : c = 100
  · subst c
    decide
  simp [opening,eq,List.finRange]

theorem ordered_payments :
    events.filterMap released.queue = [pay 4 5 2,pay 4 5 10,pay 5 6 4] ∧
    Ledger.run allow opening (events.filterMap released.queue) = some closing :=
  ⟨rfl,rfl⟩

theorem local_ledger :
    Ledger.Backed closing ∧ closing.balance 100 4 = 3 ∧ closing.balance 100 5 = 8 ∧
    closing.balance 100 6 = 4 ∧ closing.supply 100 = 15 ∧
    View.held released released 5 100 (events.filterMap Event.listing) = 6 ∧
    (∀ who c, (closing.balance c who : Int) - opening.balance c who =
        released.balance c who - deployed.balance c who ∧
      (closing.supply c : Int) - opening.supply c = released.supply c - deployed.supply c) := by
  have localOnly : ∀ e ∈ events, released.localOnly e := by
    intro e _ call _
    rfl
  have backed := Ledger.batch_preserves allow (events.filterMap released.queue) opening_backed
  rw [Ledger.commit,ordered_payments.2] at backed
  exact ⟨backed,rfl,rfl,rfl,rfl,rfl,history.local_batch init.ready ordered_payments.2 localOnly⟩

theorem release_bound :
    ((events.filterMap Event.call).map (Settlement.localFlow released.catalog 7 false)).sum ≤
      ((events.filterMap Event.call).map (Settlement.localFlow released.catalog 7 true)).sum ∧
    View.held released released 5 100 (events.filterMap Event.listing) +
      opening.balance 100 5 ≤ (closing.balance 100 5 : Int) := by
  exact ⟨init.limit history 7,init.host_backed history ordered_payments.2 5 100 (by
    intro e mem
    simp only [events,List.mem_cons,List.not_mem_nil] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;>
      first | contradiction | simp [View.spends])⟩

theorem replay : Settlement.Run released.catalog (Settlement.initial paid)
    (events.filterMap Event.call) (released.book closing) := by
  apply init.replay history
  change Applied released.catalog paid
    [⟨10,20,10,.send 4 21⟩,⟨11,30,4,.receive 3 6⟩] closing
  exact .cons (mid := escrowed) (auth := allow) rfl
    (.cons (mid := closing) (auth := allow) rfl .nil)

theorem self_release :
    retained.queue (.receive 3 11 31 5 6) = none ∧
    Settlement.Run retained.catalog (released.book closing) [⟨11,31,6,.receive 3 5⟩]
      (retained.book closing) := by
  refine ⟨rfl,?_⟩
  have trace := reserved_once.1
  exact trace.replay reachable.2.2.1 (Trace.nil.permanent) (by
    change Applied retained.catalog closing [⟨11,31,6,.receive 3 5⟩] closing
    exact .cons (mid := closing) (auth := allow) rfl .nil)

def deny_release : Ledger.Admit 7 := fun _ op => Ledger.debit 5 op.action == 0

theorem rejected :
    Ledger.run deny_release opening [pay 4 5 2,pay 4 5 10] = some escrowed ∧
    Ledger.run deny_release opening (events.filterMap released.queue) = none ∧
    Ledger.commit deny_release opening (events.filterMap released.queue) = opening :=
  ⟨rfl,rfl,(Trace.atomic released events deny_release opening opening_backed).2 rfl⟩

end SoraSwap.BridgeRegistryExamples
