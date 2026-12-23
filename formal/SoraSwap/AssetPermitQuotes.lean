/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermitExamples
import SoraSwap.SaleIssuance
import SoraSwap.SwapExecution
import SoraSwap.VaultJournal

/-!
Concrete snapshots that realize the example approvals in the execution
models. Identifiers, configuration, host admission and starting balances
are synthetic. These examples check particular quotes, leaving the choice
of snapshot and authorization of each approval to the caller.
-/
namespace SoraSwap.AssetPermitQuotes

open AssetPermitExamples

def admit : Ledger.Admit 3 := fun _ _ => true

/-- The only bin is bin 5. Base input traverses negated IDs. -/
def pool (reserve : Nat) : SwapExecution.Pool where
  cfg := ⟨true,some 2,some 1,0,0,0,0,by decide⟩
  read _ := ⟨161051 * 10^23,by decide,0,reserve⟩
  ids := [-5]
  active := -5
  step x := if x = BinIndex.first then -5 else BinIndex.last
  initial := 161051 * 10^23
  positive := by decide
  impactCap := 0
  limit := 1
  bounds := by decide

theorem bin (reserve : Nat) :
    let p := pool reserve
    BinIndex.Valid p.ids p.active p.step ∧
    BinPrice.price 5 100000 = some (p.read p.active).price := by
  refine ⟨⟨by simp [pool],by simp [pool],?_,?_,?_⟩,?_⟩
  · simp [pool,BinIndex.InRange,BinIndex.first,BinIndex.last]
  · simp [pool,BinIndex.InRange,BinIndex.first,BinIndex.last]
  · intro x hx
    simp [pool] at hx
    rcases hx with rfl | rfl <;> simp [pool,BinIndex.Link,BinIndex.first,BinIndex.last]
  · change BinPrice.price 5 100000 = some (161051 * 10^23)
    decide +kernel

def liquidity : Ledger.State 3 where
  policy a := if a = 10 ∨ a = 11 then .closed else .absent
  supply a := if a = 10 then 125 * 10^26 else if a = 11 then 3 * 10^28 else 0
  balance a i := if a = 10 ∧ i = 0 then 125 * 10^26 else
    if a = 11 ∧ i = 1 then 3 * 10^28 else 0

theorem full_fill :
    ∃ used paid final,
      SwapExecution.execute (pool (3 * 10^28)) (125 * 10^26) (19 * 10^27) false =
        some (used,paid) ∧
      run (swap "base" "1.25") = some (IndexedSwap.transfers 10 11 0 1 0 used paid) ∧
      Ledger.run admit liquidity (IndexedSwap.transfers 10 11 0 1 0 used paid) = some final ∧
      final.balance 10 1 = 125 * 10^26 ∧ final.balance 11 0 = 2 * 10^28 := by
  exact ⟨125 * 10^26,2 * 10^28,_,by decide +kernel,swap_order,rfl,rfl,rfl⟩

/-- At lower liquidity this request can spend only 1.18 for 1.9.
    The unchanged approval would authorize a different pair of legs. -/
theorem partial_fill :
    let p := pool (19 * 10^27)
    SwapExecution.execute p (125 * 10^26) (19 * 10^27) false =
      some (118 * 10^26,19 * 10^27) ∧
    SwapExecution.execute p (125 * 10^26) (19 * 10^27) true = none ∧
    run (swap "base" "1.25") ≠
      some (IndexedSwap.transfers 10 11 0 1 0 (118 * 10^26) (19 * 10^27)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [swap_order]
  simp [IndexedSwap.transfers]

def vault : Vault.Config 3 := ⟨31,30,by decide,1,0,false,28⟩

def backing : Ledger.State 3 where
  policy a := if a = 31 then .closed else if a = 30 then .unlimited else .absent
  supply a := if a = 31 then 1 else 0
  balance a i := if a = 31 ∧ i = 0 then 1 else 0

/-- First mint the share with a deposit. Requesting redemption burns
    that share and leaves the underlying payment pending. -/
theorem redemption :
    ∃ paid final : Vault.State 3 1,
      VaultExecution.Projection.execute vault admit (Vault.initial vault backing 1)
        0 (.deposit 1) = some (.deposit 0 1,paid) ∧
      run redeem = some (VaultJournal.queue vault paid 0 (.request 0 1)) ∧
      VaultExecution.Projection.execute vault admit paid 0 (.request 0 1) =
        some (.request 0 0 1,final) ∧
      final.pending = 1 ∧ final.ledger.supply 30 = 0 ∧ final.ledger.balance 31 1 = 1 := by
  exact ⟨_,_,rfl,burn,rfl,rfl,rfl,rfl⟩

def terms : SaleIssuance.Terms 3 :=
  ⟨0,1,2,20,10,10 * 10^28,6 * 10^28,3 * 10^28,125 * 10^26,10^28,5 * 10^28,10,20⟩

def status : SaleIssuance.Status 3 := ⟨0,true,true,9,1,1⟩

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,fun _ => 0,fun _ _ => 0⟩

theorem sale_quote :
    run sale = some (SaleIssuance.Projection.issue terms) ∧
    ∃ final, SaleIssuance.Projection.create terms status admit opening = some final ∧
      final.ledger.supply 20 = 10 * 10^28 ∧ final.ledger.balance 20 1 = 9 * 10^28 ∧
      final.ledger.balance 20 2 = 10^28 ∧ final.ledger.policy 20 = .closed := by
  exact ⟨issuance,_,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.AssetPermitQuotes
