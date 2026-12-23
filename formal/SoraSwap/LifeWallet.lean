/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeHistory
import SoraSwap.GrantWallet

/-! Recover every physical wallet of a monetary record. The destination
of a self-transfer remains a second occurrence of the charged wallet. -/
namespace SoraSwap.LifeWallet
open StateRoot (Bytes)
open QuantityFact (Fact)
open Ledger (State Op)
open GrantWallet (touched)

def legs (raw : Fact Bytes) :=
  match raw.change with
  | .transfer x y => [x.id,y.id]
  | .mint x _ _ | .burn x _ _ => [x.id]

variable {n : Nat} {r : KeyedAssets.Registry n} {b : QuantityLifecycle.Tables}
  {plan : QuantitySource.Plan} {e : QuantitySource.Entry} {s t : State n}
  {o : Op n} {j : Nat} {raw : Fact Bytes} {f : Fact Nat}

theorem endpoints (paid : QuantityTape.Paid r b plan e s t o j raw f) :
    legs raw = (touched o).map (r.wallet o.asset) := by
  obtain ⟨move,_⟩ := PurposeEffect.exact paid
  rw [PurposeEffect.decode,PurposeEffect.amount,
    (QuantityFact.original paid.original).2.2.2.2.1] at move
  cases o with
  | mk a action =>
    cases action <;> cases h : raw.change <;>
      simp [legs,touched,PurposeEffect.extract,EventRecovery.move,h] at move ⊢ <;> grind

theorem affected (paid : QuantityTape.Paid r b plan e s t o j raw f) (wallet : Bytes) :
    wallet ∈ legs raw ↔ ∃ i ∈ touched o, r.wallet o.asset i = wallet := by
  rw [endpoints paid,List.mem_map]

theorem self (i : Fin n) {a q}
    (paid : QuantityTape.Paid r b plan e s t ⟨a,.transfer i i q⟩ j raw f) :
    legs raw = [r.wallet a i,r.wallet a i] ∧ GrantWallet.debit raw = some (r.wallet a i) :=
  ⟨endpoints paid,GrantWallet.debited paid rfl⟩

end SoraSwap.LifeWallet
