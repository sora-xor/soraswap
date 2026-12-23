/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xExecution
import SoraSwap.VaultExecution

/-!
The hub and the vaults redeem their token from whoever holds it. The
other models assume that the token is issued only by its contract. Here
that assumption is dropped: between calls the ledger may contain any
supply, because the asset definition's owner can mint elsewhere and any
holder can burn directly. A deposit compares the ledger's supply with the
contract's own count, so no deposit ever joins holders whose tokens the
contract did not issue. The comparison never blocks a deposit while the
contract is the only issuer. An outside mint after a deposit is still
possible for the definition's owner and is not prevented by the contract.
-/
namespace SoraSwap.IssuedSupply

variable {n : Nat} {auth : Ledger.Admit n} {l m : Ledger.State n}

namespace Projection

/-- The supply test in front of both deposits. -/
def exclusive (l : Ledger.State n) (token : Ledger.Asset) (issued : Nat) : Bool :=
  decide (l.supply token ≤ issued)

def hub (c : N3xExecution.Projection.Config n) (ctx : N3xExecution.Projection.Context n)
    (s : N3xExecution.Projection.Book) (l : Ledger.State n) :
    N3xExecution.Projection.Input n → Option (N3xExecution.Projection.Plan n × Ledger.State n)
  | .deposit x y z => if exclusive l c.hub.token s.basket.total then
      N3xExecution.Projection.execute c ctx s l (.deposit x y z) else none
  | k => N3xExecution.Projection.execute c ctx s l k

def vault {k : Nat} (c : Vault.Config n) (auth : Ledger.Admit n) (s : Vault.State n k) (a : Fin n) :
    VaultExecution.Call k → Option (Vault.Event n k × Vault.State n k)
  | .deposit q => if exclusive s.ledger c.share s.shares then
      VaultExecution.Projection.execute c auth s a (.deposit q) else none
  | call => VaultExecution.Projection.execute c auth s a call

end Projection
open Projection

section Hub
open N3xExecution N3xExecution.Projection

variable {c : Config n} {ctx : Context n} {s : Book} {p : Plan n} {x y z paid : Nat} {k : Input n}

/-- With the hub as sole issuer every existing theorem on execute applies. -/
theorem hub_same (h : N3xExecution.Invariant c s l paid) : hub c ctx s l k = execute c ctx s l k := by
  cases k <;> simp [hub, exclusive, h.custody.supply]

theorem hub_refines (ok : hub c ctx s l k = some (p,m)) : execute c ctx s l k = some (p,m) := by
  cases k with
  | deposit =>
    simp only [hub] at ok
    split at ok
    · exact ok
    · contradiction
  | _ => exact ok

/-- Tokens issued elsewhere stop all new deposits, before any payment. -/
theorem hub_refuses (outside : s.basket.total < l.supply c.hub.token) :
    hub c ctx s l (.deposit x y z) = none := by
  simp [hub, exclusive, Nat.not_le.mpr outside]

private theorem flat (coin a : Ledger.Asset) (x y : Fin n) (q : Nat) (f : Ledger.Action n → Nat)
    (zero : ∀ r, f (.transfer x y r) = 0) : Accounting.sumFor coin f (N3xLedger.move a x y q) = 0 := by
  cases q <;> simp [N3xLedger.move, Accounting.sumFor, zero]

/-- Payment legs neither issue nor destroy any asset. -/
private theorem legs (coin : Ledger.Asset) (h : N3xLedger.Hub n) (x y : Fin n) (q r v : Nat)
    (f : Ledger.Action n → Nat) (zero : ∀ r, f (.transfer x y r) = 0) :
    Accounting.sumFor coin f (N3xLedger.send h x y q r v) = 0 := by
  unfold N3xLedger.send
  rw [N3xLedger.append, N3xLedger.append, flat _ _ _ _ _ _ zero, flat _ _ _ _ _ _ zero,
    flat _ _ _ _ _ _ zero]

private theorem supply_change (ok : execute c ctx s l k = some (p,m)) :
    (∀ a b d, k = .deposit a b d → m.supply c.hub.token = l.supply c.hub.token + minted c a b d ∧
      p.book.basket.total = s.basket.total + minted c a b d) ∧
    (∀ q, k = .burn q → m.supply c.hub.token + q = l.supply c.hub.token ∧
      p.book.basket.total = s.basket.total - q ∧ q ≤ s.basket.total) ∧
    ((∀ a b d, k ≠ .deposit a b d) → (∀ q, k ≠ .burn q) →
      m.supply c.hub.token = l.supply c.hub.token ∧ p.book.basket.total = s.basket.total) := by
  have supply := (Accounting.exact_batch c.hub.token c.hub.vault (executed.mp ok).2).2
  cases k with
  | deposit a b d =>
    obtain ⟨_, rfl, _⟩ := deposit_iff.mp ok
    simp only [depositPlan, N3xLedger.append, legs _ _ _ _ _ _ _ Ledger.issued (fun _ => rfl),
      legs _ _ _ _ _ _ _ Ledger.destroyed (fun _ => rfl)] at supply
    simp [Accounting.sumFor, Ledger.issued, Ledger.destroyed] at supply
    refine ⟨?_, by simp, by simp⟩
    rintro _ _ _ ⟨⟩
    exact ⟨supply, rfl⟩
  | burn q =>
    obtain ⟨⟨_, _, quote, _⟩, rfl, _⟩ := burn_iff.mp ok
    simp only [burnPlan, N3xLedger.append, legs _ _ _ _ _ _ _ Ledger.issued (fun _ => rfl),
      legs _ _ _ _ _ _ _ Ledger.destroyed (fun _ => rfl)] at supply
    simp [Accounting.sumFor, Ledger.issued, Ledger.destroyed] at supply
    refine ⟨by simp, ?_, by simp⟩
    rintro _ ⟨⟩
    exact ⟨supply, rfl, (burn_quote.mp quote).2.2.2.2.1⟩
  | claimFees =>
    obtain ⟨_, rfl, _⟩ := claim_iff.mp ok
    simp only [claimPlan, legs _ _ _ _ _ _ _ Ledger.issued (fun _ => rfl),
      legs _ _ _ _ _ _ _ Ledger.destroyed (fun _ => rfl)] at supply
    exact ⟨by simp, by simp, fun _ _ => ⟨by simpa using supply, rfl⟩⟩
  | tolerance =>
    obtain ⟨_, rfl, rfl⟩ := tolerance_iff.mp ok
    exact ⟨by simp, by simp, fun _ _ => ⟨rfl, rfl⟩⟩

/-- An accepted deposit, on any ledger at all, leaves every n3x token in
existence counted by the hub and backed by its basket. The holders who
share the depositor's coins are exactly the ones the hub issued to. -/
theorem hub_deposit (valid : N3x.Valid c.hub.ticks s.basket)
    (ok : hub c ctx s l (.deposit x y z) = some (p,m)) :
    l.supply c.hub.token ≤ s.basket.total ∧
    m.supply c.hub.token ≤ p.book.basket.total ∧ m.supply c.hub.token ≤ N3x.weight p.book.basket := by
  have gate : l.supply c.hub.token ≤ s.basket.total := by
    simp only [hub] at ok
    split at ok
    · rename_i h; exact of_decide_eq_true h
    · contradiction
  have inner := hub_refines ok
  obtain ⟨supply, total⟩ := (supply_change inner).1 x y z rfl
  have counted : m.supply c.hub.token ≤ p.book.basket.total := by omega
  refine ⟨gate, counted, Nat.le_trans counted ?_⟩
  obtain ⟨⟨_, _, quote, _⟩, rfl, _⟩ := deposit_iff.mp inner
  obtain ⟨_, _, dx, dy, dz, _, _, _, room, _⟩ := mint_quote.mp quote
  exact (N3x.preserves valid (.deposit x y z c.mintBps c.mintBound dx dy dz room)).backed

/-- Hub calls and direct burns by holders never raise the supply above
the count. Only an outside mint can, and it blocks the next deposit. -/
theorem hub_stays (gate : l.supply c.hub.token ≤ s.basket.total)
    (ok : hub c ctx s l k = some (p,m)) : m.supply c.hub.token ≤ p.book.basket.total := by
  have change := supply_change (hub_refines ok)
  cases k with
  | deposit a b d => have := change.1 a b d rfl; omega
  | burn q => have := change.2.1 q rfl; omega
  | _ => have := change.2.2 (by simp) (by simp); omega

end Hub

section Vault
open VaultExecution

variable {k : Nat} {c : Vault.Config n} {s t : Vault.State n k} {a : Fin n} {q : Nat}
  {call : VaultExecution.Call k} {event : Vault.Event n k}

theorem vault_same (safe : Vault.Sound c s) :
    vault c auth s a call = VaultExecution.Projection.execute c auth s a call := by
  cases call <;> simp [vault, exclusive, safe.supply]

theorem vault_refines (ok : vault c auth s a call = some (event,t)) :
    VaultExecution.Projection.execute c auth s a call = some (event,t) := by
  cases call with
  | deposit =>
    simp only [vault] at ok
    split at ok
    · exact ok
    · contradiction
  | _ => exact ok

theorem vault_refuses (outside : s.shares < s.ledger.supply c.share) :
    vault c auth s a (.deposit q) = none := by
  simp [vault, exclusive, Nat.not_le.mpr outside]

/-- After any accepted deposit all share tokens in existence are counted
by the vault, so later requests can be paid from the recorded assets. -/
theorem vault_deposit (ok : vault c auth s a (.deposit q) = some (event,t)) :
    s.ledger.supply c.share ≤ s.shares ∧ t.ledger.supply c.share ≤ t.shares := by
  have gate : s.ledger.supply c.share ≤ s.shares := by
    simp only [vault] at ok
    split at ok
    · rename_i h; exact of_decide_eq_true h
    · contradiction
  refine ⟨gate, ?_⟩
  obtain ⟨record, step⟩ := sound (vault_refines ok)
  cases record
  cases step with
  | deposit _ _ mid out _ _ paid minted =>
    have first := (Ledger.frame paid c.share (Ne.symm c.distinct)).2.1
    have second := (Ledger.exact_step minted).2.2
    simp only [Ledger.issued, Ledger.destroyed, Nat.add_zero] at second
    simp only
    omega

/-- Vault calls keep the share supply within the vault's own count. -/
theorem vault_stays (gate : s.ledger.supply c.share ≤ s.shares)
    (ok : vault c auth s a call = some (event,t)) : t.ledger.supply c.share ≤ t.shares := by
  obtain ⟨record, step⟩ := sound (vault_refines ok)
  cases record with
  | deposit q => exact (vault_deposit ok).2
  | request id q =>
    cases step with
    | request _ _ _ out _ _ enough _ burned =>
      have change := (Ledger.exact_step burned).2.2
      simp only [Ledger.issued, Ledger.destroyed, Nat.add_zero] at change
      simp only
      omega
  | claim id q =>
    cases step with
    | claim _ _ _ out _ _ _ paid =>
      rw [(Ledger.frame paid c.share (Ne.symm c.distinct)).2.1]
      exact gate

end Vault
end SoraSwap.IssuedSupply
