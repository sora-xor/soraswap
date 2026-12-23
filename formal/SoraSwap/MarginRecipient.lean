/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PositionMargin

/-!
Recipient sensitivity of the perps modify_position owner postcondition.
Use the admitted position, owner, market and exact arithmetic assumptions
of PositionMargin. The two earlier transfers and the calculated change
in pool cash stay fixed. A candidate may replace only the final transfer.
The contract rejects custody as a positive recipient. Here we also allow
a candidate ledger self-transfer or an omitted payment to test the equation.
-/
namespace SoraSwap.MarginRecipient

open Ledger PerpsFunding PositionMargin
open PositionMargin.Projection (modify payments)
open Reserves (Pool)

variable {n : Nat} {asset : Asset} {vault owner recipient : Fin n}
  {auth : Admit n} {l u : State n} {s : Pool} {a : Adjustment} {q : Nat}

/-- Ledger quantities use 10⁻²⁸ units. The public postcondition subtracts
    the signed pool change in whole units from the owner's initial balance.
    The model's Nat pool satisfies the nonnegative initial cash guard. -/
def OwnerEquation (asset : Asset) (owner : Fin n) (s : Pool) (a : Adjustment)
    (l u : State n) : Prop :=
  (u.balance asset owner : Int) =
    (l.balance asset owner : Int) - ((a.pool.cash : Int) - s.cash) * 10^28

/-- Keep realized profit and deposit fixed. A zero last amount omits the leg. -/
def candidate (asset : Asset) (vault owner recipient : Fin n) (a : Adjustment) (q : Nat) :=
  send asset vault owner a.profit ++ send asset owner vault a.deposit ++
    send asset vault recipient q

theorem original (asset : Asset) (vault owner : Fin n) (a : Adjustment) :
    candidate asset vault owner owner a a.withdrawal = payments asset vault owner a := rfl

private theorem credit_owner (sep : vault ≠ owner)
    (ran : run auth l (send asset vault recipient q) = some u) :
    u.balance asset owner = l.balance asset owner +
      (if recipient = owner then q else 0) * 10^28 := by
  cases q with
  | zero =>
    simp [send, run] at ran
    simp [ran]
  | succ m =>
    have stepOk : step auth l ⟨asset, .transfer vault recipient ((m+1) * 10^28)⟩ = some u := by
      simpa [send, run] using ran
    have effect := ((exact_step stepOk).2.1 owner).2
    by_cases same : recipient = owner
    · subst recipient
      simpa [debit, credit, sep.symm] using effect
    · simpa [debit, credit, sep.symm, same, Ne.symm same] using effect

/-- Only the owner's effective credit on the last leg can close the gap.
    This calculation does not need an assumption on the vault's initial
    ledger balance or on whether the candidate recipient equals custody. -/
theorem admitted_iff (sep : vault ≠ owner)
    (cash : a.pool.cash + a.profit + a.withdrawal = s.cash + a.deposit)
    (ran : run auth l (candidate asset vault owner recipient a q) = some u) :
    OwnerEquation asset owner s a l u ↔
      (if recipient = owner then q else 0) = a.withdrawal := by
  obtain ⟨w, earlier, last⟩ := Liquidation.two_batches
    (xs := send asset vault owner a.profit ++ send asset owner vault a.deposit)
    (ys := send asset vault recipient q) ran
  obtain ⟨v, first, second⟩ := Liquidation.two_batches
    (xs := send asset vault owner a.profit) (ys := send asset owner vault a.deposit) earlier
  have profit := (payment sep first).2.1
  have deposit := (payment sep.symm second).1
  have final := credit_owner sep last
  unfold OwnerEquation
  omega

variable {p : Position} {index sizeDelta delta : Int} {mark leverage bps : Nat}

/-- On a successful modeled modification a negative margin delta uniquely
    fixes both the destination and the positive amount. With no withdrawal
    the owner equation tests only that the final credit to the owner is zero. -/
theorem modified_iff (safe : Reserves.Backed s) (locked : p.margin ≤ s.reserved)
    (ok : modify s p index mark leverage bps sizeDelta delta = some a)
    (sep : vault ≠ owner)
    (ran : run auth l (candidate asset vault owner recipient a q) = some u) :
    OwnerEquation asset owner s a l u ↔
      if delta < 0 then recipient = owner ∧ q = (-delta).toNat
      else recipient ≠ owner ∨ q = 0 := by
  obtain ⟨_, _, effects, cash, _⟩ := modified safe locked ok
  rw [admitted_iff sep cash ran, effects.legs.2]
  by_cases same : recipient = owner <;> simp [same] <;> omega

/-- With a withdrawal, rolling back also fails to realize the specified
    balance change. The deposit is zero and the expected gain is positive,
    independently of any realized profit paid in the first leg. -/
theorem withdrawal_commit_iff (safe : Reserves.Backed s) (locked : p.margin ≤ s.reserved)
    (ok : modify s p index mark leverage bps sizeDelta delta = some a)
    (sep : vault ≠ owner) (withdraw : delta < 0) :
    OwnerEquation asset owner s a l
      (commit auth l (candidate asset vault owner recipient a q)) ↔
    recipient = owner ∧ q = (-delta).toNat ∧
      (run auth l (candidate asset vault owner recipient a q)).isSome = true := by
  unfold commit
  cases ran : run auth l (candidate asset vault owner recipient a q) with
  | some u => simpa [withdraw] using modified_iff safe locked ok sep ran
  | none =>
    obtain ⟨_, _, effects, cash, _⟩ := modified safe locked ok
    obtain ⟨deposit, withdrawal⟩ := effects.legs
    simp only [Option.getD_none, OwnerEquation, Option.isSome_none, Bool.false_eq_true,
      and_false, iff_false]
    omega

/-- For an admitted original journal, changing only the last destination
    preserves the owner's postcondition exactly when the amount vanishes
    or the destination is unchanged. No admission of the replacement is
    required. Custody backing is needed here only for its final balance. -/
theorem substitution (safe : Reserves.Backed s) (locked : p.margin ≤ s.reserved)
    (ok : modify s p index mark leverage bps sizeDelta delta = some a)
    (sep : vault ≠ owner) (backing : l.balance asset vault = s.cash * 10^28)
    (ran : run auth l (payments asset vault owner a) = some u) :
    u.balance asset vault = a.pool.cash * 10^28 ∧
    OwnerEquation asset owner s a l u ∧
    (delta < 0 → l.balance asset owner < u.balance asset owner) ∧
    ∀ toAccount, OwnerEquation asset owner s a l
      (commit auth l (candidate asset vault owner toAccount a a.withdrawal)) ↔
      a.withdrawal = 0 ∨ toAccount = owner := by
  obtain ⟨_, _, effects, cash, _⟩ := modified safe locked ok
  obtain ⟨deposit, withdrawal⟩ := effects.legs
  obtain ⟨custody, balance, _⟩ := reconcile sep backing cash ran
  have ownerEq : OwnerEquation asset owner s a l u := by unfold OwnerEquation; omega
  refine ⟨custody, ownerEq, by omega, ?_⟩
  intro toAccount
  by_cases zero : a.withdrawal = 0
  · have same : candidate asset vault owner toAccount a a.withdrawal =
        payments asset vault owner a := by simp [candidate, payments, zero, send]
    rw [same]
    simp [commit, ran, ownerEq, zero]
  · rw [withdrawal_commit_iff safe locked ok sep (by omega)]
    constructor
    · exact fun h => .inr h.1
    · intro h
      obtain rfl := h.resolve_left zero
      exact ⟨rfl, withdrawal, by rw [original, ran]; rfl⟩

/-- A profitable reduction with one unit of margin released. All three
    ledger journals can run, even the hypothetical self-payment. Only the
    owner destination credits both units to the owner. -/
example :
    let pool : Pool := ⟨12, 10, 0, 0⟩
    let pos : Position := ⟨2, 10000, 0, 10, 0⟩
    let ledger : State 3 := ⟨fun _ => .closed, fun _ => 12 * 10^28,
      fun _ i => if i = 0 then 12 * 10^28 else 0⟩
    let balances := fun a toAccount =>
      (run (fun _ _ => true) ledger (candidate 0 0 1 toAccount a a.withdrawal)).map
        (fun final => final.balance 0 1)
    (modify pool pos 0 20000 10000 100 (-1) (-1)).map (fun a =>
      (a.profit, a.deposit, a.withdrawal, a.pool.cash, [1, 2, 0].map (balances a))) =
      some (1, 0, 1, 10, [some (2 * 10^28), some (10^28), some (10^28)]) := by decide

end SoraSwap.MarginRecipient
