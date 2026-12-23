/- SPDX-License-Identifier: Apache-2.0 -/
import C10VaultCustody

/-! A cut between the incoming transfer and share mint of a paid
deposit still covers the opening obligations of every custody key. -/
namespace VaultCustody
open SoraSwap
open VaultBatch (Registry Paid Notice)
open CodeVaultDirectory (Directory)
open VaultReleaseCheck (payments)
open VaultReserves (key held required covered)
open NativeScope (replayLedger)
set_option Elab.async false

variable {n m v : Nat} {c : Registry n m v} {s t : Directory n m v}
  {r : Notice n m v} {d : PostedHistory.Policy n} {x : MultiSigner.Call n}
  {mid : Ledger.State n}

private theorem depositShape {cfg : Vault.Config n} {auth : Ledger.Admit n}
    {a : Fin n} {op : VaultExecution.Call m} {e : Vault.Event n m} {u z : Vault.State n m}
    (record : VaultExecution.Records a op e) (step : Vault.Step cfg auth u e z)
    (two : 1 < (VaultJournal.postings cfg e).length) :
    ∃ q, 0 < q ∧ a ≠ cfg.custody ∧ op = .deposit q ∧ e = .deposit a q := by
  cases record with
  | deposit q =>
    cases step with
    | deposit _ _ _ _ pos ne _ _ => exact ⟨q,pos,ne,rfl,rfl⟩
  | request => simp [VaultJournal.postings] at two
  | claim => simp [VaultJournal.postings] at two

/-- Every vault at the receiving key observes the same incoming transfer.
The isolation test rules out charging any other underlying custody key. -/
theorem depositLeg (paid : Paid c s t d x r)
    (two : 1 < (payments c r).length)
    (ran : replayLedger s.ledger ((payments c r).take 1) = some mid) :
    ∃ q, 0 < q ∧ r.event = .deposit r.actor q ∧ Ledger.Backed mid ∧
      (∀ coin, mid.supply coin = s.ledger.supply coin) ∧
      ∀ k, mid.balance (c.cfg k).underlying (c.cfg k).custody =
        held c s k + if key c k = key c r.vault then q else 0 := by
  obtain ⟨_,_,_,app⟩ := paid.assigned
  obtain ⟨record,step⟩ := VaultExecution.sound app.executed
  obtain ⟨q,pos,ne,call,entry⟩ := depositShape record step two
  have backed : Ledger.Backed s.ledger := (paid.prior.2 r.vault).sound.ledger
  unfold replayLedger at ran
  refine ⟨q,pos,entry,?_,?_,?_⟩
  · simpa [Ledger.commit,ran] using
      Ledger.batch_preserves (fun _ _ => true) ((payments c r).take 1) backed
  · intro coin
    have eq := (Accounting.exact_batch coin r.actor ran).2
    simpa [payments,entry,VaultJournal.postings,Accounting.sumFor,Ledger.destroyed,Ledger.issued]
      using eq
  · intro k
    have distinct : (c.cfg k).underlying = (c.cfg r.vault).underlying →
        (c.cfg k).custody ≠ r.actor := by
      by_cases same : k = r.vault
      · subst k
        exact fun _ => Ne.symm ne
      · have h := paid.safe k same
        rw [call] at h
        exact h.2
    have eq := (Accounting.exact_batch (c.cfg k).underlying (c.cfg k).custody ran).1
    by_cases coin : (c.cfg k).underlying = (c.cfg r.vault).underlying
    · simpa [payments,entry,VaultJournal.postings,Accounting.sumFor,Ledger.debit,Ledger.credit,
        held,key,coin,distinct coin] using eq
    · simpa [payments,entry,VaultJournal.postings,Accounting.sumFor,held,key,coin,Ne.symm coin]
        using eq

theorem interimDeposit (paid : Paid c s t d x r) (start : covered c s = true)
    (two : 1 < (payments c r).length)
    (ran : replayLedger s.ledger ((payments c r).take 1) = some mid) (k : Fin v) :
    held c s k ≤ mid.balance (c.cfg k).underlying (c.cfg k).custody ∧
    required c s k ≤ mid.balance (c.cfg k).underlying (c.cfg k).custody ∧
    mid.supply (c.cfg k).share = s.ledger.supply (c.cfg k).share ∧
    mid.supply (c.cfg k).share = (s.totals k).shares := by
  obtain ⟨_,_,_,_,same,amount⟩ := depositLeg paid two ran
  have grows : held c s k ≤ mid.balance (c.cfg k).underlying (c.cfg k).custody := by
    rw [amount]
    exact Nat.le_add_right _ _
  exact ⟨grows,Nat.le_trans (VaultReserves.coveredIff.mp start k) grows,same _,
    (same _).trans (paid.prior.2 k).sound.supply⟩

open Lean in
run_elab do
  for name in #[`VaultCustody.depositLeg, `VaultCustody.interimDeposit] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end VaultCustody
