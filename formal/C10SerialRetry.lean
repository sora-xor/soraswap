/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialExamples
import SoraSwap.TransactionJournal

/-! Serial checkpoints for the synthetic cover payment. A denied attempt
keeps its observed send but consumes no transaction. -/
namespace SerialRetry
open SoraSwap
open CoverPayment (users opening closing chain authorize steps)
open AttemptSend (failed)
open AttemptExamples (deny retry)
open MultiSigner (events ledger)
open PostedHistory (posted)
open SignedExample (network)
open WireList (project verify)
open WireCover (receipt)
open SerialExamples (used)
open TransactionJournal (Checkpoint advance)
set_option Elab.async false

def initial : Checkpoint 2 := ⟨opening,[]⟩
def settled : Checkpoint 2 := ⟨closing,used⟩

theorem denied (prior : Checkpoint 2) (ok : prior.used.Nodup) :
    advance chain network prior failed [] = some prior := by
  have bad : Ledger.run deny prior.balances [GuestCover.payment.op] = none :=
    CoverPayment.failure.mpr (.inl rfl)
  refine TransactionJournal.accepted.mpr ⟨(CoverPayment.declined bad).2.symm,?_⟩
  change TransactionReceipt.admitReceipts _ _ _ _ (posted prior.balances (steps deny)) _ = _
  rw [CoverPayment.history,bad]
  exact TransactionBatch.empty ok

private theorem payment {s t : Ledger.State 2}
    (ran : Ledger.run authorize s [GuestCover.payment.op] = some t) :
    advance chain network ⟨s,[]⟩ (steps authorize) [receipt] = some ⟨t,used⟩ := by
  have approved := WireCover.postedPayment s authorize (by rw [ran]; rfl)
  exact TransactionJournal.accepted.mpr ⟨(CoverPayment.postedLedger ran).symm,
    TransactionReceipt.accepted.mpr ⟨approved.1,TransactionReceipt.fixed _,SerialExamples.retried.2.2.2⟩⟩

theorem retried :
    advance chain network initial failed [] = some initial ∧
    advance chain network initial retry [receipt] = some settled ∧
    advance chain network settled retry [receipt] = none := by
  obtain ⟨balance,_,checked,reserved⟩ := SerialExamples.retried
  exact ⟨denied initial (by simp [initial]),TransactionJournal.accepted.mpr
    ⟨balance.symm,TransactionReceipt.accepted.mpr ⟨checked,TransactionReceipt.fixed _,reserved⟩⟩,
    TransactionJournal.refuse List.mem_cons_self List.mem_cons_self⟩

theorem resent :
    WireTrace.browser (events (failed ++ steps authorize)) = [receipt,receipt] ∧
    advance chain network initial (steps authorize) [receipt] = some settled ∧
    advance chain network initial (failed ++ steps authorize) [receipt] = some settled := by
  have ok : advance chain network initial (steps authorize) [receipt] = some settled :=
    payment CoverPayment.paid
  refine ⟨rfl,ok,?_⟩
  simpa only [List.nil_append] using TransactionJournal.append retried.1 ok

/-- Twice the payment is available to isolate the reservation decision
from an insufficient balance. Both checkpoints below have the same
remaining funds. Only one keeps the reservation from the first call. -/
def funded : Ledger.State 2 :=
  ⟨opening.policy,fun a => 2 * opening.supply a,fun a i => 2 * opening.balance a i⟩

def middle := ledger funded (steps authorize)
def finalLedger := ledger middle (steps authorize)

theorem balances :
    Ledger.Backed funded ∧ funded.balance 7 0 = 2 * GuestPrincipal.quantity ∧
    middle.balance 7 0 = GuestPrincipal.quantity ∧ finalLedger.balance 7 0 = 0 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro coin
  have backing := CoverPayment.openingBacked coin
  rw [show List.finRange 2 = [0,1] by decide] at backing ⊢
  simp only [funded,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at backing ⊢
  rw [← Nat.mul_add,backing]

theorem retained :
    advance chain network ⟨funded,[]⟩ (steps authorize) [receipt] = some ⟨middle,used⟩ ∧
    advance chain network ⟨middle,used⟩ failed [] = some ⟨middle,used⟩ ∧
    verify chain network (project users) (posted middle (steps authorize)) [receipt] = true ∧
    advance chain network ⟨middle,used⟩ (steps authorize) [receipt] = none ∧
    advance chain network ⟨middle,[]⟩ (steps authorize) [receipt] = some ⟨finalLedger,used⟩ := by
  have first : Ledger.run authorize funded [GuestCover.payment.op] = some middle := by rfl
  have second : Ledger.run authorize middle [GuestCover.payment.op] = some finalLedger := by rfl
  exact ⟨payment first,denied _ (TransactionJournal.consumed (payment first)).2,
    (WireCover.postedPayment middle authorize (by rw [second]; rfl)).1,
    TransactionJournal.refuse List.mem_cons_self List.mem_cons_self,payment second⟩

open Lean in
run_elab do
  for name in #[`SerialRetry.denied,
      `SerialRetry.retried,
      `SerialRetry.resent,
      `SerialRetry.balances,
      `SerialRetry.retained] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialRetry
