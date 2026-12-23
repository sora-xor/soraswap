/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialExamples
import SoraSwap.PrincipalSettlement
import C10CoverOperands

/-! A signed cover payment on the synthetic network. A failed attempt
followed by a successful retry consumes one stamp and one ticket. -/
namespace PrincipalPayment
open SoraSwap
open PrincipalCheckpoint (Checkpoint advance)
open PrincipalLimits (Ticket run)
open CoverPayment (users opening closing chain accepted invoke authorize)
open GuestPrincipal (quantity)
open AttemptExamples (retry)
open SerialExamples (used)
open SignedExample (network)
open WireCover (receipt)
open PostedHistory (posted batch)
set_option Elab.async false

def permit : Ticket 2 := ⟨users.verification 0,accepted.val,[((7,.debit 0),quantity)]⟩
def start : Checkpoint 2 := ⟨⟨opening,[]⟩,[permit]⟩
def finish : Checkpoint 2 := ⟨⟨closing,used⟩,[]⟩

theorem native : TransactionJournal.advance chain network start.native retry [receipt] =
    some finish.native := by
  obtain ⟨balance,_,checked,reserved⟩ := SerialExamples.retried
  exact TransactionJournal.accepted.mpr ⟨balance.symm,TransactionReceipt.accepted.mpr
    ⟨checked,TransactionReceipt.fixed _,reserved⟩⟩

theorem ticket : run users.verification [permit] (posted opening retry) = some [] := by
  rw [AttemptExamples.denied.2.orders,AttemptExamples.admitted.1]
  have valid : PrincipalLimits.valid [permit] = true := by
    simp [PrincipalLimits.valid,permit]
  have paid : PrincipalLimits.consume users.verification [permit] (batch (invoke authorize)) =
      some [] := by
    apply (PrincipalLimits.consume_iff valid).mpr
    refine ⟨permit,List.mem_cons_self,rfl,PrincipalLimits.fits_iff.mp ?_,?_⟩
    · rfl
    · exact (PrincipalLimits.exactRemoval (l := []) (r := []) valid).symm
  refine TicketLedger.ok.mpr ⟨valid,?_⟩
  rw [PrincipalLimits.process,PostedHistory.scan,paid]
  rfl

theorem approved : advance chain network start retry [receipt] = some finish :=
  PrincipalCheckpoint.accepted.mpr ⟨native,ticket⟩

-- Restore both the balance and ticket to isolate rejection of the stamp.
theorem stale : advance chain network ⟨⟨opening,used⟩,[permit]⟩ retry [receipt] = none :=
  PrincipalCheckpoint.stale (v := receipt) List.mem_cons_self List.mem_cons_self

theorem postedPayment : batch (invoke authorize) ∈ posted opening retry := by
  rw [AttemptExamples.denied.2.orders,AttemptExamples.admitted.1]
  exact List.mem_cons_self

-- The native check still passes in both cases. Only the ticket changes.
theorem missing : advance chain network ⟨start.native,[]⟩ retry [receipt] = none :=
  PrincipalCheckpoint.missing postedPayment (by simp)

def reduced : Ticket 2 := {permit with limits := [((7,.debit 0),quantity - 1)]}

theorem short : advance chain network ⟨start.native,[reduced]⟩ retry [receipt] = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro last pass
  obtain ⟨t,member,_,bound,_⟩ := PrincipalCheckpoint.ticket pass postedPayment
  obtain rfl := List.mem_singleton.mp member
  have bad : quantity ≤ quantity - 1 := bound (7,.debit 0)
  exact (by decide : ¬ quantity ≤ quantity - 1) bad

theorem replay : PrincipalReplay.replay CoverPayment.inputs users.verification opening [permit]
    [(0,accepted.val)] = some (closing,[]) := by
  have charged := ticket
  rw [AttemptExamples.denied.2.orders,AttemptExamples.admitted.1] at charged
  refine PrincipalReplay.accepted.mpr ⟨_,CoverPayment.predictedBatch,charged,?_⟩
  change Ledger.run (fun _ _ => true) opening [GuestCover.payment.op] = some closing
  have paid := CoverPayment.paid
  rw [Ledger.run,Ledger.step,(CoverPayment.onlyPayment _ _).mpr rfl] at paid
  rw [Ledger.run,Ledger.step]
  exact paid

-- The executable smoke check uses synthetic destinations, identity string
-- codecs and a fixed test key. It is separate from the kernel proofs.
def selected : PrincipalPrivacy.Selection :=
  ⟨fun _ => SignedExample.pk,⟨id,id,id⟩,
    ⟨some (SigningKeys.encode .secret true SignedExample.sk),none,[]⟩,[],[]⟩

def profiles : PrincipalAudit.Inputs users :=
  fun _ => ⟨⟨id,id,id⟩,fun _ => ⟨Submission.callPath,Submission.callPath,Submission.callPath,[],none⟩,
    fun s => BodyCodec.encode s.call.original⟩

def single := SettlementPrivacy.fixed selected

def passed (start : Checkpoint 2) :=
  (PrincipalSettlement.advance chain network CoverPayment.inputs profiles single start retry [receipt]).isSome

#guard passed start
#guard !passed ⟨start.native,[reduced]⟩
#guard !passed ⟨⟨opening,used⟩,[permit]⟩

theorem mapped : AssetTrace.Mapped bundle (MultiSigner.invocations retry) := by
  have reach (g : Ledger.Admit 2) :
      (invoke g).inv.entry ∈ bundle ∧ ∀ o ∈ (invoke g).inv.ops,
        AssetAccess.Reach (invoke g).inv.entry.plan (AssetTrace.kind o.action) := by
    refine ⟨List.mem_of_getElem? (i := 62) rfl,?_⟩
    intro o member
    obtain rfl := List.mem_singleton.mp member
    exact .right (.here .transfer)
  intro x mem
  change x ∈ [(invoke AttemptExamples.deny).inv,(invoke authorize).inv] at mem
  rcases List.mem_cons.mp mem with h | h
  · subst x; exact reach _
  · obtain rfl := List.mem_singleton.mp h
    exact reach _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem predictions : SourceValidity.Checked bundle CoverPayment.table AssetBindings.all := by
  have unique : AssetRuleIdentity.Unique CoverPayment.table := by
    apply AssetRuleIdentity.verified
    have order : AssetRuleIdentity.ordered (bundle.map AssetAccess.Entry.name) = true :=
      by decide +kernel
    rw [← CoverPayment.allRoutes.inventory,List.map_map] at order
    exact order
  intro n env
  exact SourceValidity.verified abiChecked CoverPayment.allBindings CoverPayment.allRoutes unique allPaths env

theorem certified (ok : passed start = true) :
    PrincipalSettlement.Result chain network CoverPayment.inputs profiles single start finish
      retry [receipt] := by
  obtain ⟨last,h⟩ := Option.isSome_iff_exists.mp ok
  have state := (PrincipalSettlement.accepted.mp h).2.2.2
  have eq : last = finish := Option.some.inj (state.symm.trans approved)
  subst last
  exact PrincipalSettlement.sound checked predictions (fun _ => rfl) mapped h

open Lean in
run_elab do
  for name in #[`PrincipalPayment.native,
      `PrincipalPayment.ticket,
      `PrincipalPayment.approved,
      `PrincipalPayment.stale,
      `PrincipalPayment.postedPayment,
      `PrincipalPayment.missing,
      `PrincipalPayment.short,
      `PrincipalPayment.replay,
      `PrincipalPayment.mapped,
      `PrincipalPayment.predictions,
      `PrincipalPayment.certified] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end PrincipalPayment
