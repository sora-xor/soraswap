/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierAttempts
import C10AttemptSend

/-! One synthetic cover request, with and without a committed rejection.
The attempt check authenticates the input. The index checks its reuse. -/
namespace CarrierExamples
open SoraSwap
open CoverPayment (users opening closing chain sent invoke delivery accepted authorize)
open AttemptSend (failed)
open AttemptExamples (deny retry)
open SignedExample (network)
open WireCover (receipt)
open MultiSigner (ledger)
open PostedHistory (batch posted)
open CarrierAttempts (allowed check)
open CarrierSources (Source ids payload payments)
open CarrierCalls (claim)
open CarrierIndex (empty publish record)
set_option Elab.async false

def rejected : Source := .tracked ⟨payload receipt,.rejected⟩
def payment : Source := .tracked ⟨payload receipt,.paid⟩
def reserved := record empty (ids [rejected])

private theorem signed (auth : Ledger.Admit 2) :
    allowed chain network (claim opening [sent] (invoke auth)) (some receipt) = true := by
  have tag : (batch (invoke auth)).tag = some (0,accepted.val) := rfl
  have prior : EarlierSend.priorSend [sent] (batch (invoke auth)) receipt = true :=
    (EarlierSend.prior_iff tag).mpr ⟨delivery,List.mem_cons_self,rfl,rfl⟩
  exact CarrierAttempts.authenticated.mpr
    ⟨prior,(Bool.and_eq_true_iff.mp (WireCover.approved auth).1).1,rfl⟩

private theorem single (x : Source) :
    publish empty 0 (ids [x]) = some (record empty (ids [x])) := by
  rw [CarrierIndex.fresh CarrierIndex.genesis]
  simp [empty,ids]

theorem included :
    ledger opening failed = opening ∧ posted opening failed = [] ∧
    check chain network opening failed [some receipt] [rejected] = true ∧
    payments [rejected] = [] ∧ publish empty 0 (ids [rejected]) = some reserved ∧
    reserved.lookup (CallPayload.transactionId (payload receipt)) = some 1 := by
  refine ⟨AttemptSend.unpaid.2.1,AttemptSend.unpaid.2.2.1,?_,rfl,single _,?_⟩
  · refine CarrierAttempts.accepted.mpr ⟨rfl,?_,rfl⟩
    change ∀ pair ∈ [(claim opening [sent] (invoke deny),some receipt)], _
    simpa only [List.mem_singleton,forall_eq] using signed deny
  · have hit : CallPayload.transactionId (payload receipt) ∈ ids [rejected] := List.mem_cons_self
    rw [reserved,CarrierIndex.recorded (single rejected),ite_eq_left hit]
    rfl

theorem replay :
    ids [rejected] = ids [payment] ∧ publish reserved 1 (ids [payment]) = none := by
  exact ⟨rfl,CarrierIndex.refuse included.2.2.2.2.2 (by exact Nat.le_refl 1) List.mem_cons_self⟩

/-- The earlier-height predicate is strict. Publication also requires
that the candidate's parent still be the tip. -/
theorem height :
    CarrierIndex.validate reserved 1 (ids [payment]) = true ∧
    CarrierIndex.validate reserved 2 (ids [payment]) = false ∧
    publish reserved 0 (ids [payment]) = none := by
  refine ⟨?_,?_,?_⟩
  · change CarrierIndex.validate reserved 1 [CallPayload.transactionId (payload receipt)] = true
    simp [CarrierIndex.validate,included.2.2.2.2.2]
  · change CarrierIndex.validate reserved 2 [CallPayload.transactionId (payload receipt)] = false
    simp [CarrierIndex.validate,included.2.2.2.2.2]
  · apply Option.eq_none_iff_forall_not_mem.mpr
    intro next ok
    exact Nat.one_ne_zero (CarrierIndex.progress ok).1

private theorem retried {mark : Option WireList.Capture} {sources : List Source}
    (first : allowed chain network (claim opening [sent] (invoke deny)) mark = true)
    (tickets : CarrierSources.tickets sources = CarrierCalls.evidence opening retry [mark,some receipt]) :
    check chain network opening retry [mark,some receipt] sources = true := by
  refine CarrierAttempts.accepted.mpr ⟨rfl,?_,tickets⟩
  change ∀ pair ∈ [(claim opening [sent] (invoke deny),mark),
    (claim opening [sent] (invoke authorize),some receipt)], _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact first
  · exact signed authorize

theorem duplicate :
    check chain network opening retry [some receipt,some receipt] [rejected,payment] = true ∧
    publish empty 0 (ids [rejected,payment]) = none := by
  refine ⟨retried (signed deny) rfl,?_⟩
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro next ok
  have fresh := (CarrierIndex.progress ok).2.2
  exact (List.nodup_cons.mp fresh).1 List.mem_cons_self

theorem omitted :
    check chain network opening failed [none] [] = true ∧
    check chain network opening retry [none,some receipt] [payment] = true ∧
    ledger opening retry = closing ∧ payments [payment] = [payload receipt] ∧
    publish empty 0 (ids [payment]) = some (record empty (ids [payment])) := by
  refine ⟨?_,retried rfl rfl,AttemptExamples.retried.1,rfl,single _⟩
  refine CarrierAttempts.accepted.mpr ⟨rfl,?_,rfl⟩
  change ∀ pair ∈ [(claim opening [sent] (invoke deny),none)], _
  simp only [List.mem_singleton,forall_eq]
  rfl

theorem mismatch :
    check chain network opening failed [none] [rejected] = false ∧
    check chain network opening failed [some receipt] [payment] = false ∧
    check chain network opening retry [none,none] [] = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro ok
    have eq := (CarrierAttempts.accepted.mp ok).2.2
    change [_] = [] at eq
    contradiction
  constructor
  · apply Bool.eq_false_iff.mpr
    intro ok
    have eq := (CarrierAttempts.accepted.mp ok).2.2
    have bad := congrArg (List.map CarrierSources.Ticket.result) eq
    exact (show [CarrierSources.Outcome.paid] ≠ [.rejected] by decide) bad
  · apply Bool.eq_false_iff.mpr
    intro ok
    have bad := (CarrierAttempts.accepted.mp ok).2.1
      (claim opening [sent] (invoke authorize),none) (.tail _ (.head _))
    exact (of_decide_eq_true bad) rfl

open Lean in
run_elab do
  for name in #[`CarrierExamples.included,
      `CarrierExamples.replay,
      `CarrierExamples.height,
      `CarrierExamples.duplicate,
      `CarrierExamples.omitted,
      `CarrierExamples.mismatch] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierExamples
