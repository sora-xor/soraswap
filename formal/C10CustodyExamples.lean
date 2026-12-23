/- SPDX-License-Identifier: Apache-2.0 -/
import C10VaultCustody

/-! Synthetic account IDs, amounts and definitions for both replay engines.
Check the credential-free ledger portion of the verification separately. -/
namespace CustodyExamples
open SoraSwap
open NativeScope (agrees quiet track check)
open NativePosting (Tagged full selected extras)
open VaultBatchExamples (registry start batches paid)
open VaultPostedExamples (unit)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def layout : NativeScale.Layout 3 where
  id a := ⟨a⟩
  key a i := ⟨⟨i.val⟩,⟨a⟩,.global⟩
  spec _ := ⟨some 0⟩
  definition _ _ := rfl
  distinct h := congrArg Iroha.AssetDefId.id h
  separated h := Fin.ext (congrArg (fun k : Iroha.AssetKey => k.account.id) h)

def opening : Iroha.Ledger :=
  ⟨fun a => layout.visible a.id (start.ledger.policy a.id),
   fun k => if k = layout.key 10 0 then some (2 * unit) else none,
   fun a => start.ledger.supply a.id,fun a => decide (a.id < 3)⟩

def ops := batches.flatMap PostedHistory.Batch.ops
def journal : List Tagged := ops.map fun o => (true,layout.event o)
def observe (ts : List Tagged) :=
  (Iroha.replay (full ts) opening).toOption.map fun l =>
    (l.amount (layout.key 10 0), l.amount (layout.key 10 1),l.supply (layout.id 30))

def scope := VaultCustody.scope registry

theorem aligned : NativeScale.Matches layout start.ledger opening := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro a i
  simp only [Iroha.Ledger.amount,opening,NativeScale.Layout.sameKey]
  change (if a = 10 ∧ i = 0 then some (2 * unit) else none).getD 0 =
    if a = 10 ∧ i = 0 then 2 * unit else 0
  split <;> rfl

theorem payments :
    observe journal = some (unit,unit,unit) ∧
    observe (journal.take 1) = some (0,2 * unit,0) ∧
    observe (journal.take 2) = some (0,2 * unit,2 * unit) ∧
    observe (journal.take 3) = some (0,2 * unit,unit) ∧
    NativeScope.replayLedger start.ledger ops = some paid.ledger ∧
    check layout batches journal scope = true := by
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩ <;> decide +kernel

def outflow : Tagged := (false,.move (layout.key 10 1) (layout.key 10 2) unit)
def refund : Tagged := (false,.move (layout.key 10 2) (layout.key 10 1) unit)
def loss : Tagged := (false,.burn (layout.key 30 0) unit)

theorem gross :
    observe (journal ++ [outflow]) = some (unit,0,unit) ∧
    observe (journal ++ [outflow,refund]) = observe journal ∧
    agrees layout scope (journal ++ [outflow,refund]) = true ∧
    quiet layout scope (journal ++ [outflow,refund]) = false ∧
    check layout batches (journal ++ [outflow,refund]) scope = false ∧
    agrees layout scope (journal ++ [outflow]) = false ∧
    observe (journal ++ [loss]) = some (unit,unit,0) ∧
    agrees layout scope (journal ++ [loss]) = false := by
  decide +kernel

theorem accounting :
    ∃ l, Iroha.replay (full journal) opening = .ok l ∧ NativeScope.Exact layout scope paid.ledger l ∧
      VaultCustody.Solvent layout registry paid l := by
  obtain ⟨observed,_,_,_,app,_⟩ := payments
  unfold observe at observed
  cases run : Iroha.replay (full journal) opening with
  | error err => rw [run] at observed; contradiction
  | ok l =>
    have kind : ∀ e ∈ full journal, NativeWallet.principal e := by
      intro e hit
      change e ∈ ops.map layout.event at hit
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp hit
      cases o with | mk a action => cases action <;> trivial
    have valid : NativePosting.Reconciled opening journal l := by
      refine NativePosting.account run ?_ kind
      intro d e hit
      have h := kind e hit
      cases e <;> first | rfl | contradiction
    have allow : NativeScope.Allowed journal := by
      intro e hit
      rw [show extras journal = [] from rfl] at hit
      contradiction
    have same := NativeScope.measured aligned valid allow
      (show selected journal = ops.map layout.event from rfl) app
      (show quiet layout scope journal = true from rfl)
    exact ⟨l,rfl,same,VaultCustody.solvent VaultBatchExamples.ready.2.2 (by decide +kernel) same⟩

theorem selection :
    check layout batches (journal ++ [(false,.move (layout.key 40 1) (layout.key 40 0) unit)]) scope = true ∧
    check layout batches (journal ++ [(false,.move (layout.key 10 1) (layout.key 10 1) unit)]) scope = false ∧
    check layout [] [] scope = false := by
  decide +kernel

open Lean in
run_elab do
  for name in #[`CustodyExamples.aligned,
      `CustodyExamples.payments,
      `CustodyExamples.gross,
      `CustodyExamples.accounting,
      `CustodyExamples.selection] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CustodyExamples

