/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptSend
import SoraSwap.TransactionOnce

/-! Synthetic examples of the reservation decision. Changes to HTTP
fields are inputs to that decision alone and carry no signing claim. -/
namespace SerialExamples
open SoraSwap
open CoverPayment (users opening closing chain)
open AttemptSend (failed)
open AttemptExamples (retry)
open MultiSigner (events ledger)
open PostedHistory (posted)
open SignedExample (network blake)
open WireList (Capture capture project verify)
open WireCover (receipt)
open TransactionOnce (Book stamp reserve)
set_option Elab.async false

def used : Book := [stamp blake receipt]

theorem denied :
    WireTrace.browser (events failed) = [receipt] ∧ posted opening failed = [] ∧
    ∀ vs, verify chain network (project users) (posted opening failed) vs = true ↔ vs = [] := by
  have none := AttemptSend.unpaid.2.2.1
  refine ⟨AttemptSend.retained.2.2,none,?_⟩
  rw [none]
  intro vs
  cases vs <;> simp [verify]

theorem unchanged (prior : Book) (valid : prior.Nodup) (vs : List Capture)
    (ok : verify chain network (project users) (posted opening failed) vs = true) :
    reserve blake prior vs = some prior := by
  rw [(denied.2.2 vs).mp ok]
  simp [reserve,valid]

theorem retried :
    ledger opening retry = closing ∧ EarlierSend.check opening retry [receipt] = true ∧
    verify chain network (project users) (posted opening retry) [receipt] = true ∧
    reserve blake [] [receipt] = some used := by
  obtain ⟨balance,_,earlier,accepted⟩ := AttemptExamples.retried
  exact ⟨balance,earlier,accepted,by simp [reserve,used]⟩

theorem replay :
    reserve blake used [receipt] = none ∧ reserve blake [] [receipt,receipt] = none := by
  simp [reserve,used]

def edited : Capture :=
  let h := receipt.frame.headers
  {receipt with frame.headers :=
    {h with timestamp := 49 :: h.timestamp, nonce := 65 :: h.nonce, signature := h.signature ++ "!"}}

theorem changed :
    edited.frame.headers.nonce ≠ receipt.frame.headers.nonce ∧
    edited.frame.headers.timestamp ≠ receipt.frame.headers.timestamp ∧
    edited.frame.headers.signature ≠ receipt.frame.headers.signature ∧
    stamp blake edited = stamp blake receipt ∧ reserve blake used [edited] = none := by
  have same : stamp blake edited = stamp blake receipt := by
    rw [stamp,stamp,show edited.frame.payload = receipt.frame.payload from rfl,
      show edited.frame.headers.publicKey = receipt.frame.headers.publicKey from rfl]
  have no : reserve blake used [edited] = none :=
    TransactionOnce.replay retried.2.2.2 List.mem_cons_self List.mem_cons_self same.symm
  refine ⟨Ne.symm List.ne_cons_self,Ne.symm List.ne_cons_self,?_,same,no⟩
  intro eq
  have len := congrArg String.length eq
  simp [edited] at len

def second := capture BrowserExample.delivery

private theorem next {x y : Capture} {h : SigningFiles.Bytes → SigningFiles.Bytes}
    (diff : DetachedSigning.Projection.digest h x.frame.payload ≠
      DetachedSigning.Projection.digest h y.frame.payload) :
    reserve h [stamp h x] [y] = some [stamp h x,stamp h y] := by
  have distinct : stamp h x ≠ stamp h y := fun eq => diff (congrArg Prod.snd eq)
  simp [reserve,distinct]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem different : CoverPayment.transaction ≠ SignedExample.transaction := by
  decide +kernel

theorem fresh :
    receipt.frame.headers.publicKey = second.frame.headers.publicKey ∧
    reserve blake used [second] = some [stamp blake receipt,stamp blake second] := by
  have first := (WireSpelling.canonical CoverPayment.delivery.sent).1
  have other := (WireSpelling.canonical BrowserExample.delivery.sent).1
  refine ⟨first.trans other.symm,next (x := receipt) ?_⟩
  rw [show receipt.frame.payload = CoverPayment.payload from rfl,
    show second.frame.payload = SignedExample.payload from rfl]
  exact different

open Lean in
run_elab do
  for name in #[`SerialExamples.denied,
      `SerialExamples.unchanged,
      `SerialExamples.retried,
      `SerialExamples.replay,
      `SerialExamples.changed,
      `SerialExamples.fresh] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialExamples
