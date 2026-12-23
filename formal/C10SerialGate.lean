/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptNoPayment
import SoraSwap.TransactionPosition

/-! Stronger, opt-in offline validation across successive histories.
Keep the checkpoint private and use the same signer directory throughout. -/
namespace SerialGate
open SoraSwap
open MultiSigner (Step events ledger)
open SignerTimeline (Population Event)
open TransactionJournal (Checkpoint advance)
open TransactionOnce (stamp reserve)
open PostedHistory (Batch posted)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
set_option Elab.async false

structure Policy where
  env : ClientIdentity.Present
  client : ClientIdentity.Request
  enc : Encoding
  protect : Users
  forms : Codecs
  secrets : Credentials

structure Entry (p : Population) (n : Nat) where
  steps : List (Step p n)
  idle : List Nat
  texts : List String
  packets : List Packet
  rows : List Row
  order : List (Option Channel)
  receipts : List Capture

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}

def inspect (cfg : Policy) (s : Ledger.State n) (a : Entry p n) :=
  AttemptGate.release cfg.env cfg.client cfg.enc cfg.protect s a.steps cfg.forms cfg.secrets
    a.idle a.texts a.packets a.rows a.order a.receipts

def commit (cfg : Policy) (start : Checkpoint n) (a : Entry p n) :
    Option (Checkpoint n × Bytes) := do
  let raw ← inspect cfg start.balances a
  if TransactionReceipt.aligned p.blake a.receipts then
    let used ← reserve PayloadHash.digest start.used a.receipts
    return (⟨ledger start.balances a.steps,used⟩,raw)
  else none


theorem accepted : commit cfg start a = some (last,raw) ↔
    inspect cfg start.balances a = some raw ∧
    advance 369 taira start a.steps a.receipts = some last := by
  have valid {x : Bytes} (pass : inspect cfg start.balances a = some x) :
      WireList.verify 369 taira (WireList.project p) (posted start.balances a.steps) a.receipts = true :=
    (WireTaira.accepted.mp (AttemptGate.accepted.mp pass).1).2.2.1
  cases h : inspect cfg start.balances a with
  | none => simp [commit,h]
  | some bytes =>
    rw [advance,TransactionReceipt.admitReceipts,valid h]
    rw [show (WireList.project p).blake = p.blake from rfl]
    unfold commit
    cases TransactionReceipt.aligned p.blake a.receipts <;>
      cases reserve PayloadHash.digest start.used a.receipts <;> simp [h,and_comm]

theorem refused (bad : inspect cfg start.balances a = none) : commit cfg start a = none := by
  simp [commit,bad]

theorem stale (hit : v ∈ a.receipts) (old : stamp PayloadHash.digest v ∈ start.used) :
    commit cfg start a = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨last,out⟩ pass
  have bad := (accepted.mp pass).2
  rw [TransactionJournal.refuse hit old] at bad
  contradiction

theorem replay (ok : commit cfg start a = some (mid,raw)) (hit : v ∈ a.receipts)
    (appears : u ∈ b.receipts) (same : stamp PayloadHash.digest v = stamp PayloadHash.digest u) :
    commit cfg mid b = none :=
  stale appears (same ▸ (TransactionJournal.fresh (accepted.mp ok).2 hit).2)

theorem noPayment (valid : start.used.Nodup) (none : posted start.balances a.steps = [])
    (ok : inspect cfg start.balances a = some raw) : commit cfg start a = some (start,raw) := by
  have unpaid := (AttemptNoPayment.receiptFree ok).mpr none
  apply accepted.mpr
  refine ⟨ok,TransactionJournal.accepted.mpr ⟨(AttemptNoPayment.unchanged none).1.symm,?_⟩⟩
  rw [none,unpaid]
  exact TransactionBatch.empty valid

theorem normalized : commit cfg start {a with steps := AttemptRollback.trim start.balances a.steps} =
    commit cfg start a := by
  apply Option.ext
  rintro ⟨last,out⟩
  rw [accepted,accepted]
  simp only [inspect,TransactionJournal.normalized]
  rw [← AttemptGate.normalized]

theorem grant (ok : commit cfg start a = some (last,raw)) :
    last.balances = ledger start.balances a.steps ∧
    last.used = start.used ++ a.receipts.map (stamp PayloadHash.digest) ∧
    last.used.Nodup :=
  ⟨(TransactionJournal.accepted.mp (accepted.mp ok).2).1,TransactionJournal.consumed (accepted.mp ok).2⟩

open Lean in
run_elab do
  for name in #[`SerialGate.accepted,
      `SerialGate.refused,
      `SerialGate.stale,
      `SerialGate.replay,
      `SerialGate.noPayment,
      `SerialGate.normalized,
      `SerialGate.grant] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialGate
