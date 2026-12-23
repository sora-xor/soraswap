/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialRelease
import SoraSwap.StatementRecovery

namespace SerialRecovery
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
open SerialGate (Entry Policy commit inspect)
open SerialRun (steps receipts run)
open SerialRelease (release)
open StatementRecovery (Phase)

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}
  {pages front rest : List (Entry p n)} {ys xs zs : List Bytes}
  {order : List (Option Channel)}

structure Job (p : Population) (n : Nat) where
  pages : List (Entry p n)
  order : List (Option Channel)
  phase : Phase

/-- The abstract checkpoint write is atomic. The result may be lost
after the write. An interruption before the write publishes nothing. -/
def step (cfg : Policy) (start : Checkpoint n) (job : Job p n) : Checkpoint n × Option Bytes :=
  match job.phase with
  | .before => (start,none)
  | phase =>
    match release cfg start job.pages job.order with
    | none => (start,none)
    | some (next,bytes) => (next,if phase = .finish then some bytes else none)

def serve (cfg : Policy) (start : Checkpoint n) :
    List (Job p n) → Checkpoint n × List (Option Bytes)
  | [] => (start,[])
  | job :: jobs =>
    let (mid,reply) := step cfg start job
    let (last,replies) := serve cfg mid jobs
    (last,reply :: replies)

variable {job : Job p n} {jobs : List (Job p n)} {nextOrder : List (Option Channel)}
  {phase : Phase} {token : TransactionOnce.Stamp}

theorem refused (bad : release cfg start pages order = none) :
    step cfg start ⟨pages,order,phase⟩ = (start,none) := by
  cases phase <;> simp [step,bad]

theorem before :
    step cfg start (⟨pages,order,.before⟩ : Job p n) = (start,none) := by
  rfl

theorem lost (pass : release cfg start pages order = some (last,raw)) :
    step cfg start ⟨pages,order,.after⟩ = (last,none) := by
  simp [step,pass]

theorem delivered (pass : release cfg start pages order = some (last,raw)) :
    step cfg start ⟨pages,order,.finish⟩ = (last,some raw) := by
  simp [step,pass]

theorem keepOne (old : token ∈ start.used) :
    token ∈ (step cfg start job).1.used := by
  obtain ⟨pages,order,phase⟩ := job
  cases h : release cfg start pages order with
  | none => rw [refused h]; exact old
  | some pair =>
    obtain ⟨last,raw⟩ := pair
    have keep : token ∈ last.used := by
      rw [(SerialRelease.sameLedger h).2.1]
      exact List.mem_append_left _ old
    cases phase with
    | before => exact old
    | after => rw [lost h]; exact keep
    | finish => rw [delivered h]; exact keep

theorem persisted (old : token ∈ start.used) : token ∈ (serve cfg start jobs).1.used := by
  induction jobs generalizing start with
  | nil => exact old
  | cons job tail ih => exact ih (keepOne old)

theorem noSecond (pass : release cfg start pages order = some (mid,raw))
    (first : v ∈ receipts pages) (later : u ∈ receipts rest)
    (same : stamp PayloadHash.digest v = stamp PayloadHash.digest u) :
    step cfg (serve cfg mid jobs).1 ⟨rest,nextOrder,phase⟩ = ((serve cfg mid jobs).1,none) := by
  have issued := (TransactionJournal.fresh (SerialRelease.journal pass) first).2
  rw [same] at issued
  exact refused (SerialRelease.stale later (persisted issued))

theorem retries (pass : release cfg start pages order = some (last,raw))
    (paid : v ∈ receipts pages) :
    serve cfg start [⟨pages,order,.before⟩,⟨pages,order,.finish⟩] = (last,[none,some raw]) ∧
    serve cfg start [⟨pages,order,.after⟩,⟨pages,order,.finish⟩] = (last,[none,none]) ∧
    serve cfg start [⟨pages,order,.finish⟩,⟨pages,order,.finish⟩] = (last,[some raw,none]) := by
  have second := refused (phase := .finish)
    (SerialRelease.stale (cfg := cfg) (order := order) paid
      (TransactionJournal.fresh (SerialRelease.journal pass) paid).2)
  simp only [serve,before,lost pass,delivered pass,second,and_self]

open Lean in
run_elab do
  for name in #[`SerialRecovery.refused,
      `SerialRecovery.before,
      `SerialRecovery.lost,
      `SerialRecovery.delivered,
      `SerialRecovery.keepOne,
      `SerialRecovery.persisted,
      `SerialRecovery.noSecond,
      `SerialRecovery.retries] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialRecovery
