/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialRelease

namespace SerialTrace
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
open SerialRelease (merge release)
open NativeOwnerRules (owner)
open NativeC10WriterHistory (Linked)
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)
open AttemptRollback (trim)

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}
  {pages front rest : List (Entry p n)} {ys xs zs : List Bytes}
  {order : List (Option Channel)}
  {cfgStrict : Bool} {m : Layout n} {w z h : Store} {s : Ledger.State n}
  {ts us : List Tagged} {bs cs : List (Batch n)}

theorem append {left right : List (Step p n)} {ps qs : List Packet} {rs ss : List Row}
    (first : Linked compiled registryCodes bundle targetCalls signingBytes cfg.enc 369 m
      cfg.protect cfgStrict taira.bytes p s w h left ts bs ps rs)
    (second : Linked compiled registryCodes bundle targetCalls signingBytes cfg.enc 369 m
      cfg.protect cfgStrict taira.bytes p (ledger s left) h z right us cs qs ss) :
    Linked compiled registryCodes bundle targetCalls signingBytes cfg.enc 369 m
      cfg.protect cfgStrict taira.bytes p s w z (left ++ right) (ts ++ us) (bs ++ cs)
        (ps ++ qs) (rs ++ ss) := by
  induction first with
  | nil => exact second
  | cons recd net published hub tail ih =>
    rw [SharedSeries.ledger_append] at second
    rw [List.append_assoc,List.append_assoc,List.cons_append,List.append_assoc,List.cons_append]
    exact .cons recd net published hub (ih second)

/-- Batch boundaries must also match the native store. Each entry
provides its own compiled records for the committed application steps. -/
inductive Consecutive (cfg : Policy) (m : Layout n) (strict : Bool) (p : Population) :
    Ledger.State n → Store → Store → List (Entry p n) → List Tagged → List (Batch n) → Prop
  | nil (s : Ledger.State n) (w : Store) : Consecutive cfg m strict p s w w [] [] []
  | cons {s : Ledger.State n} {w h z : Store} {a : Entry p n}
      {rest : List (Entry p n)} {ts us : List Tagged} {bs cs : List (Batch n)} :
      Linked compiled registryCodes bundle targetCalls signingBytes cfg.enc 369 m
        cfg.protect strict taira.bytes p s w h (trim s a.steps) ts bs a.packets a.rows →
      Consecutive cfg m strict p (ledger s a.steps) h z rest us cs →
      Consecutive cfg m strict p s w z (a :: rest) (ts ++ us) (bs ++ cs)

theorem linked (trace : Consecutive cfg m cfgStrict p s w z pages ts bs) :
    Linked compiled registryCodes bundle targetCalls signingBytes cfg.enc 369 m
      cfg.protect cfgStrict taira.bytes p s w z (trim s (steps pages)) ts bs
        (pages.flatMap Entry.packets) (pages.flatMap Entry.rows) := by
  induction trace with
  | nil => exact .nil _ _ _
  | @cons s w h z a rest ts us bs cs page tail ih =>
    rw [(AttemptRollback.preserved s a.steps).balances] at ih
    rw [steps,List.flatMap_cons,AttemptLift.trim_append,(AttemptRollback.preserved s a.steps).balances]
    exact append page ih

theorem orderEq (trace : Consecutive cfg m cfgStrict p s w z pages ts bs) :
    posted s (steps pages) = bs :=
  AttemptGate.orderEq (linked trace)

theorem paid (pass : release cfg start pages order = some (last,raw))
    (trace : Consecutive cfg m cfgStrict p start.balances w z pages ts bs) :
    last.balances = ledger start.balances (steps pages) ∧
    last.used.length = start.used.length + bs.length ∧
    (pages.flatMap Entry.rows).length = bs.length := by
  have size := TransactionJournal.count (SerialRelease.journal pass)
  rw [orderEq trace] at size
  exact ⟨(SerialRelease.sameLedger pass).1,size,
    (NativeC10WriterHistory.paired (linked trace)).2.1⟩

open Lean in
run_elab do
  for name in #[`SerialTrace.append,
      `SerialTrace.linked,
      `SerialTrace.orderEq,
      `SerialTrace.paid] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialTrace
