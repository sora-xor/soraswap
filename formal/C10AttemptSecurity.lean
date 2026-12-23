/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptOutcome

namespace AttemptSecurity
open SoraSwap
open Ledger (State)
open MultiSigner (Step ledger events)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open WireList (Capture)
open AttemptRollback (trim preserved)
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
open ClientIdentity (Present)
open WireTrace (browser)
open WirePrivacy (joined fields narrow)
open AttemptGate (release)
open CredentialGuard (Contains allUsers)
open SignerIsolation (Item)
open AttemptInterval (range)
open WalletRegistry (InScope)
open WalletScreen (Safe)
set_option Elab.async false

variable {n : Nat} {p : Population} {s : State n} {xs left right : List (Step p n)}
  {b : Batch n} {i : Nat} {vs us : List Capture} {enc : Encoding} {m : Layout n}
  {protect : Users} {strict : Bool} {w v : Store} {ts : List Tagged} {bs : List (Batch n)}
  {ps : List Packet} {rows : List Row} {raw : Bytes} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)} {env : Present}
  {client : ClientIdentity.Request} {mid : List (Step p n)} {part view wire msg : Bytes}
  {id : Nat}

def stream (vs : List Capture) := (vs.flatMap fields).flatten

def receipts (s : State n) (left mid : List (Step p n)) (vs : List Capture) :=
  range vs (posted s left).length (posted (ledger s left) mid).length

theorem subset (included : List.IsInfix us vs) :
    List.IsInfix (stream us) (joined vs raw ps order) := by
  obtain ⟨a,b,rfl⟩ := included
  refine ⟨stream a,stream b ++ order.flatMap (WriterCredentials.output raw ps),?_⟩
  simp only [stream,joined,List.flatMap_append,List.flatten_append,List.append_assoc]

theorem sentSlice (split : xs = left ++ mid ++ right) :
    List.IsInfix (stream (browser (events mid))) (joined (browser (events xs)) raw ps order) := by
  apply subset
  refine ⟨browser (events left),browser (events right),?_⟩
  simp only [split,browser,events,List.filterMap_append,List.map_append]

theorem receiptSlice :
    List.IsInfix (stream (receipts s left mid vs)) (joined vs raw ps order) := by
  apply subset
  let i := (posted s left).length
  let n := (posted (ledger s left) mid).length
  refine ⟨vs.take i,(vs.drop i).drop n,?_⟩
  change vs.take i ++ (vs.drop i).take n ++ (vs.drop i).drop n = vs
  rw [List.append_assoc,List.take_append_drop,List.take_append_drop]

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369 m
    protect strict taira.bytes p s w v (trim s xs) ts bs ps rows)
    (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)

include ok in
theorem hidden (i : Nat) {x : Item} (sensitive : Contains p allUsers x) :
    ¬ SharedObserver.Before (events xs) i x ∧ ¬ EdObserver.Before (events xs) i x := by
  have clean := (CredentialBinding.accept_iff.mp (AttemptGate.accepted.mp ok).2.2).1
  exact ⟨CredentialGuard.hidden clean i sensitive,
    AttemptPrivacy.hidden (xs := xs) rfl (CredentialGuard.all_iff.mpr clean) i sensitive⟩

include history ok in
theorem interval (split : xs = left ++ mid ++ right) :
    Safe p (events xs) forms secrets idle texts rows (stream (browser (events mid))) ∧
    Safe p (events xs) forms secrets idle texts rows (stream (receipts s left mid vs)) := by
  obtain ⟨sent,checked,_⟩ := AttemptGate.safe history ok
  exact ⟨narrow sent (sentSlice split),narrow checked receiptSlice⟩

include history ok in
theorem sendOnly (split : xs = left ++ mid ++ right) (none : posted (ledger s left) mid = [])
    (hit : InScope (events xs) idle rows id) :
    receipts s left mid vs = [] ∧
    WriterCredentials.Protected p id (stream (browser (events mid))) ∧
    SeedIntervals.Safe (p.secret id) (stream (browser (events mid))) := by
  exact ⟨by simp [receipts,range,none],((interval history ok split).1.profiles id hit)⟩

include history in
theorem withheld (split : xs = left ++ mid ++ right)
    (hit : InScope (events xs) idle rows id)
    (found : List.IsInfix part (stream (browser (events mid))) ∨
      List.IsInfix part (stream (receipts s left mid vs)))
    (reading : CurlRelease.Reading part view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret id).val msg) :
    release env client enc protect s xs forms secrets idle texts ps rows order vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro out pass
  obtain ⟨sent,posted⟩ := interval history pass split
  rcases found with a|b
  · exact (sent.profiles id hit).2 part view wire a reading cut ⟨[],[],by simp⟩ encoded leak
  · exact (posted.profiles id hit).2 part view wire b reading cut ⟨[],[],by simp⟩ encoded leak

open Lean in
run_elab do
  for name in #[`AttemptSecurity.subset,
      `AttemptSecurity.sentSlice,
      `AttemptSecurity.receiptSlice,
      `AttemptSecurity.hidden,
      `AttemptSecurity.interval,
      `AttemptSecurity.sendOnly,
      `AttemptSecurity.withheld] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptSecurity
