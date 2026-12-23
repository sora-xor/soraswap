/- SPDX-License-Identifier: Apache-2.0 -/
import C10EarlierSend

namespace EarlierValid
open SoraSwap
open Ledger (State)
open MultiSigner (Call Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open CanonicalRequest (Accepted)
open WireList (Capture capture item project verify)
open PostingWindow (collect)
open RequestSigning.Projection (Network)
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open CodeC10Privacy (Packet)
open SigningFiles (Bytes)
open EarlierSend (priorSend allBefore)
set_option Elab.async false

variable {n : Nat} {p : Population} {s t : State n} {xs left right : List (Step p n)}
  {prior : List (Event p)} {c : Call n} {i : Nat} {req : Accepted} {cap : Capture}
  {vs : List Capture} {chain : UInt16} {net : Network} {files : List CodeC10Policy.Loaded}
  {codes : List Nat} {entries : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {messages : List Bytes} {enc : Encoding} {m : Layout n} {protect : Users} {strict : Bool}
  {network : Bytes} {w v : Store} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
  {rows : List Row}

theorem single (one : posted s xs = [batch c]) (atCall : xs = left ++ .invoke c :: right)
    (ran : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t) (active : c.inv.ops ≠ []) :
    collect s prior xs = [(prior ++ events left,batch c)] := by
  have count := PostingWindow.count s prior xs
  rw [one,List.length_singleton] at count
  have hit := PostingWindow.before (prior := prior) atCall ran active
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have zero : (posted s left).length = 0 := by omega
  rw [zero] at hit
  exact List.ext_getElem? fun i => by
    cases i with
    | zero => exact hit
    | succ i => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]

theorem recorded {ctx hist states i limit d r inputs tr captures names lit cs rs log call a}
    (record : NativeC10Package.Record files codes entries table messages ctx hist states i enc chain
      m protect limit strict d w v r inputs tr captures names lit cs rs log call a req)
    (network : r.d.network = net.bytes) (earlier : List (Event r.p)) :
    ∃ seen cap, collect r.s earlier r.xs = [(seen,batch call)] ∧
      priorSend seen (batch call) cap = true ∧ item chain net (project r.p) (batch call) cap = true := by
  obtain ⟨front,rest,delivery,sig,loc,mem,_,same,_,bound,pair,_⟩ := record.signatures.release
  have proof := record.receipt.browser
  have one : NativeC10Single.count r.xs = 1 := by rw [NativeC10Single.count,proof.one]; rfl
  have quiet := (NativeC10Single.isolate one loc).1
  have ran := proof.executed
  rw [← (NativeC10Single.quiet quiet r.s).2] at ran
  have active := proof.nonempty
  rw [proof.operations] at active
  have entry := WireRecords.fromRecord record network
  have sent := WireOrigin.observed (net := net) entry.codec entry.networkBytes entry.account same bound pair
  refine ⟨earlier ++ events front,capture delivery,single record.piece.postedOnce loc ran active,
    (EarlierSend.prior_iff entry.tag).mpr ⟨delivery,List.mem_append_right _ mem,same,rfl⟩,?_⟩
  exact (WireList.tagged entry.tag).mpr ⟨congrArg CanonicalRequest.Request.body same,
    WireMatch.publicCheck sent entry.codec entry.noAlias⟩

theorem complete (history : Linked files codes entries table messages enc chain m protect strict
    net.bytes p s w v xs ts bs ps rows) (earlier : List (Event p)) :
    ∃ vs, verify chain net (project p) bs vs = true ∧ allBefore (collect s earlier xs) vs = true := by
  induction history with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons _ _ _ _ _ _ _ _ _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ record nw output hub rest ih =>
    obtain ⟨seen,cap,window,hit,ok⟩ := recorded (net := net) record nw earlier
    obtain ⟨tail,valid,priorOK⟩ := ih (earlier ++ events r.xs)
    refine ⟨cap :: tail,Bool.and_eq_true_iff.mpr ⟨ok,valid⟩,?_⟩
    rw [PostingWindow.append,window]
    simpa only [List.singleton_append,allBefore,List.length_cons,Nat.succ.injEq,
      List.zip_cons_cons,List.all_cons,hit,Bool.true_and] using priorOK

open Lean in
run_elab do
  for name in #[`EarlierValid.single,
      `EarlierValid.recorded,
      `EarlierValid.complete] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end EarlierValid
