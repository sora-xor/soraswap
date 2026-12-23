/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialOperation
import SoraSwap.CarrierCalls

namespace CarrierAttempts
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
open CarrierSources (Source Ticket Outcome payments payload ids tickets identify)
open CarrierCalls (Claim collect claim classify evidence includeTicket)
open MultiSigner (Call invocations)
open RequestSigning.Projection (Network)
open WireList (item project)

variable {p : Population} {n k : Nat} {chain : UInt16} {net : Network}
  {s : Ledger.State n} {xs left right : List (Step p n)} {c : Call n}
  {marks : List (Option Capture)} {v : Capture} {a : Claim p n}
  {sources : List Source} {mark : Option Capture} {t : Ticket}

/-- None means an invocation outside the committed block. It cannot have
posted a principal batch. Even an included rejection requires a signed send. -/
def allowed (chain : UInt16) (net : Network) (a : Claim p n) : Option Capture → Bool
  | none => decide (a.result ≠ .paid)
  | some v => EarlierSend.priorSend a.prior a.request v &&
    item chain net (project p) a.request v && TransactionReceipt.aligned p.blake [v]

def check (chain : UInt16) (net : Network) (s : Ledger.State n)
    (xs : List (Step p n)) (marks : List (Option Capture)) (sources : List Source) :=
  let cs := collect s [] xs
  decide (cs.length = marks.length) &&
    (cs.zip marks).all (fun pair => allowed chain net pair.1 pair.2) &&
    decide (tickets sources = evidence s xs marks)

theorem accepted : check chain net s xs marks sources = true ↔
    (invocations xs).length = marks.length ∧
    (∀ pair ∈ (collect s [] xs).zip marks, allowed chain net pair.1 pair.2 = true) ∧
    tickets sources = evidence s xs marks := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    CarrierCalls.length,and_assoc]

theorem checked (ok : check chain net s xs marks sources = true)
    (split : xs = left ++ .invoke c :: right) :
    ∃ m, marks[(invocations left).length]? = some m ∧
      (claim (ledger s left) (events left) c,m) ∈ (collect s [] xs).zip marks ∧
      allowed chain net (claim (ledger s left) (events left) c) m = true := by
  obtain ⟨len,all,_⟩ := accepted.mp ok
  have pos := CarrierCalls.position (s := s) split
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rw [CarrierCalls.length,len] at lt
  have hit := List.getElem?_eq_getElem lt
  have member : (claim (ledger s left) (events left) c,marks[(invocations left).length]) ∈
      (collect s [] xs).zip marks := List.mem_of_getElem? (i := (invocations left).length)
        (List.getElem?_zip_eq_some.mpr ⟨pos,hit⟩)
  exact ⟨_,hit,member,all _ member⟩

theorem authenticated :
    allowed chain net a (some v) = true ↔
      EarlierSend.priorSend a.prior a.request v = true ∧
      item chain net (project p) a.request v = true ∧
      DetachedSigning.Projection.digest p.blake v.frame.payload =
        PayloadHash.signing v.frame.payload := by
  simp [allowed,TransactionReceipt.exactDigest,and_assoc]

theorem included (ok : check chain net s xs marks sources = true)
    (split : xs = left ++ .invoke c :: right)
    (hit : marks[(invocations left).length]? = some (some v)) :
    Ticket.mk (payload v) (classify (ledger s left) c) ∈ tickets sources ∧
    allowed chain net (claim (ledger s left) (events left) c) (some v) = true := by
  obtain ⟨m,pos,member,pass⟩ := checked ok split
  cases Option.some.inj (pos.symm.trans hit)
  rw [(accepted.mp ok).2.2]
  exact ⟨List.mem_filterMap.mpr ⟨_,member,rfl⟩,pass⟩

theorem omitted (ok : check chain net s xs marks sources = true)
    (split : xs = left ++ .invoke c :: right)
    (hit : marks[(invocations left).length]? = some none) :
    AttemptInterval.emptyRange s left [.invoke c] := by
  obtain ⟨m,pos,_,pass⟩ := checked ok split
  cases Option.some.inj (pos.symm.trans hit)
  exact CarrierCalls.skipped (of_decide_eq_true pass)

theorem mandatory (ok : check chain net s xs marks sources = true)
    (split : xs = left ++ .invoke c :: right)
    (paid : classify (ledger s left) c = .paid) :
    ∃ cap, marks[(invocations left).length]? = some (some cap) ∧
      Ticket.mk (payload cap) .paid ∈ tickets sources := by
  obtain ⟨m,pos,_,pass⟩ := checked ok split
  cases m with
  | none => exact False.elim ((of_decide_eq_true pass) paid)
  | some cap => exact ⟨cap,pos,paid ▸ (included ok split pos).1⟩

theorem origin (ok : check chain net s xs marks sources = true)
    (hit : t ∈ tickets sources) :
    ∃ l d r cap, xs = l ++ .invoke d :: r ∧
      t = ⟨payload cap,classify (ledger s l) d⟩ ∧
      allowed chain net (claim (ledger s l) (events l) d) (some cap) = true := by
  obtain ⟨_,all,eq⟩ := accepted.mp ok
  rw [eq] at hit
  obtain ⟨⟨a,m⟩,mem,pass⟩ := List.mem_filterMap.mp hit
  have yes := all _ mem
  obtain ⟨l,d,r,split,same⟩ := CarrierCalls.origin (List.of_mem_zip mem).1
  rw [List.nil_append] at same
  subst a
  cases m with
  | none => contradiction
  | some cap => exact ⟨l,d,r,cap,split,(Option.some.inj pass).symm,yes⟩

open Lean in
run_elab do
  for name in #[`CarrierAttempts.accepted,
      `CarrierAttempts.checked,
      `CarrierAttempts.authenticated,
      `CarrierAttempts.included,
      `CarrierAttempts.omitted,
      `CarrierAttempts.mandatory,
      `CarrierAttempts.origin] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierAttempts
