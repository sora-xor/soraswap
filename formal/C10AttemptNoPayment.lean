/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptScreen

/-! Zero postings leave browser observations visible. Derive protection
from acceptance alone even when there is no compiled payment record. -/
namespace AttemptNoPayment
open SoraSwap
open MultiSigner (Step events)
open SignerTimeline (Population Event)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open WireTrace (browser)
open WirePrivacy (joined fields)
open AttemptGate (release)
open AttemptScreen (Separate)
open AttemptSecurity (receipts stream)
open AttemptRollback (trim)
open PostedHistory (posted)
open MultiSigner (ledger journal)
open WriterCredentials (outputs)
set_option Elab.async false

variable {n : Nat} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
  {es : List (Event p)} {vs us : List Capture} {cap : Capture} {enc : Encoding}
  {protect : Users} {ps : List Packet} {rows : List Row} {raw b part : Bytes}
  {forms : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {order : List (Option Channel)} {env : ClientIdentity.Present}
  {client : ClientIdentity.Request} {left mid right : List (Step p n)} {i : Nat}
  {d : BrowserSubmission.Delivery (p.context i)} {wire view msg : Bytes}

theorem onlyEvents (none : posted s xs = []) :
    trim s xs = (events xs).map Step.observe := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [show a :: xs = [a] ++ xs from rfl,PostedHistory.append,List.append_eq_nil_iff] at none
    rw [AttemptLift.cons,ih none.2]
    cases a with
    | observe => rfl
    | invoke c =>
      rcases AttemptLift.single (p := p) s (.invoke c) with skip|hit
      · rw [skip]; rfl
      obtain ⟨t,ran,active,_⟩ := AttemptLift.kept hit
      have bad := PostedHistory.occurrence (p := p) (l := []) (r := []) (s := s)
        (x := c) rfl ran active
      rw [List.nil_append,none.1] at bad
      exact (List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp bad.symm).2).elim

theorem unchanged (none : posted s xs = []) :
    ledger s xs = s ∧ journal s xs = [] := by
  have same := AttemptRollback.preserved s xs
  rw [same.balances,same.rows,onlyEvents none]
  generalize events xs = log
  induction log with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => exact ih

theorem interval (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)
    (split : xs = left ++ mid ++ right) :
    Separate (events xs) forms secrets idle texts rows (stream (browser (events mid))) ∧
    Separate (events xs) forms secrets idle texts rows (stream (receipts s left mid vs)) := by
  obtain ⟨sent,paid,_⟩ := AttemptScreen.guarded ok
  exact ⟨AttemptScreen.narrow sent (AttemptSecurity.sentSlice split),
    AttemptScreen.narrow paid AttemptSecurity.receiptSlice⟩

theorem receiptFree (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw) :
    vs = [] ↔ posted s xs = [] := by
  have len := WireList.length (WireTaira.accepted.mp (AttemptGate.accepted.mp ok).1).2.2.1
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,len]

theorem delivered (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)
    (sent : Event.send i (.browser d) ∈ events xs) :
    p.verification i = EdPublic.derive (p.secret i) ∧
    protect (NativeOwnerRules.owner enc (p.verification i)) = true ∧
    ∀ b ∈ fields (WireList.capture d),
      WriterCredentials.Protected p i b ∧ SeedIntervals.Safe (p.secret i) b := by
  have used : CredentialBinding.Uses (events xs) i := .inl ⟨_,sent⟩
  have enrolled := WalletRegistry.member.mpr
    (show WalletRegistry.InScope (events xs) idle rows i from .inl used)
  have pass := (WireTaira.accepted.mp (AttemptGate.accepted.mp ok).1).1
  have valid := WalletRegistry.valid_iff.mp (WalletScreen.accepted.mp pass).2.1
  have mem : WireList.capture d ∈ browser (events xs) :=
    List.mem_map.mpr ⟨(i,WireList.capture d),WireTrace.recorded.mpr ⟨d,sent,rfl⟩,rfl⟩
  refine ⟨valid.1 i enrolled,valid.2.1 i enrolled,?_⟩
  intro b hit
  have screen := AttemptScreen.narrow (AttemptScreen.guarded ok).1 (WirePrivacy.inside mem hit)
  exact screen.1.profiles i (.inl used)

theorem noPayment (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)
    (none : posted s xs = []) :
    vs = [] ∧ ledger s xs = s ∧ journal s xs = [] ∧
    Separate (events xs) forms secrets idle texts rows (stream (browser (events xs))) ∧
    release env client enc protect s ((events xs).map Step.observe) forms secrets idle texts ps rows order [] =
      some raw := by
  have empty := (receiptFree ok).mpr none
  have observation := (interval ok (left := []) (mid := xs) (right := []) (by simp)).1
  refine ⟨empty,(unchanged none).1,(unchanged none).2,observation,?_⟩
  rw [AttemptGate.normalized,onlyEvents none,empty] at ok
  exact ok

theorem withheld (split : xs = left ++ mid ++ right)
    (hit : CredentialBinding.Uses (events xs) i ∨ i ∈ idle)
    (found : List.IsInfix part (stream (browser (events mid))) ∨
      List.IsInfix part (stream (receipts s left mid vs)))
    (reading : CurlRelease.Reading part view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret i).val msg) :
    release env client enc protect s xs forms secrets idle texts ps rows order vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro out pass
  obtain ⟨sent,paid⟩ := interval pass split
  have active : WalletRegistry.InScope (events xs) idle [] i :=
    hit.elim Or.inl (fun h => .inr (.inl h))
  rcases found with a|b
  · exact (sent.1.profiles i active).2 part view wire a reading cut ⟨[],[],by simp⟩ encoded leak
  · exact (paid.1.profiles i active).2 part view wire b reading cut ⟨[],[],by simp⟩ encoded leak

open Lean in
run_elab do
  for name in #[`AttemptNoPayment.onlyEvents,
      `AttemptNoPayment.unchanged,
      `AttemptNoPayment.interval,
      `AttemptNoPayment.receiptFree,
      `AttemptNoPayment.delivered,
      `AttemptNoPayment.noPayment,
      `AttemptNoPayment.withheld] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptNoPayment
