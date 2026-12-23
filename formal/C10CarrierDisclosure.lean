/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierRace

namespace CarrierDisclosure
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
open SerialGate (Policy Entry)
open SerialRun (steps receipts)
open SerialRelease (release)
open CarrierIndex (Sound publish)
open CarrierGate (Head Proposal check)
open CarrierRace (install)
open CarrierSequence (replay)
open StatementRecovery (Phase)
open SerialSecurity (Screened data)
open WirePrivacy (joined)
open WireTrace (browser)
open WriterCredentials (outputs)
open CredentialGuard (Contains allUsers)
open SignerIsolation (Item)
open WalletRegistry (InScope)
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)

variable {n : Nat} {p : Population} {cfg : Policy}
  {start mid last : Head n} {job next : Proposal p n} {raw out key : Bytes}
  {k i j h : Nat} {v : Capture} {t : Ticket} {a : Source}
variable {jobs : List (Proposal p n)} {live : Head n} {phase : Phase}
  {part view wire msg : Bytes} {m : Layout n} {w z : Store} {strict : Bool}
  {ts : List Tagged} {bs : List (Batch n)}

theorem visible (ancestor : replay cfg start jobs = some live)
    (done : install cfg start live job phase = (last,some raw)) :
    start = live ∧ phase = .finish ∧ check cfg live job = some (last,raw) ∧
      raw = data job.pages := by
  have eq : start.index.tip = live.index.tip := by
    apply Classical.byContradiction
    intro diff
    rw [CarrierRace.stale diff] at done
    cases done
  rcases CarrierRace.linear ancestor done with same|⟨b,yes,_,reply⟩
  · cases same.2
  split at reply
  · rename_i finish
    cases reply
    exact ⟨CarrierSequence.same ancestor eq,finish,yes,
      SerialRelease.bytes (SerialRelease.accepted.mp (CarrierGate.serial yes)).2⟩
  · contradiction

theorem independent (ok : check cfg start job = some (last,raw))
    (other : check cfg mid next = some (live,out)) (same : job.pages = next.pages) :
    raw = out := by
  rw [SerialRelease.bytes (SerialRelease.accepted.mp (CarrierGate.serial ok)).2,
    SerialRelease.bytes (SerialRelease.accepted.mp (CarrierGate.serial other)).2,same]
  rfl

theorem guarded (ancestor : replay cfg start jobs = some live)
    (done : install cfg start live job phase = (last,some raw)) :
    Screened cfg job.pages (joined (browser (events (steps job.pages))) raw
      (job.pages.flatMap Entry.packets) job.order) ∧
    Screened cfg job.pages (joined (receipts job.pages) raw
      (job.pages.flatMap Entry.packets) job.order) ∧
    ∀ out ∈ outputs raw (job.pages.flatMap Entry.packets) job.order, Screened cfg job.pages out := by
  exact SerialSecurity.guarded (CarrierGate.serial (visible ancestor done).2.2.1)

theorem hidden (ancestor : replay cfg start jobs = some live)
    (done : install cfg start live job phase = (last,some raw))
    (i : Nat) {x : Item} (sensitive : Contains p allUsers x) :
    ¬ SharedObserver.Before (events (steps job.pages)) i x ∧
    ¬ EdObserver.Before (events (steps job.pages)) i x := by
  exact SerialSecurity.hidden (CarrierGate.serial (visible ancestor done).2.2.1) i sensitive

theorem withheld (hit : CredentialBinding.Uses (events (steps job.pages)) i ∨
      i ∈ job.pages.flatMap Entry.idle)
    (found : List.IsInfix part (data job.pages))
    (reading : CurlRelease.Reading part view)
    (cut : List.IsInfix wire view) (encoded : SeedCompact.Spells wire msg)
    (leak : List.IsInfix (p.secret i).val msg) :
    install cfg start live job phase = (live,none) := by
  apply CarrierRace.failed
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨fin,b⟩ pass
  have releaseOk := CarrierGate.serial pass
  rw [SerialSecurity.withheld hit found reading cut encoded leak] at releaseOk
  contradiction

theorem protectedSlice (ancestor : replay cfg start jobs = some live)
    (done : install cfg start live job phase = (last,some raw))
    (trace : SerialTrace.Consecutive cfg m strict p live.book.balances w z job.pages ts bs)
    (hit : InScope (events (steps job.pages)) (job.pages.flatMap Entry.idle)
      (job.pages.flatMap Entry.rows) i)
    (slice : List.IsInfix part raw) :
    WriterCredentials.Protected p i part ∧ SeedIntervals.Safe (p.secret i) part := by
  exact SerialSecurity.shared (CarrierGate.serial (visible ancestor done).2.2.1) trace hit slice

open Lean in
run_elab do
  for name in #[`CarrierDisclosure.visible,
      `CarrierDisclosure.independent,
      `CarrierDisclosure.guarded,
      `CarrierDisclosure.hidden,
      `CarrierDisclosure.withheld,
      `CarrierDisclosure.protectedSlice] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierDisclosure
