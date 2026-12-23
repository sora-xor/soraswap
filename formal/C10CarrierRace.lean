/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierRejection

namespace CarrierRace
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
open StatementRecovery (Phase)
open CarrierSequence (replay)

variable {n : Nat} {p : Population} {cfg : Policy}
  {start mid last : Head n} {job next : Proposal p n} {raw out key : Bytes}
  {k i j h : Nat} {v : Capture} {t : Ticket} {a : Source}
variable {jobs other : List (Proposal p n)} {phase : Phase} {live : Head n}
  {reply : Option Bytes}

/-- Compute against a private snapshot. Publishing the whole updated head
and checking its predecessor are one atomic operation in this model. -/
def install (cfg : Policy) (base live : Head n) (job : Proposal p n)
    (phase : Phase) : Head n × Option Bytes :=
  if phase = .before ∨ base.index.tip ≠ live.index.tip then (live,none)
  else match check cfg base job with
    | none => (live,none)
    | some (next,b) => (next,if phase = .finish then some b else none)

theorem before : install cfg start live job .before = (live,none) := by
  simp [install]

theorem stale (diff : start.index.tip ≠ live.index.tip) :
    install cfg start live job phase = (live,none) := by
  simp [install,diff]

theorem failed (bad : check cfg start job = none) :
    install cfg start live job phase = (live,none) := by
  simp [install,bad]

theorem lost (ok : check cfg start job = some (last,raw)) :
    install cfg start start job .after = (last,none) := by
  simp [install,ok]

theorem delivered (ok : check cfg start job = some (last,raw)) :
    install cfg start start job .finish = (last,some raw) := by
  simp [install,ok]

/-- A stale prepared decision cannot be linearized using a sibling's state.
The snapshot must be an ancestor on the same history. -/
theorem linear (ancestor : replay cfg start jobs = some live)
    (done : install cfg start live job phase = (last,reply)) :
    (last = live ∧ reply = none) ∨
      ∃ bytes, check cfg live job = some (last,bytes) ∧ phase ≠ .before ∧
        reply = if phase = .finish then some bytes else none := by
  by_cases equal : start.index.tip = live.index.tip
  · cases CarrierSequence.same ancestor equal
    by_cases stop : phase = .before
    · subst phase; rw [before] at done; cases done; exact .inl ⟨rfl,rfl⟩
    cases pass : check cfg start job with
    | none => rw [failed pass] at done; cases done; exact .inl ⟨rfl,rfl⟩
    | some pair =>
      rcases pair with ⟨mid,b⟩
      simp only [install,stop,ne_eq,not_true_eq_false,or_self,ite_false,pass] at done
      cases done
      exact .inr ⟨b,rfl,stop,rfl⟩
  · rw [stale equal] at done
    cases done
    exact .inl ⟨rfl,rfl⟩

theorem singleWinner (ok : check cfg start job = some (last,raw)) (later : replay cfg last other = some live)
    (rival : Proposal p n) :
    install cfg start live rival phase = (live,none) := by
  apply stale
  have inc := (CarrierGate.committed ok).2.2.2.1
  have stepsTaken := CarrierSequence.count later
  omega

/-- Includes failed checks, lost responses, stale proposals and aborted writes. -/
inductive Runs (cfg : Policy) (p : Population) (start : Head n) : Head n → Prop where
  | beginAt : Runs cfg p start start
  | step {base live : Head n} {jobs : List (Proposal p n)}
      (prev : Runs cfg p start live) (ancestor : replay cfg base jobs = some live)
      (job : Proposal p n) (phase : Phase) :
      Runs cfg p start (install cfg base live job phase).1

theorem serializable (runs : Runs cfg p start last) :
    ∃ order : List (Proposal p n), replay cfg start order = some last := by
  induction runs with
  | beginAt => exact ⟨[],rfl⟩
  | @step base live js prev ancestor task stage ih =>
    obtain ⟨prefixJobs,pass⟩ := ih
    cases eq : install cfg base live task stage with
    | mk target reply =>
      rcases linear ancestor eq with same|⟨b,yes,_⟩
      · exact ⟨prefixJobs,by rw [← same.1] at pass; exact pass⟩
      · exact ⟨prefixJobs ++ [task],CarrierSequence.append.mpr
          ⟨live,pass,CarrierSequence.cons.mpr ⟨target,b,yes,rfl⟩⟩⟩

theorem lostRetry (sound : Sound start.index) (ok : check cfg start job = some (last,raw))
    (later : Runs cfg p last live) (seen : key ∈ ids job.sources)
    (again : key ∈ ids next.sources) :
    install cfg start start job .after = (last,none) ∧
    install cfg live live next phase = (live,none) := by
  obtain ⟨order,path⟩ := serializable later
  exact ⟨lost ok,failed (CarrierSequence.noRetry sound ok path seen again)⟩

open Lean in
run_elab do
  for name in #[`CarrierRace.before,
      `CarrierRace.stale,
      `CarrierRace.failed,
      `CarrierRace.lost,
      `CarrierRace.delivered,
      `CarrierRace.linear,
      `CarrierRace.singleWinner,
      `CarrierRace.serializable,
      `CarrierRace.lostRetry] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierRace
