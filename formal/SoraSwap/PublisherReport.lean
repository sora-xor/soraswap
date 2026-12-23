/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherBinding
import SoraSwap.PublisherExit

/-! The raw SoraFS wrapper returns stdout to its caller only after a
successful command. Config-set diagnostics enter a separate JSON report.
The final gate also depends on independent deployment and snapshot checks.
Responses reflect shell strings prior to redaction and jq parsing. -/
namespace SoraSwap.PublisherReport

open PublisherCapture (Capture diagnostic)
open PublisherDecision (evaluate)
open PublisherBinding (checked stream)
open PublisherCleanup (ack Plan Target)
open ManifestCustody (Session)
open FileCustody (Action)

def raw (u : Nat) (c : Capture) :=
  evaluate .raw (c.exitCode == 0) c.readOK (checked c []) (diagnostic u c) .first

def stdout (u : Nat) (c : Capture) :=
  if (raw u c).advance then some c.stdout else none

inductive Status where
  | completed
  | degraded
  | failed

def status (deploy snapshot : Bool) (cid : Status) (bindingFailed : Bool) : Status :=
  let earlier := if deploy && snapshot then cid else .degraded
  match cid with
  | .failed => .failed
  | _ => if bindingFailed then .failed else earlier

def success (report : Status) (written cleanupOK : Bool) : Bool :=
  match report with
  | .completed => written && cleanupOK
  | _ => false

def finish (s : Session) (xs : List Action) (c : Capture) (t : Target) (p : Plan)
    (object deploy snapshot : Bool) (cid : Status) :=
  status deploy snapshot cid (!(PublisherBinding.run s xs c t p).advance || !object)

variable {u : Nat} {c : Capture} {s : Session} {xs : List Action} {t : Target} {p : Plan}
  {object deploy snapshot written cleanupOK failed : Bool} {cid : Status}

theorem raw_iff :
    (raw u c).credentials = 0 ∧
    ((raw u c).output = true ↔ c.readOK = true ∧
      ack u c.diagnostics c.cleanup.first = true ∧ checked c [] = true) ∧
    ((raw u c).advance = true ↔ (raw u c).output = true ∧ c.exitCode = 0) := by
  simp [raw,evaluate,PublisherDecision.hasCredential,PublisherDecision.binding,
    diagnostic,PublisherCleanup.result,PublisherDecision.first_only,and_assoc]

theorem internal {value : SigningFiles.Bytes} (ok : stdout u c = some value) :
    value = c.stdout ∧ c.exitCode = 0 ∧ c.readOK = true ∧
    ack u c.diagnostics c.cleanup.first = true ∧
    ∀ part, List.IsInfix part (stream c) →
      FragmentGuard.Protected c.codecs {c.credentials with files := []} part := by
  unfold stdout at ok
  split at ok
  · rename_i next
    obtain ⟨allowed,exitCode⟩ := raw_iff.2.2.mp next
    obtain ⟨read,clean,passed⟩ := raw_iff.2.1.mp allowed
    exact ⟨(Option.some.inj ok).symm,exitCode,read,clean,fun _ h => PublisherBinding.guarded passed h⟩
  · contradiction

theorem completed :
    success (status deploy snapshot cid failed) written cleanupOK = true ↔
      deploy = true ∧ snapshot = true ∧ cid = .completed ∧ failed = false ∧
      written = true ∧ cleanupOK = true := by
  cases cid <;> cases failed <;> cases deploy <;> cases snapshot <;> simp [status,success]

theorem failed_binding (bad : (PublisherBinding.run s xs c t p).advance = false ∨ object = false) :
    finish s xs c t p object deploy snapshot cid = .failed ∧
    success (finish s xs c t p object deploy snapshot cid) written cleanupOK = false := by
  rcases bad with cmd | invalid <;> cases cid <;> simp [finish,status,success, *]

theorem failed_capture (bad : c.readOK = false ∨
    ack s.user c.diagnostics c.cleanup.first = false ∨ ack s.user t p.first = false) :
    PublisherBinding.report s xs c t p = ([],[]) ∧
    finish s xs c t p object deploy snapshot cid = .failed ∧
    success (finish s xs c t p object deploy snapshot cid) written cleanupOK = false := by
  have deny := PublisherBinding.blocked (xs := xs) bad
  exact ⟨deny.1, failed_binding (.inl deny.2)⟩

theorem completed_binding (ok :
    success (finish s xs c t p object deploy snapshot cid) written cleanupOK = true) :
    (PublisherBinding.run s xs c t p).output = true ∧ c.exitCode = 0 ∧ object = true ∧
    deploy = true ∧ snapshot = true ∧ cid = .completed ∧ written = true ∧ cleanupOK = true := by
  obtain ⟨d,snap,probe,good,rest⟩ := completed.mp ok
  simp only [Bool.or_eq_false_iff,Bool.not_eq_false',PublisherBinding.advance_iff] at good
  exact ⟨good.1.1,good.1.2,good.2,d,snap,probe,rest⟩

end SoraSwap.PublisherReport
