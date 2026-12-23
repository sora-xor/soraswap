/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherCustody
import SoraSwap.ManifestReceipt

/-! Captured bytes are the shell strings after command substitution,
before redaction. The read flag denotes successful collection of stderr.
Scan permission depends on the bytes of the second file visit. On the
submit path this check precedes key cleanup, including on command errors. -/
namespace SoraSwap.PublisherCapture

open SigningFiles (Bytes)
open PublisherCleanup (Target Plan result ack)
open PublisherDecision (Outcome accepted Decision evaluate)
open KeyContinuity (Export written)
open ManifestCustody (Session Ready captures stage)
open ManifestReceipt (Output checked waiting Protected)
open FileCustody (Action)

structure Capture where
  stdout : Bytes
  stderr : Bytes
  readOK : Bool
  exitCode : Nat
  credentials : ClientEcho.Credentials
  codecs : ResponseTokens.Codecs
  diagnostics : Target
  cleanup : Plan

def diagnostic (u : Nat) (c : Capture) := result u c.diagnostics c.cleanup

def output (u : Nat) (c : Capture) (k : Outcome) : Output :=
  ⟨c.stdout,c.stderr,c.credentials,c.codecs,accepted (diagnostic u c),c.exitCode,accepted k⟩

def scan (o : Output) (file : Option Bytes) :=
  (file.bind PrivateToken.token).any (checked o)

def submit (s : Session) (xs : List Action) (c : Capture) (t : Target) (p : Plan) : Decision :=
  let k := result s.user t p
  let o := output s.user c k
  let passed := scan o (captures s (stage s xs)).2
  evaluate .submit (c.exitCode == 0) c.readOK passed (diagnostic s.user c) k

def release (s : Session) (xs : List Action) (c : Capture) (t : Target) (p : Plan) :=
  if (submit s xs c t p).output then some (c.stdout,c.stderr) else none

variable {s : Session} {xs : List Action} {c : Capture} {t : Target} {p : Plan}
  {key : String} {e : Export} {k : SigningBoundary.Seed}

theorem calls :
    (submit s xs c t p).diagnostics = (PublisherCleanup.visits s.user c.diagnostics c.cleanup).length ∧
    (submit s xs c t p).credentials = (PublisherCleanup.visits s.user t p).length := by
  rw [PublisherCleanup.visit_count.1,PublisherCleanup.visit_count.1]
  exact ⟨rfl,rfl⟩

theorem waited : (submit s xs c t p).advance = true ↔
    c.readOK = true ∧ waiting s xs (output s.user c (result s.user t p)) = true := by
  simp [submit,evaluate,PublisherDecision.hasCredential,waiting,ManifestReceipt.waitForPin,
    scan,output,and_assoc]

theorem waiting_iff (ready : Ready s key e xs) :
    (submit s xs c t p).advance = true ↔
      c.readOK = true ∧ ack s.user c.diagnostics c.cleanup.first = true ∧
      (∃ secret, PrivateToken.token (written e) = some secret ∧
        checked (output s.user c (result s.user t p)) secret = true) ∧
      c.exitCode = 0 ∧ ack s.user t p.first = true := by
  rw [waited,ManifestReceipt.wait_iff ready]
  simp only [output,diagnostic,result,PublisherDecision.first_only]

theorem release_iff (ready : Ready s key e xs) {streams : Bytes × Bytes} :
    release s xs c t p = some streams ↔
      c.readOK = true ∧ ack s.user c.diagnostics c.cleanup.first = true ∧
      (∃ secret, PrivateToken.token (written e) = some secret ∧
        checked (output s.user c (result s.user t p)) secret = true) ∧
      (c.stdout,c.stderr) = streams := by
  unfold release submit
  rw [PublisherDecision.submit_order,ManifestCustody.same_bytes ready]
  cases tok : PrivateToken.token (written e) <;>
    simp [scan,tok,diagnostic,result,PublisherDecision.first_only,and_assoc]

theorem blocked (bad : c.readOK = false ∨ ack s.user c.diagnostics c.cleanup.first = false) :
    release s xs c t p = none ∧ (submit s xs c t p).advance = false := by
  rcases bad with read | denied <;>
    simp [release,submit,evaluate,diagnostic,result,PublisherDecision.first_only, *]

theorem failed_key (bad : ack s.user t p.first = false) :
    (submit s xs c t p).advance = false := by
  simp [submit,evaluate,PublisherDecision.hasCredential,result,PublisherDecision.first_only,bad]

theorem released (ready : Ready s key e xs) {tools : ManifestSigning.Tools}
    (load : ManifestKey.read tools.derive (written e) = some k)
    {streams : Bytes × Bytes} (ok : release s xs c t p = some streams) :
    streams = (c.stdout,c.stderr) ∧ Protected k (output s.user c (result s.user t p)) := by
  obtain ⟨_,_,⟨_,token,clean⟩,rfl⟩ := (release_iff ready).mp ok
  exact ⟨rfl,ManifestReceipt.protected_output load token clean⟩

theorem hidden (ready : Ready s key e xs) {tools : ManifestSigning.Tools}
    (load : ManifestKey.read tools.derive (written e) = some k)
    (exposed : ¬Protected k (output s.user c (result s.user t p))) :
    release s xs c t p = none ∧ (submit s xs c t p).advance = false := by
  constructor
  · cases h : release s xs c t p with
    | none => rfl
    | some pair => exact (exposed (released ready load h).2).elim
  · rw [← Bool.not_eq_true]
    intro advance
    obtain ⟨_,_,⟨_,token,clean⟩,_⟩ := (waiting_iff ready).mp advance
    exact exposed (ManifestReceipt.protected_output load token clean)

/-- The helper can report a missing name as successful. The extra premise
about the first probe is essential for an unlink guarantee. -/
theorem deletion {name : String} (ready : Ready s key e xs)
    (ok : (submit s xs c ⟨name,e.initial⟩ p).advance = true) :
    PrivateCleanup.Removed s.user (stage s (PublisherCustody.trace s e xs name p)) ↔
      p.first ≠ .missing := by
  have first := (waiting_iff ready).mp ok
  exact (PublisherCustody.retired ready).trans
    (PublisherCleanup.first_effect (PublisherCleanup.success.mpr first.2.2.2.2))

end SoraSwap.PublisherCapture
