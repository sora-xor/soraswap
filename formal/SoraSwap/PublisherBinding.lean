/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherCapture
import SoraSwap.PublisherTokenFile

/-! Config-set consumes a staged token or has no token option. A failed
read or failed diagnostic cleanup clears both original streams before the
scan, and a failed token cleanup clears them after it. The model records
permission to pass the original bytes to the redactor. Empty replacement
bytes and the generic failure message contain no command output. -/
namespace SoraSwap.PublisherBinding

open SigningFiles (Bytes)
open ClientEcho (utf8)
open PublisherToken (Valid)
open PublisherToken.Projection (keys header)
open PublisherCapture (Capture diagnostic)
open PublisherCleanup (Target Plan result ack)
open PublisherDecision (evaluate Decision)
open ManifestCustody (Session Ready captures stage)
open CurlRelease.Projection (codecs)
open FileCustody (Action)

def stream (c : Capture) := c.stdout ++ [10] ++ c.stderr

def checked (c : Capture) (files : List String) :=
  FragmentGuard.check (codecs c.codecs) {c.credentials with files} (stream c)

def run (s : Session) (xs : List Action) (c : Capture) (t : Target) (p : Plan) : Decision :=
  let read := (captures s (stage s xs)).2.bind PrivateToken.token
  evaluate .binding (c.exitCode == 0) c.readOK (read.any fun token => checked c [token])
    (diagnostic s.user c) (result s.user t p)

def report (s : Session) (xs : List Action) (c : Capture) (t : Target) (p : Plan) :=
  if (run s xs c t p).output then (c.stdout,c.stderr) else ([],[])

def anonymous (user : Nat) (c : Capture) :=
  evaluate .anonymous (c.exitCode == 0) c.readOK (checked c []) (diagnostic user c) .first

variable {s : Session} {xs : List Action} {c : Capture} {t : Target} {p : Plan}
  {token : String} {e : KeyContinuity.Export} {user : Nat}

theorem calls :
    (run s xs c t p).diagnostics = (PublisherCleanup.visits s.user c.diagnostics c.cleanup).length ∧
    (run s xs c t p).credentials = (PublisherCleanup.visits s.user t p).length := by
  rw [PublisherCleanup.visit_count.1,PublisherCleanup.visit_count.1]
  exact ⟨rfl,rfl⟩

theorem blocked (bad : c.readOK = false ∨
    ack s.user c.diagnostics c.cleanup.first = false ∨ ack s.user t p.first = false) :
    report s xs c t p = ([],[]) ∧ (run s xs c t p).advance = false := by
  rcases bad with read | diag | secret <;>
    simp [report,run,evaluate,PublisherDecision.hasCredential,PublisherDecision.binding,
      diagnostic,result,PublisherDecision.first_only, *]

theorem unreadable (bad : (captures s (stage s xs)).2.bind PrivateToken.token = none) :
    report s xs c t p = ([],[]) ∧ (run s xs c t p).advance = false := by
  simp [report,run,evaluate,bad]

theorem release_iff (ready : Ready s token e xs) (valid : Valid token) :
    (run s xs c t p).output = true ↔
      c.readOK = true ∧ ack s.user c.diagnostics c.cleanup.first = true ∧
      checked c [token] = true ∧ ack s.user t p.first = true := by
  simp only [run,(PublisherTokenFile.agreement ready valid).2,PublisherDecision.allowed]
  simp [diagnostic,PublisherCleanup.success]

theorem advance_iff : (run s xs c t p).advance = true ↔
    (run s xs c t p).output = true ∧ c.exitCode = 0 := by
  simp [run,evaluate,PublisherDecision.hasCredential,PublisherDecision.binding]
  grind

theorem anonymous_iff :
    (anonymous user c).credentials = 0 ∧
    ((anonymous user c).output = true ↔ c.readOK = true ∧
      ack user c.diagnostics c.cleanup.first = true ∧ checked c [] = true) ∧
    ((anonymous user c).advance = true ↔ (anonymous user c).output = true ∧ c.exitCode = 0) := by
  simp [anonymous,evaluate,PublisherDecision.hasCredential,PublisherDecision.binding,
    diagnostic,result,PublisherDecision.first_only,and_assoc]

theorem guarded {files : List String} (ok : checked c files = true)
    {part : Bytes} (inside : List.IsInfix part (stream c)) :
    FragmentGuard.Protected c.codecs {c.credentials with files} part := by
  exact FragmentGuard.protectedPart ok inside

theorem token_free (ready : Ready s token e xs) (valid : Valid token)
    (ok : (run s xs c t p).output = true) :
    header false (captures s (stage s xs)).1 = some (utf8 token) ∧
    ∀ part, List.IsInfix part (stream c) → ∀ view, CurlRelease.Reading part view →
      ¬List.IsInfix (utf8 token) view := by
  have pass := ((release_iff ready valid).mp ok).2.2.1
  refine ⟨(PublisherTokenFile.agreement ready valid).1,?_⟩
  intro part inside view reading
  have covered : ClientEcho.Covered (codecs c.codecs) (keys c.credentials token) token :=
    ⟨fun eq => valid.2.1 (by rw [eq]; rfl),token,.file (by simp [keys]),.inl rfl⟩
  exact ((guarded pass inside).1.2 view reading).1 _ covered

theorem suppressed (ready : Ready s token e xs) (valid : Valid token)
    (leak : ∃ part, List.IsInfix part (stream c) ∧ ∃ view, CurlRelease.Reading part view ∧
      List.IsInfix (utf8 token) view) :
    report s xs c t p = ([],[]) ∧ (run s xs c t p).advance = false := by
  obtain ⟨part,inside,view,reading,seen⟩ := leak
  have bad : (run s xs c t p).output ≠ true :=
    fun ok => (token_free ready valid ok).2 part inside view reading seen
  simp [report,bad,← Bool.not_eq_true,advance_iff]

theorem deletion {name : String} (ready : Ready s token e xs) (valid : Valid token)
    (ok : (run s xs c ⟨name,e.initial⟩ p).output = true) :
    PrivateCleanup.Removed s.user (stage s (PublisherCustody.trace s e xs name p)) ↔
      p.first ≠ .missing := by
  have first := (release_iff ready valid).mp ok
  exact (PublisherCustody.retired ready).trans
    (PublisherCleanup.first_effect (PublisherCleanup.success.mpr first.2.2.2))

end SoraSwap.PublisherBinding
