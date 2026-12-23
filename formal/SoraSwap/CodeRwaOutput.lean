/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaDisclosure
import SoraSwap.CodeRwaRelease

/-!
An adaptive reader can choose each query from the preceding public
answer. Check the complete rendered transcript, including adjacent
output. The scan's accept/reject bit is a separate observation.
-/
namespace SoraSwap.CodeRwaOutput
open CodePolicy (Loaded)
open CodeRwaDirectory (Directory)
open CodeRwaRead (Windows Query Public Accurate publicData answer read)
open CodeRwaRelease (Chunks)
open CodeRoutePublication (Safe)
open SignerTimeline (Population)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)

variable {n m v : Nat} {p : Population}

inductive Plan (m v : Nat) where
  | done
  | ask (q : Query m v) (next : List Nat → Plan m v)

abbrev Transcript (m v : Nat) := List (Query m v × List Nat)

def collect (file : CodeImage.File) (d : Directory n m v) (w : Windows v) :
    Plan m v → Option (Transcript m v)
  | .done => some []
  | .ask q next => do
    let r ← read file d w q
    return (q,r) :: (← collect file d w (next r))

def expected (u : Public n m v) : Plan m v → Transcript m v
  | .done => []
  | .ask q next =>
    let r := answer u q
    (q,r) :: expected u (next r)

def release (file : CodeImage.File) (d : Directory n m v) (w : Windows v)
    (plan : Plan m v) (render : Transcript m v → Chunks) (prior later : Chunks)
    (c : Codecs) (creds : Credentials) (events : List (SignerTimeline.Event p))
    (idle : List Nat) (texts : List String) : Option Chunks := do
  let rows ← collect file d w plan
  let chunks := prior ++ render rows ++ later
  guard (PrivateCoverage.scan c creds events idle texts chunks)
  return chunks

variable {x : Loaded} {d f : Directory n m v} {w z : Windows v}
  {plan : Plan m v} {render : Transcript m v → Chunks} {prior later chunks : Chunks}
  {c : Codecs} {creds : Credentials} {events : List (SignerTimeline.Event p)}
  {idle : List Nat} {texts : List String}

theorem transcript (ok : CodeRwaViews.Checked x) (fits : Accurate d w) (qs : Plan m v) :
    collect x.file d w qs = some (expected (publicData d) qs) := by
  induction qs with
  | done => rfl
  | ask q next ih => simp [collect,expected,CodeRwaRead.exact ok fits,ih]

theorem adaptive (ok : CodeRwaViews.Checked x) (left : Accurate d w) (right : Accurate f z) :
    (∀ qs, collect x.file d w qs = collect x.file f z qs) ↔ publicData d = publicData f := by
  constructor
  · intro same
    apply CodeRwaDisclosure.recover
    intro q
    have one := same (.ask q fun _ => .done)
    simpa [transcript ok left,transcript ok right,expected] using one
  · intro same qs
    rw [transcript ok left,transcript ok right,same]

theorem emitted (ok : CodeRwaViews.Checked x) (fits : Accurate d w) :
    release x.file d w plan render prior later c creds events idle texts = some chunks ↔
      chunks = prior ++ render (expected (publicData d) plan) ++ later ∧
      PrivateCoverage.scan c creds events idle texts chunks = true := by
  have reject : (failure : Option Unit) = none := rfl
  by_cases pass : PrivateCoverage.scan c creds events idle texts
    (prior ++ render (expected (publicData d) plan) ++ later) = true
  · simp [release,transcript ok fits,guard]
    grind
  · simp [release,transcript ok fits,guard,reject]
    grind

theorem safe (ok : CodeRwaViews.Checked x) (fits : Accurate d w)
    (published : release x.file d w plan render prior later c creds events idle texts =
      some chunks) :
    PrivateCoverage.Complete c creds events idle texts ∧
    ∀ i, CredentialBinding.Uses events i ∨ i ∈ idle →
      Safe p i c texts (chunks.map Prod.snd).flatten := by
  have pass := ((emitted ok fits).mp published).2
  exact ⟨(PrivateCoverage.scan_iff.mp pass).1,fun _ used =>
    ⟨PrivateCoverage.signer pass used,PrivateCoverage.signer_text pass used,
      fun _ hit _ live choices => PrivateCoverage.sensitive pass hit live choices⟩⟩

theorem released {out : Chunks} {other : Credentials} {extra : List String} {rest : List Nat}
    {ys : List (SignerTimeline.Event p)} (ok : CodeRwaViews.Checked x)
    (left : Accurate d w) (right : Accurate f z) (same : publicData d = publicData f)
    (one : release x.file d w plan render prior later c creds events idle texts = some chunks)
    (two : release x.file f z plan render prior later c other ys rest extra = some out) :
    chunks = out := by
  rw [((emitted ok left).mp one).1,((emitted ok right).mp two).1,same]

end SoraSwap.CodeRwaOutput
