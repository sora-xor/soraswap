/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlRelease
import SoraSwap.InlineEnrollment

/-!
Bind the credentials in a signer history to the scanner used by curl.
Coverage is a premise about the inputs supplied to that scanner. A
successful release then protects both capture order and each separate
destination, with an independent escape decoder per scan. This does not
authorize concatenating delivered parts in a new order.
-/
namespace SoraSwap.InlineCurl

open SignerTimeline (Population Event)
open CredentialBinding (Uses)
open PrivateCoverage (Complete)
open ClientEcho (Credentials utf8)
open ClientEcho.Projection (passed)
open ResponseTokens (Auth Codecs forms)
open CurlRelease (Capture Reading Hidden)
open CurlRelease.Projection (codecs files outputs release)
open CurlBinding.Projection (descriptor read)
open SigningFiles (Bytes)

structure Guarded (c : Codecs) {p : Population} (es : List (Event p))
    (idle : List Nat) (text : List String) (raw : Bytes) : Prop where
  keys : ∀ i, Uses es i ∨ i ∈ idle → InlinePrivacy.Shielded (p.secret i) raw
  views : ∀ i, Uses es i ∨ i ∈ idle → ∀ bs, Reading raw bs →
    Hidden (p.secret i) bs ∧ PrivateRecordPrivacy.Excludes (p.secret i) bs ∧
      InlinePrivacy.Excluded (p.secret i) bs
  privateData : ∀ t ∈ text, ∀ u ∈ forms (codecs c) t, u ≠ "" → ∀ bs, Reading raw bs →
    ¬ List.IsInfix (utf8 u) bs

structure Protected (c : Codecs) (k : Credentials) (sent : Auth) {p : Population}
    (es : List (Event p)) (idle : List Nat) (text : List String)
    (x : Capture) (out : List Bytes) : Prop where
  matched : sent = k.login
  layout : out = outputs x
  combined : CurlBinding.Protected c sent (files x) ∧
    Guarded c es idle text ((files x).map Prod.snd).flatten
  captured : ∀ f ∈ files x, CurlBinding.Protected c sent [f] ∧ Guarded c es idle text f.2
  released : ∀ bs ∈ out, CurlBinding.Protected c sent [(true,bs)] ∧ Guarded c es idle text bs

variable {p : Population} {c : Codecs} {k : Credentials} {sent : Auth}
  {es : List (Event p)} {idle : List Nat} {text : List String}
  {x : Capture} {curlOK fanoutOK : Bool} {out : List Bytes}

theorem guarded {fs : List CurlRelease.File}
    (complete : Complete (codecs c) k es idle text)
    (pass : passed (codecs c) k fs = true) :
    Guarded c es idle text (fs.map Prod.snd).flatten := by
  have all := (CurlRelease.scan (c := c) pass).2.2
  constructor
  · intro i use
    exact InlinePrivacy.inspected (PrivateCoverage.includes_iff.mpr (complete.2.1 i use)) pass
  · intro i use bs how
    obtain ⟨token,selected,parsed⟩ := complete.2.1 i use
    have hidden := (all bs how).2 token selected _ parsed
    have payload := hidden.2.2.2.2.2 _ (PrivateRecord.spelling (p.secret i).val).2
    exact ⟨hidden,
      fun _ canonical hit => payload ((PrivateRecordPrivacy.contains canonical).trans hit),
      fun _ _ spelling hit => payload ((InlinePrivacy.contains spelling).trans hit)⟩
  · intro t hit u form nonempty bs how
    exact (all bs how).1 u ⟨nonempty,t,(complete.2.2 t hit).2,by simpa [forms] using form⟩

theorem released (valid : CurlBinding.Valid sent) (scanValid : CurlBinding.Valid k.login)
    (complete : Complete (codecs c) k es idle text)
    (ok : release c k (read k.login (some (descriptor sent))) x curlOK fanoutOK = some out) :
    Protected c k sent es idle text x out := by
  obtain ⟨same,auth,one,sentOut⟩ := CurlRelease.sent_auth valid scanValid ok
  obtain ⟨_,whole,each,_,layout⟩ := CurlRelease.released_iff.mp ok
  have captured (f : CurlRelease.File) (mem : f ∈ files x) : Guarded c es idle text f.2 := by
    simpa using guarded complete (each f mem)
  refine ⟨same,layout,⟨auth,guarded complete whole⟩,
    fun f mem => ⟨one f mem,captured f mem⟩,?_⟩
  intro bs mem
  refine ⟨sentOut bs mem,?_⟩
  rw [layout,outputs,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨f,body,rfl⟩ | other
  · exact captured f (by simp [files,body])
  · rw [List.mem_cons,List.mem_singleton] at other
    rcases other with rfl | rfl
    · exact captured x.stdout (by simp [files])
    · exact captured x.stderr (by simp [files])

end SoraSwap.InlineCurl
