/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Fresh
import SoraSwap.CodeC10Prefixes

/-!
Model the exact symbolic asset output of a completed run from public
operations, names, literals and registration domains. Scan all three
channels over entire histories, including every possible byte prefix.
-/
namespace SoraSwap.NativeC10Output
open CodeC10Privacy (Packet Channel stream)
open CodeC10Exposure (Run Checked Literals)
open CodeC10HostFrame (Word)
open CodeC10Events (observed)
open CodePublicFrame (Names)
open NativeC10Verification (Public publicInput)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open CredentialBinding (Uses)
open SignerTimeline (Population Event)

variable {n : Nat} {p : Population} {es : List (Event p)}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {ps : List Packet} {r : Run n Word} {names : Names n} {lit : Literals}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {xs : List (CodeC10HostQueue.Input n)}

def predict (names : Names n) (lit : Literals) (input : Public n) :=
  CodeC10Privacy.projected names input.journal
    (CodeC10Exposure.rebuild lit (input.journal.map fun o => AssetTrace.kind o.action) input.homes)

theorem complete (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) :
    predict names lit (publicInput r xs) = r.calls.map observed :=
  CodeC10Exposure.predict ok h

def channels (ps : List Packet) (ch : Channel) := [(true,stream ch ps)]

def check (c : Codecs) (secrets : Credentials) (es : List (Event p))
    (idle : List Nat) (texts : List String) (ps : List Packet) :=
  CodeC10Prefixes.approve c secrets es idle texts (channels ps)

structure Safe (c : Codecs) (es : List (Event p)) (idle : List Nat)
    (texts : List String) (raw : Bytes) : Prop where
  data : ∀ t ∈ texts, ∀ value, value ≠ "" →
    (value = t ∨ value = c.jsonEscape t ∨ value = c.urlQuote t ∨ value = c.base64 t) →
      ¬ List.IsInfix (utf8 value) raw ∧ ¬ List.IsInfix (utf8 value) (OutputEscapes.decode raw)
  key : ∀ i, Uses es i ∨ i ∈ idle →
    PrivateCoverage.Protected (p.secret i) raw ∧
    ∀ view part, CurlRelease.Reading raw view → List.IsInfix part view →
      ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word part

theorem protectedOutput (pass : check c secrets es idle texts ps = true)
    (ch : Channel) (b : Bytes) (earlier : List.IsPrefix b (stream ch ps)) :
    Safe c es idle texts b := by
  obtain ⟨base,prefixes⟩ := CodeC10Prefixes.approval.mp pass
  obtain ⟨_,complete,_⟩ := (CodeC10Readback.approval _).mp base
  have scan : PrivateCoverage.scan c secrets es idle texts [(true,b)] = true :=
    PrivateCoverage.scan_iff.mpr ⟨complete,prefixes ch b (by
      simpa [CodeC10Readback.parts,channels] using earlier)⟩
  constructor
  · intro t hit value nonempty form
    simpa using PrivateCoverage.sensitive scan hit nonempty form
  · intro i use
    have text : PrivateRecordPrivacy.TextSafe (p.secret i) b := by
      simpa using PrivateCoverage.signer_text scan use
    exact ⟨by simpa using PrivateCoverage.signer scan use,fun _ _ reading fragment =>
      SignerSpelling.excludes_iff.mp
        (SignerSpelling.substream (SignerSpelling.reading text reading) fragment)⟩

end SoraSwap.NativeC10Output
