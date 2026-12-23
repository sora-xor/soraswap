/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateToken
import SoraSwap.CredentialBinding

/-!
An offline check of the actual inputs selected by the CLI scanner.
Each seed used to sign must be covered. The caller can include additional
idle profiles and nonempty sensitive strings such as passwords. Missing
inputs cause refusal even if the output by itself passes inspection.
No token or seed is added to a file or printed by this check.
-/
namespace SoraSwap.PrivateCoverage

open ClientEcho (Credentials utf8)
open ClientEcho.Projection (selected passed)
open CredentialBinding (Uses)
open ResponseTokens (Codecs)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SigningKeys.Projection (parse)
open SignerTimeline (Population Event)

def includes (c : Codecs) (k : Credentials) (key : Seed) :=
  (selected c k).any fun s => parse .secret s == some key

def covered (c : Codecs) (k : Credentials) {p : Population} : Event p → Bool
  | .send i _ | .detached i _ => includes c k (p.secret i)
  | .exposeKey _ | .exposePassword _ => false

def ready (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (privateText : List String) :=
  es.all (covered c k) &&
    idle.all (fun i => includes c k (p.secret i)) &&
    privateText.all (fun t => !t.isEmpty && (selected c k).contains t)

def scan (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (privateText : List String) (files : List (Bool × Bytes)) :=
  ready c k es idle privateText && passed c k files

variable {c : Codecs} {k : Credentials} {p : Population} {es : List (Event p)}
  {idle : List Nat} {privateText : List String} {files : List (Bool × Bytes)}
  {key : Seed} {i : Nat}

theorem includes_iff : includes c k key = true ↔
    ∃ t, ClientEcho.Seed c k t ∧ parse .secret t = some key := by
  simp [includes,List.any_eq_true,ClientEcho.seeds_iff]

theorem supplied {inputs : List Bytes} {raw : Bytes}
    (tokens : inputs.mapM PrivateToken.token = some k.files) (hit : raw ∈ inputs)
    (ok : PrivateAdmission.read raw = some key) : includes c k key = true :=
  includes_iff.mpr ⟨_,.file (PrivateToken.selected tokens hit ok),SigningKeys.parse_encode .secret true key⟩

def Complete (c : Codecs) (k : Credentials) (es : List (Event p))
    (idle : List Nat) (privateText : List String) : Prop :=
  (∀ i, Event.exposeKey i ∉ es ∧ Event.exposePassword i ∉ es) ∧
  (∀ i, Uses es i ∨ i ∈ idle →
    ∃ t, ClientEcho.Seed c k t ∧ parse .secret t = some (p.secret i)) ∧
  ∀ t ∈ privateText, t ≠ "" ∧ ClientEcho.Seed c k t

theorem ready_iff : ready c k es idle privateText = true ↔ Complete c k es idle privateText := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',String.isEmpty_eq_false_iff,
    List.contains_iff_mem,ClientEcho.seeds_iff,includes_iff]
  constructor
  · rintro ⟨⟨each,extra⟩,tokens⟩
    refine ⟨fun j => ⟨fun h => Bool.false_ne_true (each (.exposeKey j) h),
      fun h => Bool.false_ne_true (each (.exposePassword j) h)⟩,?_,tokens⟩
    intro j use
    rcases use with (⟨msg,hit⟩ | ⟨x,hit⟩) | hit
    · exact includes_iff.mp (each (.send j msg) hit)
    · exact includes_iff.mp (each (.detached j x) hit)
    · exact extra j hit
  · rintro ⟨hidden,users,tokens⟩
    refine ⟨⟨?_,fun j mem => users j (.inr mem)⟩,tokens⟩
    intro e mem
    cases e with
    | send j msg => exact includes_iff.mpr (users j (.inl (.inl ⟨msg,mem⟩)))
    | detached j x => exact includes_iff.mpr (users j (.inl (.inr ⟨x,mem⟩)))
    | exposeKey j => exact ((hidden j).1 mem).elim
    | exposePassword j => exact ((hidden j).2 mem).elim

theorem scan_iff : scan c k es idle privateText files = true ↔
    Complete c k es idle privateText ∧ passed c k files = true := by
  rw [scan,Bool.and_eq_true,ready_iff]

theorem missing (use : Uses es i ∨ i ∈ idle)
    (absent : ∀ t, ClientEcho.Seed c k t → parse .secret t ≠ some (p.secret i)) :
    scan c k es idle privateText files = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨t,chosen,parsed⟩ := (scan_iff.mp ok).1.2.1 i use
  exact absent t chosen parsed

def Protected (key : Seed) (stream : Bytes) : Prop :=
  SeedEcho.Safe key stream ∧ SeedEcho.Safe key (OutputEscapes.decode stream) ∧
  PrivateRecordPrivacy.Both key stream

theorem signer (ok : scan c k es idle privateText files = true) (use : Uses es i ∨ i ∈ idle) :
    Protected (p.secret i) (files.map Prod.snd).flatten := by
  obtain ⟨complete,pass⟩ := scan_iff.mp ok
  obtain ⟨_,source,parsed⟩ := complete.2.1 i use
  have safe := ClientEcho.signing_seed pass source parsed
  exact ⟨safe.1,safe.2,PrivateRecordPrivacy.both safe⟩

/-- Protect accepted alternate encodings of every covered signer, including
    an idle signer explicitly selected for the scan. -/
theorem signer_text (ok : scan c k es idle privateText files = true)
    (use : Uses es i ∨ i ∈ idle) :
    PrivateRecordPrivacy.TextSafe (p.secret i) (files.map Prod.snd).flatten := by
  have safe := signer ok use
  exact PrivateRecordPrivacy.text_safe ⟨safe.1,safe.2.1⟩

theorem sensitive (ok : scan c k es idle privateText files = true)
    {t s : String} (hit : t ∈ privateText) (nonempty : s ≠ "")
    (form : s = t ∨ s = c.jsonEscape t ∨ s = c.urlQuote t ∨ s = c.base64 t) :
    let stream := (files.map Prod.snd).flatten
    ¬ List.IsInfix (utf8 s) stream ∧ ¬ List.IsInfix (utf8 s) (OutputEscapes.decode stream) := by
  obtain ⟨complete,pass⟩ := scan_iff.mp ok
  exact ((ClientEcho.passed_iff files).mp pass).2.2.1 s ⟨nonempty,t,(complete.2.2 t hit).2,form⟩

end SoraSwap.PrivateCoverage
