/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineAccount
import SoraSwap.InlineCurl

/-!
Connect the spelling of a signer's seed to the actual checks on the
signing observations, scanner inputs and curl capture. A redaction alias
can include any syntactically valid public half. This gives no authority
to sign with it. Output coverage follows the exact scans, in capture
order and separately for each destination. It assumes the supplied
history and bytes are complete and faithful.
-/
namespace SoraSwap.SignerSpelling

open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SigningKeys.Projection (parse)
open PrivateRecord (utf8)
open PrivateRecordPrivacy (NoSpelling TextSafe)
open CurlRelease (Reading Capture File)
open CurlRelease.Projection (files codecs release)
open CurlBinding.Projection (read descriptor)
open PrivateHistory (Observation event)
open SignerTimeline (Population Event)
open CredentialBinding (Derive Uses)
open ClientEcho (Credentials)
open ResponseTokens (Auth Codecs)

/-- A bare hex payload, a tagged key of either role carrying the seed
    bytes, or any inline spelling the scanner normalizes to that seed. -/
inductive Spelling (k : Seed) : Bytes → Prop where
  | payload {role t} : parse role t = some k →
      Spelling k (utf8 (String.ofList (t.toList.drop 6)))
  | tagged {role t} : parse role t = some k → Spelling k (utf8 t)
  | alias {s t} : InlineKey.normalize s = some t → parse .secret t = some k →
      Spelling k (utf8 s)

variable {k : Seed} {raw view part : Bytes} {s t : String}

/-- Even a mixed-case key pair with a mismatched public half contains
    the exact, case-preserving digits of its normalized token. -/
theorem alias_digits (norm : InlineKey.normalize s = some t) :
    List.IsInfix (utf8 (String.ofList (t.toList.drop 6))) (utf8 s) := by
  obtain ⟨_,xs,_,rfl,forms⟩ := InlineSpelling.normalize_iff.mp norm
  rw [InlineKey.token,String.toList_ofList,
    show ("802620".toList ++ xs).drop 6 = xs from rfl]
  have marked {body : String} (m : InlineSpelling.Marked s body)
      (sub : List.IsInfix (utf8 (String.ofList xs)) (utf8 body)) :
      List.IsInfix (utf8 (String.ofList xs)) (utf8 s) := by
    rcases m with rfl | rfl
    · exact sub
    · rw [PrivateRecord.utf8_append]
      exact sub.trans ⟨_,[],by rw [List.append_nil]⟩
  rcases forms with ⟨_,m⟩ | ⟨ys,_,_,m⟩
  · apply marked m
    rw [InlineKey.token,String.ofList_append,PrivateRecord.utf8_append]
    exact ⟨_,[],by rw [List.append_nil]⟩
  · apply marked m
    rw [InlineSpelling.pair,String.ofList_append,String.ofList_append,
      PrivateRecord.utf8_append,PrivateRecord.utf8_append]
    exact ⟨_,_,rfl⟩

theorem excludes_iff : NoSpelling k raw ↔
    ∀ word, Spelling k word → ¬ List.IsInfix word raw := by
  constructor
  · intro safe bytes spelling
    cases spelling with
    | payload ok => exact (safe _ _ ok).1
    | tagged ok => exact (safe _ _ ok).2
    | alias norm ok => exact fun hit => (safe _ _ ok).1 ((alias_digits norm).trans hit)
  · intro safe role token ok
    exact ⟨safe _ (.payload ok),safe _ (.tagged ok)⟩

theorem substream (safe : NoSpelling k view) (inside : List.IsInfix part view) :
    NoSpelling k part :=
  excludes_iff.mpr fun bytes form hit => excludes_iff.mp safe bytes form (hit.trans inside)

/-- A quoted value is decoded inside the complete scan. No decoder
    restart at an arbitrary substring is assumed. -/
theorem reading (safe : TextSafe k raw) (seen : Reading raw view) : NoSpelling k view := by
  cases seen with
  | literal => exact safe.1
  | decoded => exact safe.2
  | quoted inside encoded => exact substream safe.2 (OutputEscapes.quoted encoded _ inside)

theorem split {left right first last : Bytes} (safe : TextSafe k raw)
    (seen : Reading raw (left ++ right)) (form : Spelling k (first ++ last))
    (suffix : List.IsSuffix first left) : ¬ List.IsPrefix last right := by
  rintro ⟨post,rfl⟩
  obtain ⟨pre,rfl⟩ := suffix
  exact excludes_iff.mp (reading safe seen) _ form ⟨pre,post,by simp [List.append_assoc]⟩

variable {p : Population} {derive : Derive} {xs : List (Observation p)} {es : List (Event p)}
  {c : Codecs} {creds : Credentials} {idle : List Nat} {text : List String} {i : Nat}
  {fs : List File} {x : Capture} {sent : Auth} {curlOK fanoutOK : Bool} {out : List Bytes}

/-- General scanner, including file-backed accounts. A checked signing
    history discharges active coverage using the supplied input records.
    Idle signers and extra private strings still need enrollment. -/
theorem history (accepted : PrivateHistory.passed derive xs = true)
    (provided : InlineEnrollment.Provided derive creds xs)
    (extra : PrivateCoverage.ready (p := p) c creds [] idle text = true)
    (pass : ClientEcho.Projection.passed c creds fs = true)
    (use : Uses (xs.map event) i ∨ i ∈ idle) :
    TextSafe (p.secret i) (fs.map Prod.snd).flatten :=
  PrivateCoverage.signer_text
    ((InlineEnrollment.scan_iff provided accepted).mpr ⟨extra,pass⟩) use

def Outputs (k : Seed) (x : Capture) (out : List Bytes) : Prop :=
  TextSafe k ((files x).map Prod.snd).flatten ∧
  (∀ f ∈ files x, TextSafe k f.2) ∧ ∀ bs ∈ out, TextSafe k bs

theorem guarded (ok : InlineCurl.Guarded c es idle text raw)
    (use : Uses es i ∨ i ∈ idle) : TextSafe (p.secret i) raw := by
  have safe := (ok.keys i use).1
  exact PrivateRecordPrivacy.text_safe ⟨safe.1,safe.2.1⟩

/-- Direct consequence of the protected curl report, including headers
    even when they are not delivered separately. -/
theorem released (ok : InlineCurl.Protected c creds sent es idle text x out)
    (use : Uses es i ∨ i ∈ idle) : Outputs (p.secret i) x out :=
  ⟨guarded ok.combined.2 use,fun f hit => guarded (ok.captured f hit).2 use,
    fun bs hit => guarded (ok.released bs hit).2 use⟩

private theorem supplied (accepted : PrivateHistory.passed derive xs = true)
    (checked : InlineAccount.check derive creds xs = true) :
    InlineEnrollment.Provided derive creds xs := by
  rw [PrivateHistory.split_check,Bool.and_eq_true,PrivateHistory.stable_iff] at accepted
  exact ((InlineAccount.check_iff accepted.1).mp checked).2

/-- Discharge the coverage premise from the single-account check and the
    history verdict. The scanner uses the sent credential and curl codecs. -/
theorem checked (accepted : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive creds xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) creds [] idle text = true)
    (valid : CurlBinding.Valid sent) (scanValid : CurlBinding.Valid creds.login)
    (ok : release c creds (read creds.login (some (descriptor sent))) x curlOK fanoutOK = some out)
    (use : Uses (xs.map event) i ∨ i ∈ idle) :
    sent = creds.login ∧ Outputs (p.secret i) x out := by
  have complete : PrivateCoverage.Complete (codecs c) creds (xs.map event) idle text :=
    PrivateCoverage.ready_iff.mp
      ((InlineEnrollment.reduction (supplied accepted account) accepted).trans extra)
  have protectedOut := InlineCurl.released valid scanValid complete ok
  exact ⟨protectedOut.matched,released protectedOut use⟩

/-- A leak split across a scan boundary forces refusal, even on a
    failed curl and without any assumptions about its descriptor. -/
theorem withheld {observed : Option Bytes} {left right first last : Bytes}
    (accepted : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive creds xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) creds [] idle text = true)
    (use : Uses (xs.map event) i ∨ i ∈ idle)
    (scope : fs = files x ∨ ∃ f ∈ files x, fs = [f])
    (seen : Reading (fs.map Prod.snd).flatten (left ++ right))
    (form : Spelling (p.secret i) (first ++ last))
    (suffix : List.IsSuffix first left) (start : List.IsPrefix last right) :
    release c creds observed x curlOK fanoutOK = none := by
  cases h : release c creds observed x curlOK fanoutOK with
  | none => rfl
  | some result =>
    obtain ⟨_,whole,each,_⟩ := CurlRelease.released_iff.mp h
    have pass : ClientEcho.Projection.passed (codecs c) creds fs = true := by
      rcases scope with rfl | ⟨f,hit,rfl⟩
      · exact whole
      · exact each f hit
    exact (split (history accepted (supplied accepted account) extra pass use)
      seen form suffix start).elim

/-- In particular, a literal spelling split between two adjacent captures
    forces refusal even when neither file contains the entire spelling. -/
theorem adjacent {observed : Option Bytes} {pre post : List File} {f g : File}
    {first last : Bytes} (accepted : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive creds xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) creds [] idle text = true)
    (use : Uses (xs.map event) i ∨ i ∈ idle)
    (order : files x = pre ++ f :: g :: post)
    (form : Spelling (p.secret i) (first ++ last))
    (suffix : List.IsSuffix first f.2) (start : List.IsPrefix last g.2) :
    release c creds observed x curlOK fanoutOK = none := by
  apply withheld (left := (pre.map Prod.snd).flatten ++ f.2)
    (right := g.2 ++ (post.map Prod.snd).flatten)
    accepted account extra use (.inl rfl) _ form
  · obtain ⟨before,eq⟩ := suffix
    exact ⟨_,by rw [← eq,← List.append_assoc]⟩
  · obtain ⟨after,eq⟩ := start
    exact ⟨_,by rw [← eq,List.append_assoc]⟩
  · simp only [order,List.map_append,List.map_cons,List.flatten_append,
      List.flatten_cons,List.append_assoc]
    exact .literal

open ClientOutput (Encoders Public Secret)
open PublicKeyRole.Publication (publish)
open CurlBinding.Projection (auth saved base64)

/-- Extract only the seed checked for echoes. Normalization here does
    not check a public half against a private one. -/
def redacted (input : String) := (InlineKey.normalize input).bind (parse .secret)

variable {strip : String → String} {enc : Encoders} {pub : Public} {cfg : Secret}
  {origin line : String} {lines : List String}

theorem field (safe : PublicKeyRole.Safe strip s t) (key : redacted s = some k) :
    TextSafe k (utf8 t) := by
  obtain ⟨_,norm,parsed⟩ := Option.bind_eq_some_iff.mp key
  exact PrivateRecordPrivacy.text_safe (safe.inline_bytes norm parsed)

theorem metadata (ok : publish strip enc pub cfg .metadata = some lines)
    (key : redacted (strip cfg.configKey) = some k) :
    ∀ line ∈ lines, TextSafe k (utf8 line) := by
  obtain ⟨_,norm,parsed⟩ := Option.bind_eq_some_iff.mp key
  exact fun _ hit => PrivateRecordPrivacy.text_safe
    (PublicKeyRole.metadata_inline_bytes ok norm parsed _ hit)

theorem treasury {other : String}
    (ok : PublicKeyRole.Projection.treasury strip enc pub cfg other = some lines)
    (key : redacted (strip cfg.configKey) = some k ∨ redacted (strip other) = some k) :
    ∀ line ∈ lines, TextSafe k (utf8 line) := by
  obtain ⟨rfl,original,extra⟩ := PublicKeyRole.treasury_keys ok
  intro line hit
  obtain rfl := List.mem_singleton.mp hit
  exact key.elim (field original) (field extra)

/-- Protect both the original key and an effective override when the
    public key is rendered into another client configuration. -/
theorem rendered {override : Bool} {chosen key : String}
    (ok : PublicKeyRole.Projection.renderKey strip cfg override chosen = some key)
    (source : redacted (strip cfg.configKey) = some k ∨
      override = true ∧ redacted (strip cfg.overrideKey) = some k) :
    TextSafe k (utf8 key) := by
  obtain ⟨_,original,other⟩ := PublicKeyRole.rendered_keys ok
  exact source.elim (field original) fun h => field (other h.1) h.2

/-- The two configuration reads may use different aliases for an active
    signer. Agreement is on the decoded private bytes. The published
    origin is guarded, while the authorization directive is sent upstream. -/
theorem published (accepted : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive creds xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) creds [] idle text = true)
    (source : publish strip { enc with base64 := base64 } pub cfg .curl = some [origin,line])
    (same : redacted (strip cfg.configKey) = creds.privateKey.bind redacted)
    (valid : CurlBinding.Valid (auth pub cfg)) (scanValid : CurlBinding.Valid creds.login)
    (ok : release c creds (read creds.login (some (utf8 (saved line) ++ [10])))
      x curlOK fanoutOK = some out)
    (use : Uses (xs.map event) i) :
    origin = pub.inputs.field "origin" ∧ TextSafe (p.secret i) (utf8 origin) ∧
      auth pub cfg = creds.login ∧ Outputs (p.secret i) x out := by
  obtain ⟨name,safe,sent⟩ := CurlBinding.published source
  obtain ⟨_,configured,native⟩ := Option.bind_eq_some_iff.mp (InlineAccount.used account use)
  obtain ⟨norm,parsed⟩ := InlineAdmission.redacted native
  have key : redacted (strip cfg.configKey) = some (p.secret i) := by
    rw [same,configured,Option.bind_some,redacted,norm,Option.bind_some,parsed]
  rw [sent] at ok
  exact ⟨name,field safe key,checked accepted account extra valid scanValid ok (.inl use)⟩

end SoraSwap.SignerSpelling
