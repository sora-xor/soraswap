/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineAdmission
import SoraSwap.PrivateCoverage

/-!
From the bytes of a chosen inline credential to the CLI's two output
views and the public client fields. For native spellings all representations
of the same seed are protected, even when only one was selected.
-/
namespace SoraSwap.InlinePrivacy

open InlineAdmission (read Spelling)
open PrivateRecord (text payload utf8)
open PrivateCoverage (Protected includes)
open ClientEcho (Credentials)
open ClientEcho.Projection (original passed signerKey)
open CredentialBinding (Derive)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)

variable {k : Seed} {derive : Derive} {s t : String} {stream : Bytes}
  {c : Codecs} {creds : Credentials} {files : List (Bool × Bytes)}

theorem contains (form : Spelling derive s k) : List.IsInfix (payload k) (utf8 s) := by
  have one : List.IsInfix (payload k) (utf8 (text k)) := by
    rw [PrivateRecord.literal]
    exact ⟨_,[],by rw [List.append_nil]⟩
  have two : List.IsInfix (payload k) (utf8 (InlineAdmission.joined derive k)) := by
    rw [InlineAdmission.joined,InlineSpelling.pair,String.ofList_append,
      String.ofList_append,PrivateRecord.utf8_append,PrivateRecord.utf8_append,
      InlineAdmission.half,(PrivateRecord.spelling k.val).1]
    exact ⟨_,_,rfl⟩
  rcases form with (rfl | rfl) | (rfl | rfl)
  · exact one
  · rw [PrivateRecord.utf8_append]
    exact one.trans ⟨_,[],by rw [List.append_nil]⟩
  · exact two
  · rw [PrivateRecord.utf8_append]
    exact two.trans ⟨_,[],by rw [List.append_nil]⟩

def Excluded (k : Seed) (bs : Bytes) : Prop :=
  ∀ derive s, Spelling derive s k → ¬ List.IsInfix (utf8 s) bs

def Shielded (k : Seed) (bs : Bytes) : Prop :=
  Protected k bs ∧ Excluded k bs ∧ Excluded k (OutputEscapes.decode bs)

theorem excluded (safe : SeedEcho.Safe k stream) : Excluded k stream :=
  fun _ _ form hit => safe.hex (PrivateRecord.spelling k.val).2 ((contains form).trans hit)

theorem protected_iff : Shielded k stream ↔ Protected k stream :=
  ⟨And.left,fun ok => ⟨ok,excluded ok.1,excluded ok.2.1⟩⟩

theorem guarded (safe : SeedEcho.Safe k stream ∧ SeedEcho.Safe k (OutputEscapes.decode stream)) :
    Shielded k stream :=
  protected_iff.mpr ⟨safe.1,safe.2,PrivateRecordPrivacy.both safe⟩

theorem enrolled (source : s ∈ original c creds) (native : read derive s = some k) :
    includes c creds k = true := by
  obtain ⟨projection,parsed⟩ := InlineAdmission.redacted native
  exact PrivateCoverage.includes_iff.mpr ⟨_,.normalized source projection,parsed⟩

theorem configured (account : creds.privateKey = some s) (native : read derive s = some k) :
    includes c creds k = true := by
  have nonempty : s ≠ "" := by
    intro empty
    subst s
    have h := (InlineAdmission.redacted native).1
    contradiction
  exact enrolled (by simp [original,account,nonempty]) native

theorem trimmed (account : creds.privateKey = some s) (native : read derive (signerKey s) = some k) :
    includes c creds k = true := by
  have pick := (InlineAdmission.redacted native).1
  exact enrolled (by simp [original,account,pick]) native

theorem file (source : s ∈ creds.files) (native : read derive s = some k) :
    includes c creds k = true :=
  enrolled (by simp [original,source]) native

theorem inspected (active : includes c creds k = true) (ok : passed c creds files = true) :
    Shielded k (files.map Prod.snd).flatten := by
  obtain ⟨_,selected,parse⟩ := PrivateCoverage.includes_iff.mp active
  exact guarded (ClientEcho.signing_seed ok selected parse)

theorem quoted (active : includes c creds k = true) (ok : passed c creds files = true)
    {wire : Bytes} (inside : List.IsInfix (34 :: wire) (files.map Prod.snd).flatten)
    (encodes : OutputEscapes.Encoded wire stream) :
    Excluded k stream := by
  obtain ⟨_,selected,parse⟩ := PrivateCoverage.includes_iff.mp active
  exact excluded (ClientEcho.quoted_seed ok selected parse inside encodes)

open ClientOutput (Public Secret Encoders)
open PublicKeyRole.Projection (release Sink candidate treasury)
open PublicKeyRole.Publication (publish)

variable {strip : String → String} {enc : Encoders} {p : Public} {secret : Secret}
    {dest : Sink} {out : List String}

theorem field (ok : release strip enc p secret dest = some out)
    (native : read derive (strip secret.configKey) = some k) :
    Shielded k (utf8 (candidate p dest)) := by
  obtain ⟨norm,parse⟩ := InlineAdmission.redacted native
  exact guarded ((PublicKeyRole.published ok).1.inline_bytes norm parse)

theorem metadata (ok : publish strip enc p secret .metadata = some out)
    (native : read derive (strip secret.configKey) = some k) :
    ∀ line ∈ out, Shielded k (utf8 line) := by
  obtain ⟨norm,parse⟩ := InlineAdmission.redacted native
  exact fun _ hit => guarded (PublicKeyRole.metadata_inline_bytes ok norm parse _ hit)

theorem treasury_lines (ok : treasury strip enc p secret t = some out)
    (native : read derive (strip secret.configKey) = some k ∨ read derive (strip t) = some k) :
    ∀ line ∈ out, Shielded k (utf8 line) := by
  rcases native with left | right
  · obtain ⟨norm,parse⟩ := InlineAdmission.redacted left
    exact fun _ hit => guarded (PublicKeyRole.treasury_inline_bytes ok (.inl norm) parse _ hit)
  · obtain ⟨norm,parse⟩ := InlineAdmission.redacted right
    exact fun _ hit => guarded (PublicKeyRole.treasury_inline_bytes ok (.inr norm) parse _ hit)

end SoraSwap.InlinePrivacy
