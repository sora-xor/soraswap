/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateAdmission
import SoraSwap.ClientEcho
import SoraSwap.PublicKeyRole

/-!
Relate accepted key files to byte streams already checked by the CLI and
the public-field policy. A copy can straddle separate reads. A second
view is the result of one escape decoding of the complete stream.
-/
namespace SoraSwap.PrivateRecordPrivacy

open SigningBoundary (Seed)
open SigningFiles (Bytes)
open PrivateRecord (wire payload utf8 text)
open PrivateAdmission (read inspect bare Error)
open SigningKeys.Projection (parse)
open ClientOutput (Public Secret Encoders)
open PublicKeyRole.Projection (release candidate Sink)
open PublicKeyRole.Publication (publish)

def Excludes (k : Seed) (stream : Bytes) : Prop :=
  ∀ record, read record = some k → ¬ List.IsInfix record stream

def Both (k : Seed) (stream : Bytes) : Prop :=
  Excludes k stream ∧ Excludes k (OutputEscapes.decode stream)

variable {k : Seed} {stream raw : Bytes} {token : String}

theorem contains (ok : read raw = some k) : List.IsInfix (payload k) raw := by
  obtain ⟨_,lf,rfl⟩ := PrivateAdmission.read_iff.mp ok
  exact ⟨[56,48,50,54,50,48],if lf then [10] else [],rfl⟩

theorem excluded (safe : SeedEcho.Safe k stream) : Excludes k stream := by
  intro record ok inside
  exact safe.hex (PrivateRecord.spelling k.val).2 ((contains ok).trans inside)

theorem both (safe : SeedEcho.Safe k stream ∧ SeedEcho.Safe k (OutputEscapes.decode stream)) :
    Both k stream :=
  ⟨excluded safe.1,excluded safe.2⟩

theorem substream (safe : Excludes k stream) (part : List.IsInfix raw stream) : Excludes k raw :=
  fun record ok found => safe record ok (found.trans part)

variable {files : List (Bool × Bytes)} {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}

theorem staged (pass : ClientEcho.Projection.passed codecs creds files = true)
    (source : ClientEcho.Seed codecs creds token) (parsed : parse .secret token = some k) :
    Both k (files.map Prod.snd).flatten :=
  both (ClientEcho.signing_seed pass source parsed)

theorem quoted (pass : ClientEcho.Projection.passed codecs creds files = true)
    (source : ClientEcho.Seed codecs creds token) (parsed : parse .secret token = some k)
    (appears : List.IsInfix (34 :: raw) (files.map Prod.snd).flatten)
    (encoded : OutputEscapes.Encoded raw stream) :
    Excludes k stream :=
  excluded (ClientEcho.quoted_seed pass source parsed appears encoded)

variable {strip : String → String} {enc : Encoders} {p : Public} {s : Secret}
    {dest : Sink} {out : List String}

theorem public_field (ok : release strip enc p s dest = some out)
    (parsed : parse .secret (strip s.configKey) = some k) :
    Both k (utf8 (candidate p dest)) :=
  both ((PublicKeyRole.published ok).1.2.2.2.2 k parsed)

theorem metadata (ok : publish strip enc p s .metadata = some out)
    (parsed : parse .secret (strip s.configKey) = some k) :
    ∀ line ∈ out, Both k (utf8 line) :=
  fun line hit => both (PublicKeyRole.metadata_seed_bytes ok parsed line hit)

/-- Connect the character parser to the byte scanner. Check ASCII only after
    the character has been accepted as a hex digit. -/
private theorem digit_byte {c : Char} {n : Nat} (ok : AccessLog.Projection.hex c = some n) :
    ∃ b, utf8 (String.ofList [c]) = [b] ∧ OutputEscapes.digit b = some n := by
  have small : c.toNat < 103 := by
    unfold AccessLog.Projection.hex at ok
    split at ok
    · rename_i h
      have hi : c.toNat ≤ 57 := h.2
      omega
    split at ok
    · rename_i h
      have hi : c.toNat ≤ 70 := h.2
      omega
    split at ok
    · rename_i h
      have hi : c.toNat ≤ 102 := h.2
      omega
    contradiction
  have ascii : ∀ i : Fin 103,
      utf8 (String.ofList [Char.ofNat i.val]) = [i.val.toUInt8] ∧
      OutputEscapes.digit i.val.toUInt8 = AccessLog.Projection.hex (Char.ofNat i.val) := by
    decide +kernel
  have tab : utf8 (String.ofList [c]) = [c.toNat.toUInt8] ∧
      OutputEscapes.digit c.toNat.toUInt8 = AccessLog.Projection.hex c := by
    simpa only [Char.ofNat_toNat] using ascii ⟨c.toNat,small⟩
  exact ⟨_,tab.1,tab.2.trans ok⟩

/-- All successful hex parses, including independently mixed case. -/
theorem decoded_hex {digits : List Char} {bytes : Bytes}
    (ok : SigningKeys.Projection.decode digits = some bytes) :
    SeedEcho.Hex (utf8 (String.ofList digits)) bytes := by
  induction digits using SigningKeys.Projection.decode.induct generalizing bytes with
  | case1 =>
    simp [SigningKeys.Projection.decode] at ok
    subst bytes
    exact .nil
  | case2 => simp [SigningKeys.Projection.decode] at ok
  | case3 a b rest ih =>
    cases first : AccessLog.Projection.hex a <;> cases second : AccessLog.Projection.hex b <;>
      cases tail : SigningKeys.Projection.decode rest <;>
        simp [SigningKeys.Projection.decode,first,second,tail] at ok
    subst bytes
    obtain ⟨_,left,hi⟩ := digit_byte first
    obtain ⟨_,right,lo⟩ := digit_byte second
    rw [show a :: b :: rest = [a] ++ [b] ++ rest from rfl,
      String.ofList_append,String.ofList_append,PrivateRecord.utf8_append,
      PrivateRecord.utf8_append,left,right]
    simpa using SeedEcho.Hex.pair hi lo (ih tail)

/-- Exclude the bare payload and the whole string for either accepted tag.
    The verification role here means a public field containing the same
    32 secret bytes. A genuine derived public key is a different value. -/
def NoSpelling (k : Seed) (stream : Bytes) : Prop :=
  ∀ role s, parse role s = some k →
    ¬ List.IsInfix (utf8 (String.ofList (s.toList.drop 6))) stream ∧
    ¬ List.IsInfix (utf8 s) stream

theorem no_spelling (safe : SeedEcho.Safe k stream) : NoSpelling k stream := by
  intro role s ok
  have digits := ((SigningKeys.parse_iff role s k).mp ok).2.2
  have absent := safe.hex (decoded_hex digits)
  refine ⟨absent,fun found => absent (List.IsInfix.trans ?_ found)⟩
  refine ⟨utf8 (String.ofList (s.toList.take 6)),[],?_⟩
  simp only [List.append_nil,← PrivateRecord.utf8_append,← String.ofList_append,
    List.take_append_drop,String.ofList_toList]

def TextSafe (k : Seed) (stream : Bytes) : Prop :=
  NoSpelling k stream ∧ NoSpelling k (OutputEscapes.decode stream)

theorem text_safe (safe : SeedEcho.Safe k stream ∧ SeedEcho.Safe k (OutputEscapes.decode stream)) :
    TextSafe k stream :=
  ⟨no_spelling safe.1,no_spelling safe.2⟩

theorem staged_text (pass : ClientEcho.Projection.passed codecs creds files = true)
    (source : ClientEcho.Seed codecs creds token) (parsed : parse .secret token = some k) :
    TextSafe k (files.map Prod.snd).flatten :=
  text_safe (ClientEcho.signing_seed pass source parsed)

theorem quoted_text (pass : ClientEcho.Projection.passed codecs creds files = true)
    (source : ClientEcho.Seed codecs creds token) (parsed : parse .secret token = some k)
    (appears : List.IsInfix (34 :: raw) (files.map Prod.snd).flatten)
    (encoded : OutputEscapes.Encoded raw stream) :
    NoSpelling k stream :=
  no_spelling (ClientEcho.quoted_seed pass source parsed appears encoded)

theorem field_text (ok : release strip enc p s dest = some out)
    (parsed : parse .secret (strip s.configKey) = some k) :
    TextSafe k (utf8 (candidate p dest)) :=
  text_safe ((PublicKeyRole.published ok).1.2.2.2.2 k parsed)

theorem metadata_text (ok : publish strip enc p s .metadata = some out)
    (parsed : parse .secret (strip s.configKey) = some k) :
    ∀ line ∈ out, TextSafe k (utf8 line) :=
  fun line hit => text_safe (PublicKeyRole.metadata_seed_bytes ok parsed line hit)

/-- The local parser observer sees only acceptance or a failure class.
    This excludes filesystem paths, host errors, timing and other logs. -/
def diagnostic (raw : Bytes) : Option Error :=
  match inspect bare raw with
  | .ok _ => none
  | .error reason => some reason

theorem success : diagnostic raw = none ↔ ∃ key, read raw = some key := by
  unfold diagnostic PrivateAdmission.read
  cases inspect bare raw <;> simp [Except.toOption]

theorem same_success {j : Seed} (left : read raw = some k) (right : read stream = some j) :
    diagnostic raw = diagnostic stream :=
  (success.mpr ⟨k,left⟩).trans (success.mpr ⟨j,right⟩).symm

theorem key_error_iff {s : String} (bounded : raw.length ≤ PrivateAdmission.maximum)
    (decoded : PrivateRecord.chars raw = some s)
    (line : (PrivateAdmission.trim s).toList ≠ [] ∧
      '\n' ∉ (PrivateAdmission.trim s).toList ∧ '\r' ∉ (PrivateAdmission.trim s).toList) :
    diagnostic raw = some .key ↔
      ¬ ∃ seed, PrivateRecord.Nonzero seed ∧ PrivateAdmission.trim s = text seed := by
  have notLarge : ¬ raw.length > PrivateAdmission.maximum := Nat.not_lt.mpr bounded
  have no : (¬ ∃ seed, PrivateRecord.Nonzero seed ∧ PrivateAdmission.trim s = text seed) ↔
      PrivateAdmission.normalized bare (PrivateAdmission.trim s) = none := by
    simp only [← PrivateAdmission.normalized_iff PrivateAdmission.canonical]
    cases PrivateAdmission.normalized bare (PrivateAdmission.trim s) <;> simp
  rw [no]
  simp only [diagnostic,inspect,notLarge,decoded,line.1,line.2.1,line.2.2,
    false_or,↓reduceIte]
  cases PrivateAdmission.normalized bare (PrivateAdmission.trim s) <;> simp

end SoraSwap.PrivateRecordPrivacy
