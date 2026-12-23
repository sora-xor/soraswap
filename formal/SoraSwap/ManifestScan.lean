/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestKey
import SoraSwap.SignerSpelling

/-!
The publisher scans the key file as a one-line token. It need not trust
a second TOML read to recover the seed used by the manifest signer.
-/
namespace SoraSwap.ManifestScan

open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CredentialBinding (Derive)
open PrivateRecord (text chars)
open PrivateRecordPrivacy (TextSafe NoSpelling)
open AccessLog.Projection (space)
open ClientEcho.Projection (signerKey passed)
open CurlRelease (Reading)
open KeyContinuity (content)
open ManifestKey (read strip)

variable {k : Seed} {derive : Derive} {raw view : Bytes} {s token : String}
  {c : ResponseTokens.Codecs} {creds : ClientEcho.Credentials} {files : List (Bool × Bytes)}

theorem append_spaces (s : String) (xs : List Char) (all : ∀ ch ∈ xs, space ch = true) :
    signerKey (s ++ String.ofList xs) = signerKey s := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    have ok : space a = true := all _ (by simp)
    rw [show a :: xs = [a] ++ xs from rfl,String.ofList_append,← String.append_assoc,
      ih _ (fun ch h => all ch (List.mem_cons_of_mem _ h))]
    unfold signerKey DecodedReply.trim
    rw [String.toList_append,String.toList_ofList,List.dropWhile_append]
    cases h : s.toList.dropWhile space <;> simp [List.dropWhile,ok]

theorem line_end {xs : List Char} (ok : PrivateToken.ending xs = true) :
    ∀ ch ∈ xs, space ch = true := by
  cases xs with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil =>
      simp [PrivateToken.ending,PrivateToken.content] at ok
      simp [space]
      omega
    | cons b tail =>
      by_cases cr : a = '\r' <;> by_cases lf : b = '\n' <;> cases tail <;>
        simp_all [PrivateToken.ending] <;> decide

theorem line (decoded : chars raw = some s) (ok : PrivateToken.token raw = some token) :
    signerKey s = token := by
  simp only [PrivateToken.token,decoded,Option.bind_eq_bind,Option.bind_some] at ok
  split at ok
  · contradiction
  split at ok
  · rename_i good
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    cases ok
    let xs := s.toList.takeWhile PrivateToken.content
    have parts : xs ++ s.toList.drop xs.length = s.toList := by
      have h : s.toList = xs ++ s.toList.dropWhile PrivateToken.content :=
        List.takeWhile_append_dropWhile.symm
      rw [congrArg (List.drop xs.length) h,List.drop_left,← h]
    have eq := append_spaces (String.ofList xs) _ (line_end good.1.1)
    rw [← String.ofList_append,parts,String.ofList_toList] at eq
    exact eq.trans good.2
  · contradiction

theorem token_exact (load : read derive raw = some k) :
    PrivateToken.token raw = some token →
    InlineKey.normalize token = some (text k) ∧ SigningKeys.Projection.parse .secret (text k) = some k := by
  intro supplied
  obtain ⟨t,decoded,nz,spelling⟩ := ManifestKey.parsed.mp load
  rw [← line decoded supplied,ManifestKey.same_trim spelling]
  exact InlineAdmission.redacted (InlineAdmission.read_iff.mpr ⟨nz,spelling⟩)

theorem exported (load : read derive (content s) = some k)
    (supplied : PrivateToken.token (content s) = some token)
    (browser : SigningKeys.Projection.parse .secret (signerKey s) = some k) :
    token = text k := by
  have eq := line (s := s ++ "\n") (PrivateRecord.chars_iff.mpr rfl) supplied
  rw [show signerKey (s ++ "\n") = signerKey s from ManifestKey.append_lf space (by decide) s] at eq
  rw [eq] at browser
  exact Option.some.inj ((InlineKey.direct browser).symm.trans (token_exact load supplied).1)

theorem covered (load : read derive raw = some k)
    (supplied : PrivateToken.token raw = some token) (member : token ∈ creds.files)
    (scan : passed c creds files = true) :
    let output := (files.map Prod.snd).flatten
    TextSafe k output ∧ SeedEcho.Safe k output ∧ SeedEcho.Safe k (OutputEscapes.decode output) := by
  obtain ⟨norm,parsed⟩ := token_exact load supplied
  have mem : token ∈ ClientEcho.Projection.original c creds := List.mem_append_right _ member
  have safe := ClientEcho.signing_seed scan (.normalized mem norm) parsed
  exact ⟨PrivateRecordPrivacy.text_safe safe,safe⟩

theorem views (load : read derive raw = some k)
    (supplied : PrivateToken.token raw = some token) (member : token ∈ creds.files)
    (scan : passed c creds files = true) (seen : Reading (files.map Prod.snd).flatten view) :
    NoSpelling k view := by
  exact SignerSpelling.reading (covered load supplied member scan).1 seen

end SoraSwap.ManifestScan
