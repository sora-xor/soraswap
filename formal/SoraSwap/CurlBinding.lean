/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientEcho
import SoraSwap.PublicKeyRole
import SoraSwap.SignatureEncoding

/-!
Bind an inspected curl directive to a later credential scan. The two
config reads are independent. The protected pipe is assumed to contain
the saved directive followed by LF, with a lone LF in the anonymous case.
A successful buffered read returns all bytes up to the requested size
or EOF. The result concerns the staged bytes that passed the scan.
-/
namespace SoraSwap.CurlBinding
open Privacy (Bytes)
open ResponseTokens
open ClientEcho (Credentials utf8)
open ClientOutput (Public Secret Encoders)

namespace Projection

def base64 (s : String) := SignatureEncoding.encode (utf8 s)

def auth (p : Public) (s : Secret) : Auth :=
  if p.inputs.authPresent then some (s.login, s.password) else none

def saved (line : String) := if line = "-" then "" else line

def directive : Auth → String
  | none => ""
  | some (login, password) =>
    "header = \"Authorization: Basic " ++ base64 (login ++ ":" ++ password) ++ "\""

def descriptor (a : Auth) := utf8 (directive a) ++ [10]

def read (a : Auth) (fd : Option Bytes) :=
  fd.map (List.take ((descriptor a).length + 1))

def matched (fd : Option Bytes) (a : Auth) := fd == some (descriptor a)

def checked (c : Codecs) (k : Credentials) (fd : Option Bytes) (files : List (Bool × Bytes)) :=
  matched fd k.login && ClientEcho.Projection.passed { c with base64 := base64 } k files

end Projection

open Projection

/-- The first colon is the only delimiter. Further colons in the password
    are allowed. These are the credential checks needed from validation. -/
def Valid : Auth → Prop
  | none => True
  | some (login, password) => login ≠ "" ∧ password ≠ "" ∧ ':' ∉ login.toList

variable {c : Codecs} {k : Credentials} {files : List (Bool × Bytes)}
  {a b : Auth} {fd : Option Bytes}

private theorem utf8_injective {x y : String} (same : utf8 x = utf8 y) : x = y := by
  have recover (s : String) : String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s := by
    simp [utf8, String.fromUTF8?]
    exact s.isValidUTF8
  exact Option.some.inj (by rw [← recover x, same, recover])

theorem base64_injective {x y : String} (same : base64 x = base64 y) : x = y :=
  utf8_injective (SignatureEncoding.encode_injective same)

private def payloadChar (ch : Char) :=
  decide (33 ≤ ch.toNat ∧ ch.toNat ≤ 126 ∧ ch ≠ '"' ∧ ch ≠ '\\')

private theorem payload_digit (n : Nat) : payloadChar (SignatureEncoding.digit n) = true := by
  by_cases h : n < 64
  · have table : ∀ j : Fin 64, payloadChar (SignatureEncoding.digit j.val) = true := by decide
    exact table ⟨n, h⟩
  · rw [show SignatureEncoding.digit n = '/' from by
      unfold SignatureEncoding.digit
      repeat' first | rfl | omega | split]
    decide

/-- Arbitrary Unicode credentials become a single curl argument with no
    quotes, escapes, whitespace or line breaks in its Base64 payload. -/
theorem base64_ascii (s : String) : ∀ ch ∈ (base64 s).toList,
    33 ≤ ch.toNat ∧ ch.toNat ≤ 126 ∧ ch ≠ '"' ∧ ch ≠ '\\' := by
  have chars (xs : Bytes) : (SignatureEncoding.emit xs).all payloadChar = true := by
    have pad : payloadChar '=' = true := by decide
    induction xs using SignatureEncoding.emit.induct <;>
      simp [SignatureEncoding.emit, payload_digit, *]
  intro ch mem
  rw [base64, SignatureEncoding.encode, String.toList_ofList] at mem
  exact of_decide_eq_true (List.all_eq_true.mp (chars _) ch mem)

theorem directive_ascii (a : Auth) : ∀ ch ∈ (directive a).toList,
    32 ≤ ch.toNat ∧ ch.toNat ≤ 126 := by
  match a with
  | none => exact fun _ h => False.elim (List.not_mem_nil h)
  | some (login, password) =>
    intro ch mem
    simp only [directive, String.toList_append, List.mem_append] at mem
    rcases mem with (start | payload) | finish
    · have h : ∀ c ∈ "header = \"Authorization: Basic ".toList,
          32 ≤ c.toNat ∧ c.toNat ≤ 126 := by decide
      exact h ch start
    · obtain ⟨lo, hi, _⟩ := base64_ascii _ ch payload
      exact ⟨by omega, hi⟩
    · have h : ∀ c ∈ "\"".toList, 32 ≤ c.toNat ∧ c.toNat ≤ 126 := by decide
      exact h ch finish

private theorem separate {as bs : List Char} (u v : List Char)
    (ha : ':' ∉ as) (hb : ':' ∉ bs)
    (same : as ++ ':' :: u = bs ++ ':' :: v) : as = bs ∧ u = v := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons _ _ => exact False.elim (hb (List.mem_cons.mpr (.inl (List.cons.inj same).1)))
  | cons x xs ih =>
    cases bs with
    | nil => exact False.elim (ha (List.mem_cons.mpr (.inl (List.cons.inj same).1.symm)))
    | cons y ys =>
      obtain ⟨h, tail⟩ := List.cons.inj same
      obtain ⟨rfl, rfl⟩ := ih (fun t => ha (List.mem_cons_of_mem _ t))
        (fun t => hb (List.mem_cons_of_mem _ t)) tail
      exact ⟨by rw [h], rfl⟩

theorem directive_injective (va : Valid a) (vb : Valid b)
    (same : directive a = directive b) : a = b := by
  match a, b with
  | none, none => rfl
  | none, some (_, _) | some (_, _), none =>
    simp [directive, String.append_eq_empty_iff, eq_comm (a := "")] at same
  | some (x,u), some (y,v) =>
    have text := congrArg String.toList same
    simp only [directive, String.toList_append] at text
    have joined := base64_injective (String.toList_inj.mp
      (List.append_cancel_left (List.append_cancel_right text)))
    have sep := congrArg String.toList joined
    simp only [String.toList_append, show ":".toList = [':'] from rfl, List.append_assoc,
      List.singleton_append] at sep
    obtain ⟨first,last⟩ := separate _ _ va.2.2 vb.2.2 sep
    rw [String.toList_inj.mp first, String.toList_inj.mp last]

theorem descriptor_injective (va : Valid a) (vb : Valid b)
    (same : descriptor a = descriptor b) : a = b :=
  directive_injective va vb (utf8_injective (List.append_cancel_right same))

/-- Even a descriptor with the exact expected prefix and extra trailing
    data fails. This also handles empty input and a missing descriptor. -/
theorem matched_read (a : Auth) (fd : Option Bytes) :
    matched (read a fd) a = matched fd a := by
  apply Bool.eq_iff_iff.mpr
  simp only [matched, Projection.read, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨bytes, rfl, same⟩
    have size := congrArg List.length same
    rw [List.length_take] at size
    rw [List.take_of_length_le (by omega)] at same
    rw [same]
  · rintro rfl
    exact ⟨_, rfl, List.take_of_length_le (by omega)⟩

theorem checked_read (c : Codecs) (k : Credentials) (fd : Option Bytes)
    (files : List (Bool × Bytes)) :
    checked c k (read k.login fd) files = checked c k fd files := by
  rw [checked, matched_read, checked]

theorem checked_descriptor :
    checked c k (read k.login fd) files = true ↔
      fd = some (descriptor k.login) ∧
        ClientEcho.Projection.passed { c with base64 := base64 } k files = true := by
  rw [checked_read, checked, Bool.and_eq_true, matched, beq_iff_eq]

theorem checked_iff (sent : Auth) (valid : Valid sent) (scan : Valid k.login) :
    checked c k (some (descriptor sent)) files = true ↔
      sent = k.login ∧ ClientEcho.Projection.passed { c with base64 := base64 } k files = true := by
  simp only [checked, matched, Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
  exact and_congr_left fun _ => ⟨descriptor_injective valid scan, congrArg descriptor⟩

/-- The complete byte stream, each staged file, and the one-pass decoded
    stream exclude the token. This includes the content of any quoted
    field with a supported JSON spelling, even across file boundaries. -/
def Guarded (files : List (Bool × Bytes)) (token : String) :=
  let raw := (files.map Prod.snd).flatten
  ¬ List.IsInfix (utf8 token) raw ∧
  ¬ List.IsInfix (utf8 token) (OutputEscapes.decode raw) ∧
  (∀ f ∈ files, ¬ List.IsInfix (utf8 token) f.2) ∧
  ∀ wire plain, List.IsInfix (34 :: wire) raw → OutputEscapes.Encoded wire plain →
    ¬ List.IsInfix (utf8 token) plain

/-- The password, joined credential, Base64 payload and Basic header
    value used by the original request, plus nonempty expansion forms. -/
def Protected (c : Codecs) (sent : Auth) (files : List (Bool × Bytes)) :=
  let enc := { c with base64 := base64 }
  (∀ f ∈ files, f.1 = true) ∧
  (files.map Prod.snd).flatten.length ≤ ClientEcho.Projection.maximum ∧
  ∀ seed ∈ basicSeeds enc sent, Guarded files seed ∧
    ∀ token ∈ forms enc seed, token ≠ "" → Guarded files token

private theorem guarded {token : String} (pass : ClientEcho.Projection.passed c k files = true)
    (covered : ClientEcho.Covered c k token) : Guarded files token := by
  obtain ⟨raw, decoded⟩ := ((ClientEcho.passed_iff files).mp pass).2.2.1 token covered
  exact ⟨raw, decoded, fun f mem => ((ClientEcho.curl_scan pass).2 f mem).2 token covered,
    fun _ _ occurs encodes => ClientEcho.quoted_scan pass occurs encodes covered⟩

private theorem basic_nonempty (valid : Valid a) {token : String}
    (mem : token ∈ basicSeeds { c with base64 := base64 } a) : token ≠ "" := by
  match a with
  | none => contradiction
  | some (login, password) =>
    have joined : login ++ ":" ++ password ≠ "" := by
      simp [String.append_eq_empty_iff]
    have encoded : base64 (login ++ ":" ++ password) ≠ "" :=
      fun empty => joined (base64_injective (y := "") empty)
    simp [basicSeeds] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact valid.2.1
    · exact joined
    · exact encoded
    · simp [String.append_eq_empty_iff]

theorem sent_checked {sent : Auth} (valid : Valid sent) (scan : Valid k.login)
    (ok : checked c k (some (descriptor sent)) files = true) :
    sent = k.login ∧ Protected c sent files := by
  obtain ⟨same, pass⟩ := (checked_iff sent valid scan).mp ok
  obtain ⟨all, bound, _⟩ := (ClientEcho.passed_iff files).mp pass
  refine ⟨same, all, bound, ?_⟩
  intro seed mem
  have selected : ClientEcho.Seed { c with base64 := base64 } k seed := by
    apply ClientEcho.seeds_iff.mp
    rw [same] at mem
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  refine ⟨guarded pass ⟨basic_nonempty valid mem, seed, selected, .inl rfl⟩, ?_⟩
  intro token form nonempty
  apply guarded pass
  exact ⟨nonempty, seed, selected, by simpa [forms] using form⟩

/-- A successful check for a Basic request guards all four original
    strings. Decoding the request's Base64 recovers the joined UTF-8 bytes. -/
theorem basic_checked {login password : String}
    (valid : Valid (some (login, password))) (scan : Valid k.login)
    (ok : checked c k (read k.login (some (descriptor (some (login, password))))) files = true) :
    let joined := login ++ ":" ++ password
    let payload := base64 joined
    k.login = some (login, password) ∧ SignatureEncoding.decode payload = some (utf8 joined) ∧
      Guarded files password ∧ Guarded files joined ∧ Guarded files payload ∧
      Guarded files ("Basic " ++ payload) := by
  rw [checked_read] at ok
  obtain ⟨same, _, _, all⟩ := sent_checked valid scan ok
  refine ⟨same.symm, SignatureEncoding.round_trip _, ?_, ?_, ?_, ?_⟩
  all_goals exact (all _ (by simp [basicSeeds])).1

variable {strip : String → String} {e : Encoders} {p : Public} {s : Secret}
  {origin line : String}

private theorem header_not_sentinel (payload : String) :
    "header = \"Authorization: Basic " ++ payload ++ "\"" ≠ "-" := by
  intro same
  have size := congrArg String.length same
  simp only [String.length_append] at size
  change 31 + payload.length + 1 = 1 at size
  omega

/-- Relate the shell's treatment of the anonymous sentinel to the two
    outputs of the guarded inspect operation. -/
theorem published
    (pub : PublicKeyRole.Publication.publish strip { e with base64 := base64 } p s .curl =
      some [origin, line]) :
    origin = p.inputs.field "origin" ∧ PublicKeyRole.Safe strip (strip s.configKey) origin ∧
      saved line = directive (auth p s) := by
  unfold PublicKeyRole.Publication.publish at pub
  dsimp only at pub
  split at pub
  · rename_i guard
    cases h : p.inputs.authPresent <;>
      simp [ClientOutput.lines, ClientOutput.stdout, ClientOutput.value, h] at pub <;>
      obtain ⟨rfl, rfl⟩ := pub <;>
      exact ⟨rfl, (PublicKeyRole.allowed_iff ..).mp guard,
        by simp [saved, auth, h, directive, header_not_sentinel]⟩
  · contradiction

/-- No equality of the two config reads is assumed. The successful scan
    recovers exactly the inspected Basic credentials, or proves that both
    reads were anonymous. The captured line must be the one used for curl. -/
theorem published_checked
    (pub : PublicKeyRole.Publication.publish strip { e with base64 := base64 } p s .curl =
      some [origin, line])
    (valid : Valid (auth p s)) (scan : Valid k.login)
    (ok : checked c k (read k.login (some (utf8 (saved line) ++ [10]))) files = true) :
    origin = p.inputs.field "origin" ∧ PublicKeyRole.Safe strip (strip s.configKey) origin ∧
      saved line = directive (auth p s) ∧ auth p s = k.login ∧ Protected c (auth p s) files := by
  obtain ⟨same, safe, captured⟩ := published pub
  rw [checked_read, captured] at ok
  exact ⟨same, safe, captured, sent_checked valid scan ok⟩

end SoraSwap.CurlBinding
