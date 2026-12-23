/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateRecordPrivacy

/-!
When the same bytes are supplied to the CLI's protected token reader,
an admissible native file selects its own seed. This does not require
all token files to be Ed25519 keys. The CLI has broader syntax.
-/
namespace SoraSwap.PrivateToken

open PrivateRecord (chars text wire)
open SigningFiles (Bytes)
open SigningBoundary (Seed)
open ClientEcho.Projection (signerKey passed)
open PrivateRecordPrivacy (Both)
open FileIdentity (File)

/-- Python line boundaries. A trailing CRLF is one terminator. -/
def content (c : Char) :=
  ![10,11,12,13,28,29,30,133,8232,8233].contains c.toNat

def ending : List Char → Bool
  | [] => true
  | [c] => !content c
  | ['\r','\n'] => true
  | _ => false

def token (raw : Bytes) : Option String := do
  if raw.length > FileIdentity.maximum .token then none else
    let s ← chars raw
    let line := s.toList.takeWhile content
    let value := String.ofList line
    if ending (s.toList.drop line.length) && !line.isEmpty && signerKey value == value then
      some value
    else none

variable {raw : Bytes} {k : Seed} {inputs : List Bytes} {files : List (Bool × Bytes)}
  {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}

theorem alphabet (k : Seed) : ∀ c ∈ (text k).toList, content c = true := by
  intro c mem
  have digits := (SigningKeys.accepted_iff .secret (text k)).mp
    ⟨k,SigningKeys.parse_encode .secret true k⟩
  rw [← List.take_append_drop 6 (text k).toList,List.mem_append] at mem
  rcases mem with tag | rest
  · have h := congrArg String.toList
      (show String.ofList ((text k).toList.take 6) = "802620" by
        simpa [SigningKeys.Projection.tags] using digits.1)
    rw [String.toList_ofList] at h
    rw [h] at tag
    change c ∈ ['8','0','2','6','2','0'] at tag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
    rcases tag with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h := digits.2.2 c rest
    change (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70) ∨
      (97 ≤ c.toNat ∧ c.toNat ≤ 102) at h
    simp [content]
    omega

theorem recognized {tail : String} (bound : raw.length ≤ FileIdentity.maximum .token)
    (read : chars raw = some (text k ++ tail))
    (term : ending tail.toList = true ∧ tail.toList.takeWhile content = []) :
    token raw = some (text k) := by
  have size := Nat.not_lt.mpr bound
  have selected : signerKey (text k) = text k := by
    simpa [text] using ClientEcho.trim_signer (left := []) (right := []) (by simp) (by simp)
      (SigningKeys.parse_encode .secret true k)
  have notEmpty := (PrivateRecord.line_free k).1
  simp [token,size,read,List.takeWhile_append_of_pos (alphabet k),term.2,term.1,selected,notEmpty]

theorem native (ok : PrivateAdmission.read raw = some k) : token raw = some (text k) := by
  obtain ⟨_,lf,rfl⟩ := PrivateAdmission.read_iff.mp ok
  apply recognized (tail := if lf then "\n" else "")
  · rw [PrivateRecord.size]; cases lf <;> decide
  · exact PrivateRecord.chars_iff.mpr (PrivateRecord.wire_eq k lf)
  · cases lf <;> decide +kernel

theorem crlf (k : Seed) :
    token (wire k false ++ [13,10]) = some (text k) ∧
    PrivateAdmission.read (wire k false ++ [13,10]) = none := by
  have length : (wire k false ++ [13,10]).length = 72 := by simp [PrivateRecord.size]
  refine ⟨recognized (tail := "\r\n") ?_ ?_ ?_,PrivateAdmission.bad_size (by rw [length]; decide)⟩
  · rw [length]; decide
  · rw [PrivateRecord.chars_iff,PrivateRecord.utf8_append,PrivateRecord.wire_eq]
    simp
    rfl
  · decide +kernel

theorem selected {tokens : List String} (supplied : inputs.mapM token = some tokens)
    (mem : raw ∈ inputs) (ok : PrivateAdmission.read raw = some k) : text k ∈ tokens := by
  induction inputs generalizing tokens with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at supplied
    obtain ⟨u,first,us,rest,rfl⟩ := supplied
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [native ok] at first
      cases first
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih rest tail)

theorem protected_stream (supplied : inputs.mapM token = some creds.files)
    (mem : raw ∈ inputs) (ok : PrivateAdmission.read raw = some k)
    (scan : passed codecs creds files = true) :
    Both k (files.map Prod.snd).flatten :=
  PrivateRecordPrivacy.staged scan (.file (selected supplied mem ok))
    (SigningKeys.parse_encode .secret true k)

theorem from_descriptor {prod : Bool} {user : Nat} {before opened after : File}
    {samples : List File}
    (guard : FileIdentity.accepted .token prod user before.stamp opened.stamp after.stamp raw.length)
    (history : FileIdentity.History before (opened :: samples) after)
    (read : FileIdentity.Reads 0 samples raw)
    (nativeKey : PrivateAdmission.read before.bytes = some k)
    (supplied : inputs.mapM token = some creds.files) (mem : raw ∈ inputs)
    (scan : passed codecs creds files = true) :
    FileIdentity.privateFile opened.stamp user ∧ raw = before.bytes ∧
    text k ∈ creds.files ∧ Both k (files.map Prod.snd).flatten := by
  have privateFile := (FileIdentity.read_guard ..).mp guard.1
  have same := FileIdentity.coherent_read guard history read
  have ok : PrivateAdmission.read raw = some k := by rw [same,nativeKey]
  exact ⟨privateFile.2.2 rfl,same,selected supplied mem ok,protected_stream supplied mem ok scan⟩

end SoraSwap.PrivateToken
