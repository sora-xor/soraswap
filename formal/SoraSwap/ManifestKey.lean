/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineAdmission
import SoraSwap.KeyContinuity

/-!
Ed25519 specialization of sorafs_cli's manifest key file. The Rust
loader reads UTF-8 and trims Unicode White_Space before FromStr.
The Python console uses a slightly larger whitespace class. File
contents here are the bytes actually returned by read_to_string.
-/
namespace SoraSwap.ManifestKey

open CredentialBinding (Derive)
open SigningFiles (Bytes)
open SigningBoundary (Seed)
open SigningKeys.Projection (parse)
open PrivateRecord (Nonzero text chars)
open KeyContinuity (content written Published)
open ClientEcho.Projection (signerKey)
open AccessLog.Projection (space)
open InlineAdmission (Spelling half)

def whitespace (c : Char) : Bool :=
  space c && !(28 ≤ c.toNat && c.toNat ≤ 31)

def strip := DecodedReply.trim whitespace

def read (derive : Derive) (raw : Bytes) : Option Seed := do
  let s ← chars raw
  let t := strip s
  if t = "" then none else InlineAdmission.read derive t

variable {derive : Derive} {key s : String} {k j : Seed} {raw : Bytes}

theorem append_lf (p : Char → Bool) (lf : p '\n' = true) (s : String) :
    DecodedReply.trim p (s ++ "\n") = DecodedReply.trim p s := by
  unfold DecodedReply.trim
  rw [String.toList_append, List.dropWhile_append]
  change String.ofList (((if _ then ['\n'].dropWhile p else _ ++ ['\n']).reverse.dropWhile p).reverse) = _
  cases h : s.toList.dropWhile p <;> simp [List.dropWhile,lf]

theorem selected : read derive (content key) = InlineAdmission.read derive (strip key) := by
  have decoded : chars (content key) = some (key ++ "\n") := PrivateRecord.chars_iff.mpr rfl
  rw [read,decoded]
  simp only [Option.bind_eq_bind, Option.bind_some, strip, append_lf whitespace (by decide)]
  split
  · rename_i empty
    rw [empty]
    rfl
  · rfl

def clear (xs : List Char) := xs.all fun c => !space c

theorem clean_half (k : Seed) : clear (half k) = true := by
  rw [clear,List.all_eq_true]
  intro c mem
  have digit := (InlineAdmission.word k).2 c mem
  change (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 102) at digit
  simp [space]
  omega

theorem unpadded (spelling : Spelling derive s k) : clear s.toList = true ∧ s ≠ "" := by
  have a := clean_half k
  have b := clean_half (derive k)
  unfold clear at *
  rcases spelling with (rfl|rfl)|(rfl|rfl) <;>
    simp only [← InlineAdmission.canonical, InlineAdmission.joined, InlineKey.token,
      InlineSpelling.pair, String.toList_append, String.toList_ofList, List.all_append, a, b,
      Bool.and_true, ne_eq, ← String.toList_inj] <;>
    constructor
  all_goals first | rfl | (intro eq; have := congrArg List.head? eq; contradiction)

theorem parsed : read derive raw = some k ↔
    ∃ s, chars raw = some s ∧ Nonzero k ∧ Spelling derive (strip s) k := by
  rw [read,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  dsimp only
  split
  · rename_i empty
    exact ⟨by simp,fun h => ((unpadded h.2).2 empty).elim⟩
  · exact InlineAdmission.read_iff

theorem padding (xs : List Char) :
    ∃ left, xs = left ++ xs.dropWhile whitespace ∧ left.dropWhile space = [] := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons c xs ih =>
    by_cases h : whitespace c = true
    · obtain ⟨l,eq,ok⟩ := ih
      have sp : space c = true := by simp [whitespace] at h; exact h.1
      exact ⟨c :: l,by rw [List.dropWhile_cons_of_pos h,List.cons_append,← eq],
        by rw [List.dropWhile_cons_of_pos sp,ok]⟩
    · exact ⟨[],by simp [h],rfl⟩

theorem same_trim (spelling : Spelling derive (strip s) k) : signerKey s = strip s := by
  obtain ⟨ok,ne⟩ := unpadded spelling
  let body := (strip s).toList
  have body_ne : body ≠ [] := by simpa [body] using ne
  have keep : body.dropWhile space = body := by
    cases h : body with
    | nil => rfl
    | cons c cs =>
      have a : clear (c :: cs) = true := h ▸ ok
      simp [clear] at a
      simp [a.1]
  have back : body.reverse.dropWhile space = body.reverse := by
    have clearBack : clear body.reverse = true := by simpa [clear,body] using ok
    cases h : body.reverse with
    | nil => rfl
    | cons c cs =>
      rw [h] at clearBack
      simp [clear] at clearBack
      simp [clearBack.1]
  obtain ⟨l,eq,hl⟩ := padding s.toList
  obtain ⟨r,eq',hr⟩ := padding (s.toList.dropWhile whitespace).reverse
  have rep : s.toList = l ++ (body ++ r.reverse) := by
    have h := congrArg List.reverse eq'
    rw [List.reverse_reverse,List.reverse_append] at h
    exact eq.trans (congrArg (l ++ ·) (by simpa [body,strip,DecodedReply.trim] using h))
  unfold signerKey DecodedReply.trim
  rw [rep,List.dropWhile_append,hl,ite_eq_left (show ([] : List Char).isEmpty = true from rfl),List.dropWhile_append,keep,
    ite_eq_right (show ¬ body.isEmpty = true by simpa using body_ne),List.reverse_append,List.reverse_reverse,
    List.dropWhile_append,hr,ite_eq_left (show ([] : List Char).isEmpty = true from rfl),back,List.reverse_reverse]
  exact String.ofList_toList

theorem agreement (browser : parse .secret (signerKey key) = some j) :
    read derive (content key) = some k ↔ k = j ∧ Nonzero j ∧ strip key = text j := by
  rw [selected]
  constructor
  · intro accepted
    obtain ⟨nz,spell⟩ := InlineAdmission.read_iff.mp accepted
    rw [same_trim spell] at browser
    obtain ⟨normalized,canonical⟩ := InlineAdmission.redacted accepted
    have eq := Option.some.inj ((InlineKey.direct browser).symm.trans normalized)
    rw [eq,canonical] at browser
    cases browser
    exact ⟨rfl,nz,eq⟩
  · rintro ⟨rfl,nz,eq⟩
    exact InlineAdmission.read_iff.mpr ⟨nz,.inl (.inl eq)⟩

theorem export_iff {u : Nat} {out : KeyContinuity.Export} (ok : Published u key out) :
    read derive (written out) = some k ↔ Nonzero k ∧ Spelling derive (strip key) k := by
  rw [(KeyContinuity.emitted ok).1,selected,InlineAdmission.read_iff]

end SoraSwap.ManifestKey
