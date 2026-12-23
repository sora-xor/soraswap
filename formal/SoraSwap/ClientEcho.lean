/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ResponseTokens
import SoraSwap.OutputEscapes
import SoraSwap.SeedEcho
import SoraSwap.DecodedReply
import SoraSwap.InlineKey

/-!
secure_client_config.py assert-output-clean. The model starts with
validated, encodable strings, successful token file reads and a complete
byte stream. Model sets by membership, independent of order and multiplicity.
The check is on bytes before any further filtering or output formatting.
-/
namespace SoraSwap.ClientEcho
open Privacy ResponseTokens

structure Credentials where
  privateKey : Option String
  login : Auth
  files : List String

def utf8 (s : String) : Bytes := s.toUTF8.data.toList

namespace Projection

def maximum : Nat := 10485760

def signerKey (s : String) := DecodedReply.trim AccessLog.Projection.space s

def original (c : Codecs) (k : Credentials) :=
  k.privateKey.toList.filter (fun s => !s.isEmpty) ++
  (k.privateKey.toList.map signerKey).filter (fun s => (InlineKey.normalize s).isSome) ++
  basicSeeds c k.login ++ k.files

def selected (c : Codecs) (k : Credentials) :=
  let tokens := original c k
  tokens ++ tokens.filterMap InlineKey.normalize

def expanded (c : Codecs) (k : Credentials) :=
  ((selected c k).flatMap (forms c)).filter (fun s => !s.isEmpty)

def clean (c : Codecs) (k : Credentials) (raw : Bytes) :=
  let read := raw.take (maximum + 1)
  decide (read.length ≤ maximum) &&
    !(expanded c k).any fun s => decide (List.IsInfix (utf8 s) read)

/-- One staged curl output per element, in the order read by the shell.
    A failed read may already have emitted a prefix to the validator. -/
def stream : List (Bool × Bytes) → Bool × Bytes
  | [] => (true, [])
  | (false, bytes) :: _ => (false, bytes)
  | (true, bytes) :: rest =>
    let tail := stream rest
    (tail.1, bytes ++ tail.2)

def unescaped (c : Codecs) (k : Credentials) (raw : Bytes) :=
  let decoded := OutputEscapes.decode raw
  !(expanded c k).any fun s => decide (List.IsInfix (utf8 s) decoded)

def passed (c : Codecs) (k : Credentials) (files : List (Bool × Bytes)) :=
  let reader := stream files
  reader.1 && clean c k reader.2 && unescaped c k reader.2
    && SeedEcho.Projection.clean (selected c k) reader.2

end Projection

open Projection
variable {c : Codecs} {k : Credentials} {raw part : Bytes} {token : String}

/-- An independent inventory of the credentials used as input to the
    escaping pass. In particular the Basic header has its own variants. -/
inductive Seed (c : Codecs) (k : Credentials) : String → Prop where
  | key {s} : k.privateKey = some s → s ≠ "" → Seed c k s
  | signer {s t} : k.privateKey = some s →
      InlineKey.normalize (signerKey s) = some t → Seed c k (signerKey s)
  | normalized {s t} : s ∈ original c k → InlineKey.normalize s = some t → Seed c k t
  | file {s} : s ∈ k.files → Seed c k s
  | password {user pwd} : k.login = some (user,pwd) → Seed c k pwd
  | joined {user pwd} : k.login = some (user,pwd) → Seed c k (user ++ ":" ++ pwd)
  | encoded {user pwd} : k.login = some (user,pwd) → Seed c k (c.base64 (user ++ ":" ++ pwd))
  | header {user pwd} : k.login = some (user,pwd) →
      Seed c k ("Basic " ++ c.base64 (user ++ ":" ++ pwd))

theorem seeds_iff : token ∈ selected c k ↔ Seed c k token := by
  rw [selected,List.mem_append,List.mem_filterMap]
  constructor
  · rintro (raw | ⟨_,mem,eq⟩)
    case inr => exact .normalized mem eq
    simp [original] at raw
    rcases raw with ⟨key, nonempty⟩ | ⟨⟨s, source, rfl⟩, found⟩ | basic | file
    · exact .key key nonempty
    · obtain ⟨_,parsed⟩ := Option.isSome_iff_exists.mp found
      exact .signer source parsed
    · cases h : k.login with
      | none => simp [h, basicSeeds] at basic
      | some pair =>
        obtain ⟨user,pwd⟩ := pair
        simp [h, basicSeeds] at basic
        rcases basic with rfl | rfl | rfl | rfl
        · exact .password h
        · exact .joined h
        · exact .encoded h
        · exact .header h
    · exact .file file
  · intro seed
    cases seed with
    | normalized mem eq => exact .inr ⟨_,mem,eq⟩
    | key key nonempty => exact .inl (by simp [original,key,nonempty])
    | signer source parsed => exact .inl (by simp [original,source,parsed])
    | file mem => exact .inl (by simp [original,mem])
    | password h | joined h | encoded h | header h => exact .inl (by simp [original,h,basicSeeds])

def Covered (c : Codecs) (k : Credentials) (s : String) :=
  s ≠ "" ∧ ∃ seed, Seed c k seed ∧
    (s = seed ∨ s = c.jsonEscape seed ∨ s = c.urlQuote seed ∨ s = c.base64 seed)

theorem covered_iff : token ∈ expanded c k ↔ Covered c k token := by
  simp [expanded, List.mem_flatMap, seeds_iff, forms, Covered, and_comm]

/-- A successful check covers the complete stream, even when the secret
    follows the input limit. No sampled prefix can authorize a longer body. -/
theorem exact : clean c k raw = true ↔ raw.length ≤ maximum ∧
    ∀ s, Covered c k s → ¬ List.IsInfix (utf8 s) raw := by
  simp only [clean, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.length_take, List.any_eq_false, covered_iff]
  have full (bound : raw.length ≤ maximum) : raw.take (maximum + 1) = raw :=
    List.take_of_length_le (by omega)
  constructor
  · rintro ⟨bound, pass⟩
    have le : raw.length ≤ maximum := by omega
    rw [full le] at pass
    exact ⟨le,pass⟩
  · rintro ⟨bound, pass⟩
    rw [full bound]
    exact ⟨by omega,pass⟩

theorem no_echo_in_part {chunks : List Bytes}
    (pass : clean c k chunks.flatten = true) (member : part ∈ chunks)
    (covered : Covered c k token) : ¬ List.IsInfix (utf8 token) part := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp member
  intro contains
  apply (exact.mp pass).2 token covered
  apply contains.trans
  exact ⟨l.flatten,r.flatten,by simp⟩

theorem complete (files : List (Bool × Bytes)) :
    (stream files).1 = true ↔ ∀ f ∈ files, f.1 = true := by
  induction files with
  | nil => simp [stream]
  | cons file tail ih => cases file with
    | mk ok part => cases ok <;> simp [stream, ih]

theorem bytes_read {files : List (Bool × Bytes)} (ok : (stream files).1 = true) :
    (stream files).2 = (files.map Prod.snd).flatten := by
  induction files with
  | nil => rfl
  | cons file tail ih => cases file with
    | mk okRead part =>
      cases okRead
      · contradiction
      · simp only [stream] at ok
        simp [stream, ih ok]

/-- Both scans use the complete concatenation. This characterizes acceptance
    in both directions, including empty files and repeated tokens. -/
theorem passed_iff (files : List (Bool × Bytes)) :
    passed c k files = true ↔
      (∀ f ∈ files, f.1 = true) ∧
      (files.map Prod.snd).flatten.length ≤ maximum ∧
      (∀ s, Covered c k s →
        ¬ List.IsInfix (utf8 s) (files.map Prod.snd).flatten ∧
        ¬ List.IsInfix (utf8 s) (OutputEscapes.decode (files.map Prod.snd).flatten)) ∧
      ∀ token, Seed c k token → ∀ key, SigningKeys.Projection.parse .secret token = some key →
        SeedEcho.Safe key (files.map Prod.snd).flatten ∧
        SeedEcho.Safe key (OutputEscapes.decode (files.map Prod.snd).flatten) := by
  simp only [Projection.passed, Bool.and_eq_true, exact, unescaped, Bool.not_eq_true',
    List.any_eq_false, covered_iff, decide_eq_true_eq, SeedEcho.clean_iff, seeds_iff]
  constructor
  · rintro ⟨⟨⟨ok, bound, raw⟩, decoded⟩, guarded⟩
    rw [bytes_read ok] at bound raw decoded guarded
    exact ⟨(complete files).mp ok, bound, (fun s h => ⟨raw s h, decoded s h⟩), guarded⟩
  · rintro ⟨all, bound, both, guarded⟩
    have ok := (complete files).mpr all
    rw [bytes_read ok]
    exact ⟨⟨⟨ok, bound, fun s h => (both s h).1⟩, fun s h => (both s h).2⟩, guarded⟩

theorem decoded_limit {files : List (Bool × Bytes)} (pass : passed c k files = true) :
    (OutputEscapes.decode (files.map Prod.snd).flatten).length ≤ maximum :=
  Nat.le_trans (OutputEscapes.decode_size _) ((passed_iff files).mp pass).2.1

/-- Under pipefail an accepted scan proves that every file read succeeded
    and that no checked file contained a covered credential. This is about
    the bytes actually read. Further use of those files assumes stability. -/
theorem curl_scan {files : List (Bool × Bytes)} (pass : passed c k files = true) :
    (files.map Prod.snd).flatten.length ≤ maximum ∧
    ∀ f ∈ files, f.1 = true ∧ ∀ s, Covered c k s → ¬ List.IsInfix (utf8 s) f.2 := by
  simp only [Projection.passed, Bool.and_eq_true] at pass
  obtain ⟨⟨⟨ok, checked⟩, _⟩, _⟩ := pass
  rw [bytes_read ok] at checked
  refine ⟨(exact.mp checked).1, ?_⟩
  intro f present
  exact ⟨(complete files).mp ok f present, fun _ h =>
    no_echo_in_part checked (List.mem_map.mpr ⟨f, present, rfl⟩) h⟩

/-- The raw and decoded checks operate on the same stream. The
    decoder does not restart at a read boundary. -/
theorem decoded_scan {files : List (Bool × Bytes)} (pass : passed c k files = true)
    (covered : Covered c k token) :
    ¬ List.IsInfix (utf8 token) (OutputEscapes.decode (files.map Prod.snd).flatten) :=
  (((passed_iff files).mp pass).2.2.1 token covered).2

/-- Even a token with mixed short, literal, BMP and surrogate-pair
    spellings cannot be revealed by decoding a quoted field. Its opening
    quote can itself follow an unmatched backslash in another file. -/
theorem quoted_scan {files : List (Bool × Bytes)} {wire plain : Bytes}
    (pass : passed c k files = true)
    (appears : List.IsInfix (34 :: wire) (files.map Prod.snd).flatten)
    (encodes : OutputEscapes.Encoded wire plain) (covered : Covered c k token) :
    ¬ List.IsInfix (utf8 token) plain :=
  fun leaked => decoded_scan pass covered (leaked.trans (OutputEscapes.quoted encodes _ appears))

theorem quoted_file {files : List (Bool × Bytes)} {wire plain : Bytes}
    (pass : passed c k files = true) (member : part ∈ files.map Prod.snd)
    (appears : List.IsInfix (34 :: wire) part)
    (encodes : OutputEscapes.Encoded wire plain) (covered : Covered c k token) :
    ¬ List.IsInfix (utf8 token) plain := by
  apply quoted_scan pass _ encodes covered
  apply appears.trans
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp member
  exact ⟨l.flatten,r.flatten,by simp [eq]⟩

/-- A selected multihash protects its decoded seed on both sides of the
    JSON escape pass. The result also covers the whole private DER blob. -/
theorem signing_seed {files : List (Bool × Bytes)} {key : SigningBoundary.Seed}
    (pass : passed c k files = true) (source : Seed c k token)
    (parse : SigningKeys.Projection.parse .secret token = some key) :
    SeedEcho.Safe key (files.map Prod.snd).flatten ∧
    SeedEcho.Safe key (OutputEscapes.decode (files.map Prod.snd).flatten) :=
  ((passed_iff files).mp pass).2.2.2 token source key parse

theorem quoted_seed {files : List (Bool × Bytes)} {key : SigningBoundary.Seed}
    {wire plain : Bytes} (pass : passed c k files = true) (source : Seed c k token)
    (parse : SigningKeys.Projection.parse .secret token = some key)
    (appears : List.IsInfix (34 :: wire) (files.map Prod.snd).flatten)
    (encodes : OutputEscapes.Encoded wire plain) : SeedEcho.Safe key plain :=
  (signing_seed pass source parse).2.substream (OutputEscapes.quoted encodes _ appears)

open AccessLog.Projection (space)

private theorem skipped {pad : List Char} (blank : ∀ c ∈ pad, space c = true)
    (rest : List Char) : (pad ++ rest).dropWhile space = rest.dropWhile space := by
  induction pad with
  | nil => simp
  | cons c tail ih =>
    rw [List.cons_append,List.dropWhile_cons,ite_eq_left (blank c List.mem_cons_self)]
    exact ih (fun x hx => blank x (List.mem_cons_of_mem _ hx))

private theorem kept {xs : List Char} (visible : ∀ c ∈ xs, space c = false) :
    xs.dropWhile space = xs := by
  cases xs with
  | nil => rfl
  | cons c tail => simp [visible c List.mem_cons_self]

/-- The signer's entire accepted private-key alphabet survives trimming.
    Whitespace may differ at each end and either side may be empty. -/
theorem trim_signer {key : SigningBoundary.Seed} {left right : List Char}
    (before : ∀ c ∈ left, space c = true) (after : ∀ c ∈ right, space c = true)
    (parse : SigningKeys.Projection.parse .secret token = some key) :
    signerKey (String.ofList (left ++ token.toList ++ right)) = token := by
  obtain ⟨tag,len,hex⟩ := (SigningKeys.accepted_iff ..).mp ⟨key,parse⟩
  simp only [SigningKeys.Projection.tags,List.mem_singleton] at tag
  have head := congrArg String.toList tag
  rw [String.toList_ofList] at head
  have visible : ∀ c ∈ token.toList, space c = false := by
    intro c mem
    rw [← List.take_append_drop 6 token.toList,List.mem_append,head] at mem
    rcases mem with tagged | payload
    · change c ∈ ['8','0','2','6','2','0'] at tagged
      simp only [List.mem_cons,List.not_mem_nil,or_false] at tagged
      rcases tagged with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have digit := hex c payload
      change (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70) ∨
        (97 ≤ c.toNat ∧ c.toNat ≤ 102) at digit
      simp [space]
      omega
  have nonempty : token.toList ≠ [] := by
    rw [List.length_drop] at len
    intro empty
    simp [empty] at len
  have rev : ∀ c ∈ token.toList.reverse, space c = false := by simpa using visible
  have tail : ∀ c ∈ right.reverse, space c = true := by simpa using after
  unfold signerKey DecodedReply.trim
  rw [String.toList_ofList,List.append_assoc,skipped before,List.dropWhile_append,kept visible,
    ite_eq_right (by simpa using nonempty),List.reverse_append,skipped tail,kept rev,
    List.reverse_reverse,String.ofList_toList]

/-- Both the literal config value and the stripped multihash remain
    selected. The latter protects the decoded signing seed even when
    a diagnostic omits all whitespace and the multihash tag. -/
theorem padded_signer {files : List (Bool × Bytes)} {key : SigningBoundary.Seed}
    {left right : List Char} (pass : passed c k files = true)
    (configured : k.privateKey = some (String.ofList (left ++ token.toList ++ right)))
    (before : ∀ ch ∈ left, space ch = true) (after : ∀ ch ∈ right, space ch = true)
    (parse : SigningKeys.Projection.parse .secret token = some key) :
    Seed c k (String.ofList (left ++ token.toList ++ right)) ∧ Seed c k token ∧
    SeedEcho.Safe key (files.map Prod.snd).flatten ∧
    SeedEcho.Safe key (OutputEscapes.decode (files.map Prod.snd).flatten) := by
  have trimmed := trim_signer before after parse
  have src : Seed c k token := by
    rw [← trimmed]
    exact .signer configured (t := token) (by rw [trimmed]; exact InlineKey.direct parse)
  refine ⟨.key configured ?_,src,signing_seed pass src parse⟩
  intro empty
  rw [empty] at trimmed
  rw [← trimmed] at parse
  contradiction

end SoraSwap.ClientEcho
