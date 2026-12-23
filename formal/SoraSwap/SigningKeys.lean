/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningResult
import SoraSwap.CanonicalRequest
import SoraSwap.AccessLog

/-!
The local signer accepts two specific multihash prefixes followed by 64
ASCII hex digits. Both decoders require complete strings. The Python
source correspondence gate binds regexes, captures, casing and DER inputs.
The public-key spelling is case insensitive. These syntax checks alone
do not imply a key pair is genuine or belongs to the caller.
-/
namespace SoraSwap.SigningKeys

open SigningFiles SigningBoundary
open AccessLog.Projection (hex)

namespace Projection

inductive Role where
  | secret | verification

def tags : Role → List String
  | .secret => ["802620"]
  | .verification => ["ED0120", "Ed0120", "eD0120", "ed0120"]

def decode : List Char → Option Bytes
  | [] => some []
  | [_] => none
  | a :: b :: rest => do
    let hi ← hex a
    let lo ← hex b
    let more ← decode rest
    return (16 * hi + lo).toUInt8 :: more

def payload : Role → List Char → List Char
  | .secret, xs => xs
  | .verification, xs => xs.map Char.toLower

def parse (r : Role) (s : String) : Option Seed :=
  let xs := s.toList.drop 6
  if String.ofList (s.toList.take 6) ∈ tags r ∧ xs.length = 64 then do
    let bytes ← decode (payload r xs)
    if h : bytes.length = 32 then some ⟨bytes, h⟩ else none
  else none

def sign (codec : SigningResult.Projection.Codec) (run : SigningResult.Projection.RunTool)
    (ctx secret : String) (pub : Option String) (msg : Bytes) :=
  SigningResult.Projection.sign codec run ctx
    (parse .secret secret) (parse .verification (pub.getD "")) msg

end Projection

open Projection

def HexChar (c : Char) : Prop :=
  ('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'F') ∨ ('a' ≤ c ∧ c ≤ 'f')

def Matches (r : Role) (s : String) : Prop :=
  String.ofList (s.toList.take 6) ∈ tags r ∧ (s.toList.drop 6).length = 64 ∧
  ∀ c ∈ s.toList.drop 6, HexChar c

private theorem hex_iff (c : Char) : (∃ n, hex c = some n) ↔ HexChar c := by
  unfold hex HexChar
  split <;> simp_all
  split <;> simp_all
  grind

private theorem hex_lower (c : Char) : hex c.toLower = hex c := by
  by_cases upper : c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val
  · have range : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := upper
    have ok : ∀ i : Fin 26, hex (Char.ofNat (i.val + 65)).toLower = hex (Char.ofNat (i.val + 65)) := by decide
    let i : Fin 26 := ⟨c.toNat - 65, by omega⟩
    have eq : Char.ofNat (i.val + 65) = c := by
      rw [show i.val + 65 = c.toNat from Nat.sub_add_cancel range.1, Char.ofNat_toNat]
    have h := ok i
    rw [eq] at h
    exact h
  · unfold Char.toLower
    split <;> first | contradiction | rfl

theorem decode_lower (xs : List Char) : decode (xs.map Char.toLower) = decode xs := by
  induction xs using decode.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b xs ih => simp only [List.map_cons, decode, ih, hex_lower]

theorem decode_payload (r : Role) (xs : List Char) : decode (payload r xs) = decode xs := by
  cases r with
  | secret => rfl
  | verification => exact decode_lower xs

private theorem decode_iff (n : Nat) (xs : List Char) (size : xs.length = n * 2) :
    (∃ bytes, decode xs = some bytes ∧ bytes.length = n) ↔ ∀ c ∈ xs, HexChar c := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using size
    simp [this, decode]
  | succ n ih =>
    match xs with
    | [] | [_] => simp at size <;> omega
    | a :: b :: rest =>
      simp only [List.length_cons] at size
      have tail := ih rest (by omega)
      rw [List.forall_mem_cons, List.forall_mem_cons, ← tail, ← hex_iff, ← hex_iff, decode]
      cases hex a <;> cases hex b <;> cases decode rest <;> simp


theorem parse_iff (r : Role) (s : String) (k : Seed) :
    parse r s = some k ↔
      String.ofList (s.toList.take 6) ∈ tags r ∧ (s.toList.drop 6).length = 64 ∧
      decode (s.toList.drop 6) = some k.val := by
  simp only [parse, decode_payload]
  split
  · rename_i guard
    cases h : decode (s.toList.drop 6) with
    | none => simp
    | some bytes =>
      by_cases n : bytes.length = 32
      · simp [n, guard, Subtype.ext_iff]
      · simp [n]; grind [k.property]
  · grind

theorem accepted_iff (r : Role) (s : String) : (∃ k, parse r s = some k) ↔ Matches r s := by
  constructor
  · rintro ⟨k, ok⟩
    obtain ⟨tag, size, decoded⟩ := (parse_iff ..).mp ok
    exact ⟨tag, size, (decode_iff 32 _ size).mp ⟨k.val, decoded, k.property⟩⟩
  · rintro ⟨tag, size, valid⟩
    obtain ⟨bytes, decoded, n⟩ := (decode_iff 32 _ size).mpr valid
    exact ⟨⟨bytes, n⟩, (parse_iff ..).mpr ⟨tag, size, decoded⟩⟩

theorem roles_disjoint {s : String} {k : Seed} (good : parse .secret s = some k) :
    parse .verification s = none := by
  have tag := ((parse_iff ..).mp good).1
  simp [tags] at tag
  simp [parse, tag, tags]


/-- Use the canonical request encoder for both lower and uppercase hex. -/
def digits (upper : Bool) (bs : Bytes) : List Char :=
  (bs.flatMap (CanonicalRequest.hexPair upper)).map (fun byte => Char.ofNat byte.toNat)

def encode (r : Role) (upper : Bool) (k : Seed) : String :=
  let tag := match r with
    | .secret => "802620"
    | .verification => if upper then "ED0120" else "ed0120"
  String.ofList (tag.toList ++ digits upper k.val)

private theorem digit (upper : Bool) (n : Nat) (ok : n < 16) :
    hex (Char.ofNat (CanonicalRequest.digit upper n).toNat) = some n := by
  have values : ∀ u : Bool, ∀ i : Fin 16,
      hex (Char.ofNat (CanonicalRequest.digit u i.val).toNat) = some i.val := by decide
  exact values upper ⟨n, ok⟩

theorem decode_digits (upper : Bool) (bs : Bytes) :
    decode (digits upper bs) = some bs ∧ (digits upper bs).length = bs.length * 2 := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have x := b.toNat_lt
    have high := digit upper (b.toNat / 16) (by omega)
    have low := digit upper (b.toNat % 16) (by omega)
    have pair : (16 * (b.toNat / 16) + b.toNat % 16).toUInt8 = b := by
      apply UInt8.toNat_inj.mp
      simp
      omega
    unfold digits at *
    simp only [List.flatMap_cons, CanonicalRequest.hexPair, List.cons_append,
      List.nil_append, List.map_cons, decode, high, low, ih.1]
    simp [ih.2, Nat.add_mul]
    simpa using pair

theorem parse_encode (r : Role) (upper : Bool) (k : Seed) :
    parse r (encode r upper k) = some k := by
  rw [parse_iff]
  obtain ⟨good, size⟩ := decode_digits upper k.val
  rw [k.property] at size
  cases r <;> cases upper <;>
    simp [encode, tags, List.take, List.drop, size, good]

theorem encode_injective {r : Role} {upper : Bool} {a b : Seed}
    (same : encode r upper a = encode r upper b) : a = b :=
  Option.some.inj (by rw [← parse_encode r upper a, same, parse_encode])

theorem parsed_bytes (r : Role) (s : String) (k : Seed) :
    parse r s = some k ↔ Matches r s ∧ decode (s.toList.drop 6) = some k.val :=
  ⟨fun h => ⟨(accepted_iff ..).mp ⟨k, h⟩, ((parse_iff ..).mp h).2.2⟩,
   fun h => (parse_iff ..).mpr ⟨h.1.1, h.1.2.1, h.2⟩⟩

/-- Successful output is tied to the exact private and public bytes decoded
    from the configured multihashes and to the original message. -/
theorem decoded_release_iff {codec : SigningResult.Projection.Codec}
    {tool : SigningResult.Projection.RunTool} {ctx secret text : String}
    {pub : Option String} {msg : Bytes}
    (roundTrip : ∀ b, codec.decode (codec.encode b) = some b) :
    sign codec tool ctx secret pub msg = .ok text ↔
    ∃ key publicKey raw err stdout stderr,
      (Matches .secret secret ∧ decode (secret.toList.drop 6) = some key.val) ∧
      (Matches .verification (pub.getD "") ∧
        decode ((pub.getD "").toList.drop 6) = some publicKey.val) ∧
      tool [der key, msg] = .exited 0 raw err ∧ raw.length = 64 ∧
      tool [SigningResult.Projection.publicDer publicKey, msg, raw] = .exited 0 stdout stderr ∧
      text = codec.encode raw := by
  rw [sign, SigningResult.released_iff roundTrip]
  simp only [parsed_bytes]

end SoraSwap.SigningKeys
