/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningKeys
import SoraSwap.SeedEcho

/-!
Byte representation of the bare Ed25519 private multihash used in a
native key file. The payload is a 32-byte seed. A public-key suffix,
algorithm prefix or noncanonical case changes the record.
-/
namespace SoraSwap.PrivateRecord

open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CanonicalRequest (digit hexPair)

def text (k : Seed) := SigningKeys.encode .secret true k
def utf8 (s : String) : Bytes := s.toByteArray.data.toList
def chars (raw : Bytes) := String.fromUTF8? ⟨raw.toArray⟩
def payload (k : Seed) := k.val.flatMap (hexPair true)
def wire (k : Seed) (lf : Bool) : Bytes :=
  [56,48,50,54,50,48] ++ payload k ++ (if lf then [10] else [])

def Nonzero (k : Seed) : Prop := ∃ b ∈ k.val, b ≠ 0

variable {k : Seed} {raw : Bytes} {s : String}

theorem chars_iff : chars raw = some s ↔ raw = utf8 s := by
  constructor
  · unfold chars String.fromUTF8?
    split
    · intro h
      cases h
      simp [utf8]
    · simp
  · rintro rfl
    change String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s
    simp [String.fromUTF8?]
    exact s.isValidUTF8

theorem utf8_append (s t : String) : utf8 (s ++ t) = utf8 s ++ utf8 t := by
  simp [utf8,String.toByteArray_append,ByteArray.data_append]

private theorem one (n : Nat) (h : n < 16) :
    let b := digit true n
    utf8 (String.ofList [Char.ofNat b.toNat]) = [b] ∧
    OutputEscapes.digit b = some n := by
  have all : ∀ i : Fin 16, let b := digit true i.val
    utf8 (String.ofList [Char.ofNat b.toNat]) = [b] ∧
    OutputEscapes.digit b = some i.val := by decide +kernel
  exact all ⟨n,h⟩

theorem spelling (xs : Bytes) :
    utf8 (String.ofList (SigningKeys.digits true xs)) = xs.flatMap (hexPair true) ∧
    SeedEcho.Hex (xs.flatMap (hexPair true)) xs := by
  induction xs with
  | nil => exact ⟨rfl,.nil⟩
  | cons b bs ih =>
    have lim := b.toNat_lt
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    have first := one hi (by unfold hi; omega)
    have second := one lo (by unfold lo; omega)
    have charsEq : SigningKeys.digits true (b :: bs) =
        [Char.ofNat (digit true hi).toNat] ++ [Char.ofNat (digit true lo).toNat] ++
          SigningKeys.digits true bs := rfl
    constructor
    · rw [charsEq,String.ofList_append,String.ofList_append,utf8_append,
        utf8_append,first.1,second.1,ih.1]
      rfl
    · have reassemble : (16 * hi + lo).toUInt8 = b := by
        apply UInt8.toNat_inj.mp
        unfold hi lo
        simp
        omega
      have result := SeedEcho.Hex.pair first.2 second.2 ih.2
      rw [reassemble] at result
      exact result

theorem literal (k : Seed) : utf8 (text k) = [56,48,50,54,50,48] ++ payload k := by
  unfold text SigningKeys.encode
  rw [String.ofList_append,utf8_append,(spelling _).1]
  rfl

theorem payload_size (k : Seed) : (payload k).length = 64 := by
  have size := (SigningKeys.decode_digits true k.val).2
  rw [k.property] at size
  simpa [SigningKeys.digits,payload] using size

theorem size (k : Seed) (lf : Bool) : (wire k lf).length = if lf then 71 else 70 := by
  cases lf <;> simp [wire,payload_size]

theorem line_free (k : Seed) :
    (text k).toList ≠ [] ∧ '\n' ∉ (text k).toList ∧ '\r' ∉ (text k).toList := by
  have valid := (SigningKeys.accepted_iff .secret (text k)).mp
    ⟨k,SigningKeys.parse_encode .secret true k⟩
  have digits : ∀ c ∈ SigningKeys.digits true k.val, SigningKeys.HexChar c := by
    simpa [text,SigningKeys.encode,List.drop] using valid.2.2
  have lf : '\n' ∉ SigningKeys.digits true k.val := fun h =>
    (by unfold SigningKeys.HexChar; decide : ¬ SigningKeys.HexChar '\n') (digits _ h)
  have cr : '\r' ∉ SigningKeys.digits true k.val := fun h =>
    (by unfold SigningKeys.HexChar; decide : ¬ SigningKeys.HexChar '\r') (digits _ h)
  simp [text,SigningKeys.encode,lf,cr]

theorem wire_eq (k : Seed) (lf : Bool) :
    wire k lf = utf8 (text k ++ if lf then "\n" else "") := by
  rw [wire,utf8_append,literal]
  cases lf <;> rfl

theorem unique {j : Seed} {a b : Bool} (eq : wire k a = wire j b) : k = j ∧ a = b := by
  have same := congrArg List.length eq
  rw [size,size] at same
  have flags : a = b := by cases a <;> cases b <;> first | rfl | contradiction
  subst b
  rw [wire_eq,wire_eq] at eq
  have left : chars (utf8 (text k ++ if a then "\n" else "")) =
      some (text k ++ if a then "\n" else "") := chars_iff.mpr rfl
  have texts := Option.some.inj (left.symm.trans (chars_iff.mpr eq))
  have eqText : text k = text j := (String.append_left_inj _).mp texts
  exact ⟨SigningKeys.encode_injective (r := .secret) (upper := true) eqText,rfl⟩

end SoraSwap.PrivateRecord
