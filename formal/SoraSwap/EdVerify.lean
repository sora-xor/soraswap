/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdDecode
import SoraSwap.EdAction
import SoraSwap.MessageHash

/-!
Plain Ed25519 verification using the direct equation in RFC 8032 §5.1.7.
The input is the message, the public key and the raw 64-byte signature.
This predicate does not assert that the key belongs to any particular user.
-/
namespace SoraSwap.EdVerify
open SigningBoundary (Seed)
open EdOrder (order)
open EdBytes (little)
open EdCurve (Point Valid add)
open EdMultiple (times)
open EdEncoding (pack)

def read (xs : List UInt8) : Option Point :=
  if h : xs.length = 32 then EdDecode.decode ⟨xs,h⟩ else none

theorem read_iff {xs : List UInt8} {a : Point} :
    read xs = some a ↔ Valid a ∧ (pack a).val = xs := by
  unfold read
  split
  · rw [EdDecode.canonical,Subtype.ext_iff]
  · constructor
    · intro h; contradiction
    · rintro ⟨_,rfl⟩
      exact absurd (pack a).property (by assumption)

def check (pk : Seed) (msg raw : List UInt8) : Bool :=
  let enc := raw.take 32
  let s := little (raw.drop 32)
  let preimage := enc ++ pk.val ++ msg
  decide (raw.length = 64) && decide (s < order) && decide (preimage.length < 2^125) &&
    match EdDecode.decode pk, read enc with
    | some a, some r =>
      decide (EdMultiple.multiply s = add r (EdAction.multiply a (little (MessageHash.digest preimage))))
    | _, _ => false

def Verified (pk : Seed) (msg raw : List UInt8) :=
  raw.length = 64 ∧ little (raw.drop 32) < order ∧
  ∃ a r h, Valid a ∧ EdPublic.Represents a pk ∧ Valid r ∧ (pack r).val = raw.take 32 ∧
    MessageHash.Conforms (raw.take 32 ++ pk.val ++ msg) h ∧
    times (little (raw.drop 32)) = add r (EdBinding.repeatPoint a (little h))

set_option exponentiation.threshold 512 in
theorem limit (msg : List UInt8) : little (MessageHash.digest msg) < 2^512 := by
  have h := (SeedHash.exact_bytes (MessageHash.digest msg).reverse).1
  rw [List.length_reverse,MessageHash.digest_length] at h
  exact h

theorem equation {a : Point} (ha : Valid a) (r : Point) {s : Nat} (hs : s < order)
    (msg : List UInt8) :
    EdMultiple.multiply s = add r (EdAction.multiply a (little (MessageHash.digest msg))) ↔
      times s = add r (EdBinding.repeatPoint a (little (MessageHash.digest msg))) := by
  rw [EdMultiple.correct _ (Nat.lt_trans hs (by decide +kernel)),
    EdAction.correct ha _ (limit _)]

theorem correct (pk : Seed) (msg raw : List UInt8) :
    check pk msg raw = true ↔ Verified pk msg raw := by
  unfold check
  dsimp only
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨len,small⟩,bound⟩,eq⟩
    split at eq
    · rename_i a r ca cr
      obtain ⟨ha,ea⟩ := EdDecode.canonical.mp ca
      obtain ⟨hr,er⟩ := read_iff.mp cr
      exact ⟨len,small,a,r,_,ha,EdPublic.representation.mpr ea,hr,er,
        (MessageHash.exact _ _).mpr ⟨bound,rfl⟩,
        (equation ha r small _).mp (of_decide_eq_true eq)⟩
    · contradiction
  · rintro ⟨len,small,a,r,h,ha,ea,hr,er,trace,eq⟩
    obtain ⟨bound,rfl⟩ := (MessageHash.exact _ _).mp trace
    refine ⟨⟨⟨len,small⟩,bound⟩,?_⟩
    rw [EdDecode.canonical.mpr ⟨ha,EdPublic.representation.mp ea⟩,read_iff.mpr ⟨hr,er⟩]
    exact decide_eq_true ((equation ha r small _).mpr eq)

end SoraSwap.EdVerify
