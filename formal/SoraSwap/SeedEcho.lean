/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OutputEscapes
import SoraSwap.SignatureEncoding

/-!
The CLI may encounter a signing key without its multihash tag. Use the
signer's parser and private DER envelope and the standard Base64 encoder.
The scan operates on bytes and folds only ASCII uppercase letters.
-/
namespace SoraSwap.SeedEcho
open Privacy (Bytes)
open SigningBoundary (Seed der)

namespace Projection

def lower (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then (b.toNat + 32).toUInt8 else b

def base64 (bs : Bytes) :=
  (SignatureEncoding.encode bs).toList.map fun c => c.toNat.toUInt8

def found (key : Seed) (bs : Bytes) :=
  decide (List.IsInfix key.val bs) ||
  decide (List.IsInfix (base64 key.val).dropLast bs) ||
  decide (List.IsInfix (base64 (der key)) bs) ||
  decide (List.IsInfix (CanonicalRequest.hex key.val) (bs.map lower))

def clean (tokens : List String) (raw : Bytes) :=
  let decoded := OutputEscapes.decode raw
  !(tokens.filterMap (SigningKeys.Projection.parse .secret)).any fun key =>
    found key raw || found key decoded

end Projection

open Projection
variable {key : Seed} {raw part : Bytes} {tokens : List String}

/-- Mixed case is chosen independently for each nibble. -/
inductive Hex : Bytes → Bytes → Prop where
  | nil : Hex [] []
  | pair {a b : UInt8} {m n : Nat} {rest payload : Bytes} :
      OutputEscapes.digit a = some m → OutputEscapes.digit b = some n →
      Hex rest payload → Hex (a :: b :: rest) ((16*m + n).toUInt8 :: payload)

private theorem nibble {b : UInt8} {n : Nat} (ok : OutputEscapes.digit b = some n) :
    n < 16 ∧ lower b = CanonicalRequest.digit false n := by
  unfold OutputEscapes.digit at ok
  dsimp at ok
  unfold lower CanonicalRequest.digit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  repeat' split at ok
  all_goals simp at ok
  all_goals
    refine ⟨by omega, UInt8.toNat_inj.mp ?_⟩
    split <;> split <;> simp <;> omega

theorem normalize {writing payload : Bytes} (ok : Hex writing payload) :
    writing.map lower = CanonicalRequest.hex payload := by
  induction ok with
  | nil => rfl
  | @pair a b m n _ _ first second _ tail =>
    obtain ⟨hi,ha⟩ := nibble first
    obtain ⟨lo,hb⟩ := nibble second
    have value : (16*m + n).toUInt8.toNat = 16*m + n := by simp; omega
    unfold CanonicalRequest.hex at *
    simp only [List.map_cons, tail, ha, hb, List.flatMap_cons, CanonicalRequest.hexPair, value,
      show (16*m + n) / 16 = m by omega, show (16*m + n) % 16 = n by omega]
    rfl

/-- A seed has exactly one padding character, so detecting the unpadded
    prefix excludes both forms without losing any payload bits. -/
theorem padding (k : Seed) :
    base64 k.val = (base64 k.val).dropLast ++ [61] ∧
    (base64 k.val).dropLast.length = 43 := by
  obtain ⟨size, body, enc, _⟩ := SignatureEncoding.shape k.val
  rw [k.property] at size enc
  change _ = body ++ ['='] at enc
  have count := congrArg List.length enc
  change (SignatureEncoding.encode k.val).length = 44 at size
  simp only [List.length_append, List.length_cons, List.length_nil, String.length_toList, size] at count
  simp [base64, enc]
  omega

def Safe (k : Seed) (bs : Bytes) : Prop :=
  ¬ List.IsInfix k.val bs ∧
  ¬ List.IsInfix (base64 k.val).dropLast bs ∧
  ¬ List.IsInfix (base64 (der k)) bs ∧
  ¬ List.IsInfix (CanonicalRequest.hex k.val) (bs.map lower)

theorem excluded (k : Seed) (bs : Bytes) : found k bs = false ↔ Safe k bs := by
  simp [found, Safe, and_assoc]

theorem clean_iff : clean tokens raw = true ↔
    ∀ token ∈ tokens, ∀ k, SigningKeys.Projection.parse .secret token = some k →
      Safe k raw ∧ Safe k (OutputEscapes.decode raw) := by
  simp only [clean, Bool.not_eq_true', List.any_eq_false, List.mem_filterMap,
    Bool.or_eq_true, not_or, Bool.not_eq_true, excluded]
  constructor
  · exact fun h token mem k parse => h k ⟨token,mem,parse⟩
  · rintro h k ⟨token,mem,parse⟩
    exact h token mem k parse

theorem Safe.substream (safe : Safe key raw) (inside : List.IsInfix part raw) : Safe key part :=
  ⟨fun h => safe.1 (h.trans inside), fun h => safe.2.1 (h.trans inside),
    fun h => safe.2.2.1 (h.trans inside),
    fun h => safe.2.2.2 (h.trans (inside.map lower))⟩

theorem Safe.hex (safe : Safe key raw) (spelling : Hex part key.val) :
    ¬ List.IsInfix part raw := by
  intro present
  apply safe.2.2.2
  rw [← normalize spelling]
  exact present.map lower

theorem Safe.padded (safe : Safe key raw) : ¬ List.IsInfix (base64 key.val) raw :=
  fun present => safe.2.1 ((List.dropLast_prefix _).isInfix.trans present)

theorem Safe.private_der (safe : Safe key raw) : ¬ List.IsInfix (der key) raw :=
  fun present => safe.1 (List.IsInfix.trans ⟨_,[],by rw [List.append_nil, der]⟩ present)

end SoraSwap.SeedEcho
