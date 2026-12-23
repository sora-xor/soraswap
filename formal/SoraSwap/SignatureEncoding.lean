/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningKeys

/-!
Padded standard Base64 for the local Ed25519 signer. Split each triple into
four six-bit indices. Short blocks zero-fill the unused bits. Verification
requires exactly 64 bytes and exact re-encoding. The proof uses no assumption
about the decoder on alternate spellings. Correspondence of the Python
primitives on canonical strings remains a runtime assumption.
-/
namespace SoraSwap.SignatureEncoding

open SigningFiles SigningBoundary SigningResult.Projection

def digit (i : Nat) : Char :=
  if i < 26 then Char.ofNat (65 + i)
  else if i < 52 then Char.ofNat (71 + i)
  else if i < 62 then Char.ofNat (i - 4)
  else if i = 62 then '+' else '/'

def value (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 71)
  else if 48 ≤ n ∧ n ≤ 57 then some (n + 4)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

private def a (x : UInt8) := x.toNat / 4
private def b (x y : UInt8) := x.toNat % 4 * 16 + y.toNat / 16
private def c (y z : UInt8) := y.toNat % 16 * 4 + z.toNat / 64
private def d (z : UInt8) := z.toNat % 64

def emit : Bytes → List Char
  | [] => []
  | [x] => [digit (a x), digit (b x 0), '=', '=']
  | [x,y] => [digit (a x), digit (b x y), digit (c y 0), '=']
  | x :: y :: z :: rest =>
    digit (a x) :: digit (b x y) :: digit (c y z) :: digit (d z) :: emit rest

private def first (i j : Nat) := (i * 4 + j / 16).toUInt8
private def second (j k : Nat) := (j % 16 * 16 + k / 4).toUInt8
private def third (k l : Nat) := (k % 4 * 64 + l).toUInt8

def readBlocks : List Char → Option Bytes
  | [] => some []
  | w :: x :: y :: z :: rest => do
    let i ← value w
    let j ← value x
    if y = '=' then
      if z = '=' ∧ rest = [] then some [first i j] else none
    else
      let k ← value y
      if z = '=' then
        if rest = [] then some [first i j, second j k] else none
      else
        let l ← value z
        let tail ← readBlocks rest
        return first i j :: second j k :: third k l :: tail
  | _ => none

def encode (bs : Bytes) := String.ofList (emit bs)
def decode (s : String) := readBlocks s.toList
def codec : Codec := ⟨encode, decode⟩

private theorem alphabet (i : Nat) (h : i < 64) :
    value (digit i) = some i ∧ digit i ≠ '=' := by
  have table : ∀ j : Fin 64, value (digit j.val) = some j.val ∧ digit j.val ≠ '=' := by decide
  exact table ⟨i, h⟩

private theorem a_ok (x : UInt8) : value (digit (a x)) = some (a x) ∧ digit (a x) ≠ '=' :=
  alphabet _ (by have := x.toNat_lt; unfold a; omega)
private theorem b_ok (x y : UInt8) : value (digit (b x y)) = some (b x y) ∧ digit (b x y) ≠ '=' :=
  alphabet _ (by have := y.toNat_lt; unfold b; omega)
private theorem c_ok (y z : UInt8) : value (digit (c y z)) = some (c y z) ∧ digit (c y z) ≠ '=' :=
  alphabet _ (by have := z.toNat_lt; unfold c; omega)
private theorem d_ok (z : UInt8) : value (digit (d z)) = some (d z) ∧ digit (d z) ≠ '=' :=
  alphabet _ (by unfold d; omega)

private theorem left (x y : UInt8) : first (a x) (b x y) = x := by
  have := y.toNat_lt
  have hx := x.toNat_lt
  apply UInt8.toNat_inj.mp
  simp [first, a, b]
  omega

private theorem middle (x y z : UInt8) : second (b x y) (c y z) = y := by
  have := z.toNat_lt
  have hy := y.toNat_lt
  apply UInt8.toNat_inj.mp
  simp [second, b, c]
  omega

private theorem right (y z : UInt8) : third (c y z) (d z) = z := by
  have hz := z.toNat_lt
  apply UInt8.toNat_inj.mp
  simp [third, c, d]
  omega

theorem round_trip (bs : Bytes) : decode (encode bs) = some bs := by
  suffices readBlocks (emit bs) = some bs by simpa [decode, encode]
  induction bs using emit.induct with
  | case1 => rfl
  | case2 x => simp [emit, readBlocks, (a_ok x).1, (b_ok x 0).1, left]
  | case3 x y => simp [emit, readBlocks, (a_ok x).1, (b_ok x y).1, (c_ok y 0).1,
      (c_ok y 0).2, left, middle]
  | case4 x y z xs ih => simp [emit, readBlocks, (a_ok x).1, (b_ok x y).1, (c_ok y z).1,
      (d_ok z).1, (c_ok y z).2, (d_ok z).2, ih, left, middle, right]

theorem encode_injective {xs ys : Bytes} (same : encode xs = encode ys) : xs = ys :=
  Option.some.inj (by rw [← round_trip xs, same, round_trip])

def padding (n : Nat) : List Char :=
  match n % 3 with
  | 0 => []
  | 1 => ['=', '=']
  | _ => ['=']

/-- The suffix accounts for every padding character, including for the empty input. -/
theorem shape (bs : Bytes) :
    (encode bs).length = 4 * ((bs.length + 2) / 3) ∧
    ∃ body, (encode bs).toList = body ++ padding bs.length ∧ '=' ∉ body := by
  simp only [encode, String.toList_ofList, String.length_ofList]
  induction bs using emit.induct with
  | case1 => exact ⟨rfl, [], rfl, by simp⟩
  | case2 x =>
    rw [emit]
    exact ⟨by simp, [digit (a x), digit (b x 0)], by simp [padding], by
      simp [(a_ok x).2.symm, (b_ok x 0).2.symm]⟩
  | case3 x y =>
    rw [emit]
    exact ⟨by simp, [digit (a x), digit (b x y), digit (c y 0)], by simp [padding], by
      simp [(a_ok x).2.symm, (b_ok x y).2.symm, (c_ok y 0).2.symm]⟩
  | case4 x y z xs ih =>
    obtain ⟨size, rest, eq, plain⟩ := ih
    refine ⟨?_, digit (a x) :: digit (b x y) :: digit (c y z) :: digit (d z) :: rest, ?_, ?_⟩
    · simp only [emit, List.length_cons]
      omega
    · have shift : padding (xs.length + 1 + 1 + 1) = padding xs.length := by
        unfold padding
        rw [show (xs.length + 1 + 1 + 1) % 3 = xs.length % 3 by omega]
      simp only [emit, List.length_cons, List.cons_append, eq, shift]
    · simp [(a_ok x).2.symm, (b_ok x y).2.symm, (c_ok y z).2.symm, (d_ok z).2.symm, plain]

/-- Composite length and re-encoding gate used before key lookup. -/
def candidate (s : String) : Option Bytes := do
  let raw ← decode s
  if raw.length ≠ 64 ∨ encode raw ≠ s then none else some raw

theorem candidate_iff {s : String} {bs : Bytes} :
    candidate s = some bs ↔ bs.length = 64 ∧ s = encode bs := by
  constructor
  · intro ok
    obtain ⟨raw, _, pass⟩ := Option.bind_eq_some_iff.mp ok
    split at pass <;> grind
  · rintro ⟨size, rfl⟩
    simp [candidate, round_trip, size]

variable {tool : RunTool} {ctx secret text : String} {pub : Option String}
  {pk : Option Seed} {msg : Bytes}

private theorem reject {v : Codec} (bad : ¬∃ bs, bs.length = 64 ∧ text = v.encode bs) :
    verify v tool pk msg text = .ok false := by
  unfold verify
  split
  · rfl
  rename_i raw _
  rw [ite_eq_left (show raw.length ≠ 64 ∨ v.encode raw ≠ text from by grind)]

/-- Even error results agree when the Python decoder and the Lean decoder
    agree on canonical encodings of signatures. Other inputs may parse
    differently before the re-encoding check. -/
theorem decoder_independent (other : String → Option Bytes)
    (ok : ∀ bs : Bytes, bs.length = 64 → other (encode bs) = some bs) :
    verify ⟨encode, other⟩ tool pk msg text = verify codec tool pk msg text := by
  by_cases good : ∃ bs : Bytes, bs.length = 64 ∧ text = encode bs
  · obtain ⟨bs, size, rfl⟩ := good
    simp [verify, codec, ok bs size, round_trip, size]
  · exact (reject good).trans (reject good).symm

theorem verified_iff :
    verify codec tool pk msg text = .ok true ↔
    ∃ k raw stdout stderr, pk = some k ∧ candidate text = some raw ∧
      tool [publicDer k, msg, raw] = .exited 0 stdout stderr := by
  rw [SigningResult.verified_iff (c := codec) round_trip]
  simp only [codec, candidate_iff, and_assoc]

theorem released_iff :
    SigningKeys.Projection.sign codec tool ctx secret pub msg = .ok text ↔
    ∃ key publicKey raw err stdout stderr,
      (SigningKeys.Matches .secret secret ∧ SigningKeys.Projection.decode (secret.toList.drop 6) = some key.val) ∧
      (SigningKeys.Matches .verification (pub.getD "") ∧
        SigningKeys.Projection.decode ((pub.getD "").toList.drop 6) = some publicKey.val) ∧
      tool [der key, msg] = .exited 0 raw err ∧ candidate text = some raw ∧
      tool [publicDer publicKey, msg, raw] = .exited 0 stdout stderr := by
  rw [SigningKeys.decoded_release_iff (codec := codec) round_trip]
  simp only [codec, candidate_iff]
  simp only [and_assoc, and_left_comm, and_comm]

theorem released_shape (ok : SigningKeys.Projection.sign codec tool ctx secret pub msg = .ok text) :
    text.length = 88 ∧ ∃ body, text.toList = body ++ ['=', '='] ∧ '=' ∉ body := by
  obtain ⟨_, _, raw, _, _, _, _, _, _, accepted, _⟩ := released_iff.mp ok
  obtain ⟨size, rfl⟩ := candidate_iff.mp accepted
  have h := shape raw
  rw [size] at h
  exact h

end SoraSwap.SignatureEncoding
