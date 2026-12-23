/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignatureEncoding
import SoraSwap.AccountHeader

/-!
The five HTTP authentication headers in iroha_canonical_request_auth.py.
The target contains the normalized fields used by CanonicalRequest, after
method, URL, timestamp and nonce validation. The caller supplies the body
digest function and the observations of both signing processes. The proof
concerns constructed headers before transport. It does not identify the
account in JSON, certify Torii's address format or assume signature security.
-/
namespace SoraSwap.RequestSigning

open SigningFiles SigningBoundary SigningResult.Projection
open SigningKeys (digits)
open SigningKeys.Projection (decode parse)
open AccessLog.Projection (hex)

namespace Projection

structure Network where
  bytes : Bytes
  size : bytes.length = 32

def upper (x : Char) := ('0' ≤ x && x ≤ '9') || ('A' ≤ x && x ≤ 'F')

def bitStep (x : UInt16) : UInt16 :=
  if x &&& 0x8000 ≠ 0 then (x <<< 1) ^^^ 0x1021 else x <<< 1

def crcByte (state : UInt16) (x : Char) :=
  Nat.repeat bitStep 8 (state ^^^ (x.toNat.toUInt16 <<< 8))

def checksum (body : List Char) : List Char :=
  let crc := ("hash:".toList ++ body).foldl crcByte 0xFFFF
  digits true [(crc >>> 8).toUInt8, crc.toUInt8]

def format (body : List Char) := "hash:".toList ++ body ++ '#' :: checksum body

def network (text : String) : Option Network := do
  let body := (text.toList.drop 5).take 64
  if body.length = 64 ∧ body.all upper ∧ text.toList = format body then
    let bytes ← decode body
    if h : bytes.length = 32 then some ⟨bytes, h⟩ else none
  else none

structure Target where
  method : Bytes
  path : Bytes
  pairs : List CanonicalRequest.Pair
  body : Bytes
  timestamp : Nat
  nonce : Bytes

def request (n : Network) (t : Target) : CanonicalRequest.Request :=
  ⟨n.bytes, t.method, t.path, t.pairs, t.body, t.timestamp, t.nonce⟩

def message (sha : Bytes → Bytes) (literal : String) (t : Target) :=
  (network literal).map fun n => CanonicalRequest.signed sha (request n t)

structure Headers where
  account : String
  publicKey : String
  signature : String
  timestamp : Bytes
  nonce : Bytes

def account (raw : List Char) := AccountHeader.encode ((decode raw).getD [])

def build (sha : Bytes → Bytes) (tool : RunTool) (literal secret pub : String)
    (t : Target) : Option Headers := do
  let msg ← message sha literal t
  let sig ← (SigningKeys.Projection.sign SignatureEncoding.codec tool
    "canonical account request signing" secret (some pub) msg).toOption
  if sig = SignatureEncoding.encode (List.replicate 64 0) then none else
  let raw := (pub.toList.drop 6).map Char.toLower
  let key ← decode raw
  return ⟨account raw, SignatureEncoding.encode key, sig, CanonicalRequest.decimal t.timestamp, t.nonce⟩

end Projection

open Projection

private def digit (u : Bool) (i : Nat) := Char.ofNat (CanonicalRequest.digit u i).toNat

private theorem nibble {x : Char} {i : Nat} (valid : hex x = some i) :
    i < 16 ∧ x.toLower = digit false i ∧ (upper x → x = digit true i) := by
  have bound : x ≤ 'f' := by
    unfold hex at valid
    split at valid
    · rename_i h; exact Nat.le_trans (show x.toNat ≤ 57 from h.2) (by decide)
    split at valid
    · rename_i h; exact Nat.le_trans (show x.toNat ≤ 70 from h.2) (by decide)
    split at valid
    · grind
    · contradiction
  have small : x.toNat ≤ 102 := bound
  have table : ∀ j : Fin 103, let c := Char.ofNat j.val
      let m := (hex c).getD 0
      hex c = some m → m < 16 ∧ c.toLower = digit false m ∧ (upper c → c = digit true m) := by decide
  have result := table ⟨x.toNat, by omega⟩
  simp only [Char.ofNat_toNat, valid, Option.getD_some, forall_const] at result
  exact result

private theorem hex_text (xs : List Char) (bs : Bytes) (ok : decode xs = some bs) :
    xs.map Char.toLower = digits false bs ∧ (xs.all upper → xs = digits true bs) := by
  induction xs using decode.induct generalizing bs with
  | case1 => cases ok; exact ⟨rfl, fun _ => rfl⟩
  | case2 => cases ok
  | case3 x y xs ih =>
    rw [decode] at ok
    obtain ⟨i, hi, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j, lo, more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tail, read, done⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj done
    obtain ⟨ib, il, iu⟩ := nibble hi
    obtain ⟨jb, jl, ju⟩ := nibble lo
    have high : (16 * i + j).toUInt8.toNat / 16 = i := by simp; omega
    have low : (16 * i + j).toUInt8.toNat % 16 = j := by simp; omega
    have part (u : Bool) : digits u ((16 * i + j).toUInt8 :: tail) =
        digit u i :: digit u j :: digits u tail := by
      simp only [digits, digit, List.flatMap_cons, CanonicalRequest.hexPair, high, low,
        List.cons_append, List.nil_append, List.map_cons]
    obtain ⟨lower, higher⟩ := ih tail read
    constructor
    · simp only [part, List.map_cons, il, jl, lower]
    · intro letters
      simp only [List.all_cons, Bool.and_eq_true] at letters
      rw [part, ← iu letters.1, ← ju letters.2.1, ← higher letters.2.2]

private theorem uppercase (bs : Bytes) : (digits true bs).all upper := by
  have good : ∀ i : Fin 16, upper (digit true i.val) := by decide
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have := x.toNat_lt
    have hi : upper (digit true (x.toNat / 16)) := good ⟨_, by omega⟩
    have lo : upper (digit true (x.toNat % 16)) := good ⟨_, by omega⟩
    unfold digits at ih ⊢
    unfold digit at hi lo
    simp only [List.flatMap_cons, CanonicalRequest.hexPair, List.cons_append, List.nil_append,
      List.map_cons, List.all_cons, hi, lo, ih, Bool.and_true]

def identifier (n : Network) := String.ofList (format (digits true n.bytes))

/-- The checksum is part of the unique literal, even though the signing
    process receives only the decoded bytes. No CRC collision assumption. -/
theorem network_iff {s : String} {n : Network} : network s = some n ↔ s = identifier n := by
  constructor
  · intro ok
    unfold network at ok
    dsimp only at ok
    split at ok
    · rename_i guarded
      obtain ⟨bytes, read, more⟩ := Option.bind_eq_some_iff.mp ok
      split at more
      · cases more
        have same := (hex_text _ _ read).2 guarded.2.1
        have text := guarded.2.2
        rw [same] at text
        simpa only [String.ofList_toList, identifier] using congrArg String.ofList text
      · cases more
    · cases ok
  · rintro rfl
    obtain ⟨read, size⟩ := SigningKeys.decode_digits true n.bytes
    rw [n.size] at size
    have body : ((identifier n).toList.drop 5).take 64 = digits true n.bytes := by
      unfold identifier format
      rw [String.toList_ofList, List.append_assoc]
      have tag : "hash:".toList.length = 5 := rfl
      rw [← tag, List.drop_left, show 64 = (digits true n.bytes).length from size.symm,
        List.take_left]
    simp only [network, body, read, size, uppercase]
    simp [identifier, n.size]

theorem network_unique {x y : String} {n m : Network}
    (a : network x = some n) (b : network y = some m) :
    x = y ↔ n.bytes = m.bytes := by
  constructor
  · rintro rfl
    cases Option.some.inj (a.symm.trans b)
    rfl
  · intro h
    rw [network_iff.mp a, network_iff.mp b, identifier, identifier, h]

def Clean (t : Target) : Prop :=
  10 ∉ t.path ∧ ∀ b ∈ t.nonce, 33 ≤ b.toNat ∧ b.toNat ≤ 126

/-- Bind the full network literal and every normalized field at the input
    of the signing process. Two distinct bodies may have equal digests. -/
theorem message_iff {sha : Bytes → Bytes} {x y : String} {a b : Target} {p q : Bytes}
    (u : Clean a) (v : Clean b) (hx : message sha x a = some p) (hy : message sha y b = some q) :
    p = q ↔ x = y ∧ a.method = b.method ∧ a.path = b.path ∧ a.pairs = b.pairs ∧
      sha a.body = sha b.body ∧ a.timestamp = b.timestamp ∧ a.nonce = b.nonce := by
  obtain ⟨n, r, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨m, s, rfl⟩ := Option.map_eq_some_iff.mp hy
  have valid : CanonicalRequest.Valid (request n a) := ⟨n.size, u.1, u.2⟩
  have valid' : CanonicalRequest.Valid (request m b) := ⟨m.size, v.1, v.2⟩
  rw [network_unique r s]
  exact CanonicalRequest.signed_iff valid valid' sha

def fields (key : Seed) (raw : Bytes) (t : Target) : Headers :=
  ⟨account (digits false key.val), SignatureEncoding.encode key.val,
   SignatureEncoding.encode raw, CanonicalRequest.decimal t.timestamp, t.nonce⟩

variable {sha : Bytes → Bytes} {tool : RunTool} {literal secret pub : String}
  {t : Target} {h : Headers}

theorem normalized {pub : String} (pk : Seed) (key : parse .verification pub = some pk) :
    (pub.toList.drop 6).map Char.toLower = digits false pk.val :=
  (hex_text _ _ ((SigningKeys.parse_iff ..).mp key).2.2).1

theorem account_digits (pk : Bytes) :
    account (digits false pk) = AccountHeader.encode pk := by
  rw [account, (SigningKeys.decode_digits false pk).1, Option.getD_some]

/-- Account text, public key bytes and verification DER all use the same
    controller. Both subprocesses received the identical network-bound message. -/
theorem build_iff : build sha tool literal secret pub t = some h ↔
    ∃ msg sk pk raw err stdout stderr, message sha literal t = some msg ∧
      parse .secret secret = some sk ∧ parse .verification pub = some pk ∧
      tool [der sk, msg] = .exited 0 raw err ∧ raw.length = 64 ∧
      tool [publicDer pk, msg, raw] = .exited 0 stdout stderr ∧
      raw ≠ List.replicate 64 0 ∧ h = fields pk raw t := by
  have released (text : String) (msg : Bytes) :
      (SigningKeys.Projection.sign SignatureEncoding.codec tool
        "canonical account request signing" secret (some pub) msg).toOption = some text ↔
      ∃ sk pk raw err stdout stderr,
        parse .secret secret = some sk ∧ parse .verification pub = some pk ∧
        tool [der sk, msg] = .exited 0 raw err ∧ raw.length = 64 ∧
        text = SignatureEncoding.encode raw ∧
        tool [publicDer pk, msg, raw] = .exited 0 stdout stderr := by
    have toOption {a : Except String String} : a.toOption = some text ↔ a = .ok text := by
      cases a <;> simp [Except.toOption]
    rw [toOption, SignatureEncoding.released_iff]
    simp only [← SigningKeys.parsed_bytes, Option.getD_some, SignatureEncoding.candidate_iff, and_assoc]
  unfold build
  constructor
  · intro ok
    obtain ⟨msg, prepared, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨sig, signed, final⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨sk, pk, raw, err, stdout, stderr, a, b, made, size, rfl, verified⟩ :=
      (released sig msg).mp signed
    split at final
    · contradiction
    rename_i nonzero
    simp only [normalized pk b, (SigningKeys.decode_digits false pk.val).1] at final
    exact ⟨msg, sk, pk, raw, err, stdout, stderr, prepared, a, b, made, size, verified,
      (fun zero => nonzero (congrArg SignatureEncoding.encode zero)), (Option.some.inj final).symm⟩
  · rintro ⟨msg, sk, pk, raw, err, stdout, stderr, prepared, a, b, made, size, verified, nonzero, rfl⟩
    have signed := (released _ msg).mpr ⟨sk, pk, raw, err, stdout, stderr, a, b, made, size, rfl, verified⟩
    have distinct : SignatureEncoding.encode raw ≠ SignatureEncoding.encode (List.replicate 64 0) :=
      fun eq => nonzero (SignatureEncoding.encode_injective eq)
    refine Option.bind_eq_some_iff.mpr ⟨msg, prepared, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_, signed, ?_⟩
    simp only [ite_eq_right distinct, normalized pk b, (SigningKeys.decode_digits false pk.val).1]
    rfl

/-- Resolve the public DER and raw signature solely from the two wire
    encodings. A rejected candidate cannot appear in these fields through
    the modeled signing path. -/
theorem verified_headers (ok : build sha tool literal secret pub t = some h) :
    ∃ msg pk raw stdout stderr, message sha literal t = some msg ∧
      parse .verification pub = some pk ∧
      h.account = account (digits false pk.val) ∧
      SignatureEncoding.decode h.publicKey = some pk.val ∧
      SignatureEncoding.candidate h.signature = some raw ∧
      tool [publicDer pk, msg, raw] = .exited 0 stdout stderr := by
  obtain ⟨msg, _, pk, raw, _, stdout, stderr, m, _, k, _, len, v, _, rfl⟩ := build_iff.mp ok
  exact ⟨msg, pk, raw, stdout, stderr, m, k, rfl, SignatureEncoding.round_trip _,
    SignatureEncoding.candidate_iff.mpr ⟨len, rfl⟩, v⟩

/-- Both payloads are the exact padded Base64 representations of the
    verified bytes. Exclude an all-zero HTTP signature independently of the
    return code from the verifier. -/
theorem payloads (ok : build sha tool literal secret pub t = some h) :
    h.publicKey.length = 44 ∧ h.signature.length = 88 ∧
    ∃ key raw : Bytes, key.length = 32 ∧ raw.length = 64 ∧ raw ≠ List.replicate 64 (0 : UInt8) ∧
      h.publicKey = SignatureEncoding.encode key ∧ h.signature = SignatureEncoding.encode raw := by
  obtain ⟨_, _, pk, raw, _, _, _, _, _, _, _, size, _, nonzero, rfl⟩ := build_iff.mp ok
  refine ⟨?_, ?_, pk.val, raw, pk.property, size, nonzero, rfl, rfl⟩
  · exact (SignatureEncoding.shape _).1.trans (by rw [pk.property])
  · exact (SignatureEncoding.shape _).1.trans (by rw [size])

/-- A collision must involve precisely the two public keys on the wire. -/
def HeaderCollision (h g : Headers) : Prop :=
  ∃ a b : Seed, SignatureEncoding.decode h.publicKey = some a.val ∧
    SignatureEncoding.decode g.publicKey = some b.val ∧
    AccountHeader.preimage a.val ≠ AccountHeader.preimage b.val ∧
    AccountHeader.blake AccountHeader.personal (AccountHeader.preimage a.val) =
    AccountHeader.blake AccountHeader.personal (AccountHeader.preimage b.val)

theorem identity_or_collision {other : RunTool} {l s p : String} {u : Target} {g : Headers}
    (x : build sha tool literal secret pub t = some h)
    (y : build sha other l s p u = some g) :
    h.account = g.account ↔ h.publicKey = g.publicKey ∨ HeaderCollision h g := by
  obtain ⟨_, _, a, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := build_iff.mp x
  obtain ⟨_, _, b, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := build_iff.mp y
  simp only [fields, account_digits, AccountHeader.encode_iff, HeaderCollision,
    SignatureEncoding.round_trip, Option.some.injEq]
  constructor
  · intro eq
    by_cases same : a.val = b.val
    · exact .inl (congrArg SignatureEncoding.encode same)
    · exact .inr ⟨a, b, rfl, rfl, by
        intro e
        unfold AccountHeader.preimage at e
        exact same (List.append_cancel_left e), eq⟩
  · rintro (same | ⟨_, _, ha, hb, _, eq⟩)
    · rw [SignatureEncoding.encode_injective same]
    · rw [ha, hb]
      exact eq

theorem identity_iff {other : RunTool} {l s p : String} {u : Target} {g : Headers}
    (x : build sha tool literal secret pub t = some h)
    (y : build sha other l s p u = some g) (separated : ¬ HeaderCollision h g) :
    h.account = g.account ↔ h.publicKey = g.publicKey := by
  rw [identity_or_collision x y, or_iff_left separated]

end SoraSwap.RequestSigning
