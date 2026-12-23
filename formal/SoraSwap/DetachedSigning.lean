/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RequestSigning
import SoraSwap.Submission

/-!
Detached transaction bytes and both signature layers of contract submission.
The model projects away other rejecting gates (scope, simulation, fee,
local intent, time and transport). The original request and approved quote
come from these stages. JSON serialization, hashes, Python primitives and
the observations of each subprocess are inputs. No cryptographic assumptions
are needed for the byte and key equality statements.
-/
namespace SoraSwap.DetachedSigning

open SigningFiles SigningBoundary SigningResult.Projection
open SigningKeys.Projection (parse)
open SignatureEncoding (encode decode)
open RequestSigning.Projection (build message Headers Target)

namespace Projection

def dataChar (c : Char) :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
    ('0' ≤ c && c ≤ '9') || c == '+' || c == '/'

def tailOK : List Char → Bool
  | [] => true
  | c :: cs => if c = '=' then cs == [] || cs == ['='] else dataChar c && tailOK cs

def spelling (s : String) := s.toList.head?.any dataChar && tailOK s.toList

def bounded (maximum : Nat) (s : String) : Option Bytes := do
  if s.length > 4 * ((maximum + 2) / 3) ∨ !spelling s then none else
  let bs ← decode s
  if bs = [] ∨ bs.length > maximum ∨ encode bs ≠ s then none else some bs

def mark (bs : Bytes) : Bytes :=
  match bs.reverse with
  | [] => []
  | x :: xs => xs.reverse ++ [x ||| 1]

def digest (blake : Bytes → Bytes) (payload : Bytes) := mark (blake payload)

def limit : Nat := 16 * 1024 * 1024

def prepare (blake : Bytes → Bytes) (payload64 message64 : String) : Option (Bytes × Bytes) := do
  let payload ← bounded limit payload64
  let signing ← bounded 32 message64
  if signing.length ≠ 32 ∨ signing ≠ digest blake payload then none else some (payload, signing)

structure Call where
  original : Submission.Fields
  fee : String
  payload64 : String
  message64 : String
  secret : String
  pub : String
  network : String
  timestamp : Nat
  nonce : Bytes

def parts (i : Call) (sig : String) : Submission.Parts :=
  ⟨i.original, i.payload64, i.fee, String.ofList ((i.pub.toList.drop 6).map Char.toLower), sig⟩

def target (i : Call) (body : Bytes) : Target :=
  ⟨Submission.post, Submission.callPath, [], body, i.timestamp, i.nonce⟩

structure Wire where
  fields : Submission.Fields
  body : Bytes
  headers : Headers

def submit (blake sha : Bytes → Bytes) (json : Submission.Fields → Bytes)
    (tx http : RunTool) (i : Call) : Option Wire := do
  let (_, signing) ← prepare blake i.payload64 i.message64
  let sig ← (SigningKeys.Projection.sign SignatureEncoding.codec tx
    "detached transaction signing" i.secret (some i.pub) signing).toOption
  let fields := Submission.assemble (parts i sig)
  let body := json fields
  let headers ← build sha http i.network i.secret i.pub (target i body)
  return ⟨fields, body, headers⟩

end Projection

open Projection

private theorem digit_ok (n : Nat) :
    dataChar (SignatureEncoding.digit n) = true ∧ SignatureEncoding.digit n ≠ '=' := by
  have table : ∀ i : Fin 64, dataChar (SignatureEncoding.digit i.val) = true ∧
      SignatureEncoding.digit i.val ≠ '=' := by decide
  by_cases h : n < 64
  · exact table ⟨n,h⟩
  · rw [show SignatureEncoding.digit n = '/' by unfold SignatureEncoding.digit; grind]
    decide

private theorem spelling_ok (bs : Bytes) :
    tailOK (SignatureEncoding.emit bs) ∧ (bs ≠ [] → spelling (encode bs)) := by
  have alphabet (n : Nat) := (digit_ok n).1
  have clean (n : Nat) := (digit_ok n).2
  induction bs using SignatureEncoding.emit.induct with
  | case1 => simp [SignatureEncoding.emit, tailOK]
  | case2 x | case3 x _ =>
    simp [spelling, encode, SignatureEncoding.emit, tailOK, alphabet, clean]
  | case4 x y z bs ih =>
    simp [spelling, encode, SignatureEncoding.emit, tailOK, alphabet, clean, ih.1]

theorem bounded_iff {maximum : Nat} {s : String} {bs : Bytes} :
    bounded maximum s = some bs ↔ bs ≠ [] ∧ bs.length ≤ maximum ∧ s = encode bs := by
  constructor
  · intro ok
    unfold bounded at ok
    split at ok
    · cases ok
    obtain ⟨raw, _, out⟩ := Option.bind_eq_some_iff.mp ok
    split at out <;> grind
  · rintro ⟨nonempty, size, rfl⟩
    have allowed : ¬(encode bs).length > 4 * ((maximum + 2) / 3) := by
      rw [(SignatureEncoding.shape bs).1]
      omega
    simp [bounded, (spelling_ok bs).2 nonempty, allowed, SignatureEncoding.round_trip, nonempty,
      Nat.not_lt.mpr size]

variable {blake sha : Bytes → Bytes} {payload64 message64 : String} {payload signing : Bytes}

theorem prepare_iff : prepare blake payload64 message64 = some (payload, signing) ↔
    payload ≠ [] ∧ payload.length ≤ limit ∧ payload64 = encode payload ∧
    signing.length = 32 ∧ signing = digest blake payload ∧ message64 = encode signing := by
  unfold prepare
  constructor
  · intro ok
    obtain ⟨_, a, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, b, final⟩ := Option.bind_eq_some_iff.mp next
    rw [bounded_iff] at a b
    split at final <;> grind
  · rintro ⟨nonempty, size, rfl, length, good, rfl⟩
    have x : bounded limit (encode payload) = some payload := bounded_iff.mpr ⟨nonempty, size, rfl⟩
    have y : bounded 32 (encode signing) = some signing :=
      bounded_iff.mpr ⟨by intro nil; simp [nil] at length, Nat.le_of_eq length, rfl⟩
    simp [x, y, length]
    exact good

set_option maxRecDepth 2048 in
private theorem last_bit (x : UInt8) :
    (x ||| 1).toNat = (x.toNat / 2) * 2 + 1 := by
  have table : ∀ i : Fin 256, (i.val.toUInt8 ||| 1).toNat = (i.val / 2) * 2 + 1 := by decide
  simpa using table ⟨x.toNat, x.toNat_lt⟩

def LastBit (x y : Bytes) : Prop :=
  ∃ front : Bytes, ∃ a b : UInt8, x = front ++ [a] ∧ y = front ++ [b] ∧
    a ≠ b ∧ a.toNat / 2 = b.toNat / 2

/-- Iroha forces the final low bit to one. The remaining bits are intact. -/
theorem mark_iff {x y : Bytes} : mark x = mark y ↔ x = y ∨ LastBit x y := by
  constructor
  · intro same
    unfold mark at same
    cases hx : x.reverse with
    | nil =>
      rw [hx] at same
      cases hy : y.reverse with
      | nil => exact .inl (List.reverse_inj.mp (hx.trans hy.symm))
      | cons => simp [hy] at same
    | cons a xs =>
      rw [hx] at same
      cases hy : y.reverse with
      | nil => simp [hy] at same
      | cons b ys =>
        rw [hy] at same
        have rev := congrArg List.reverse same
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.reverse_reverse, List.cons_append, List.cons.injEq] at rev
        obtain ⟨bits, rfl⟩ := rev
        by_cases eq : a = b
        · rw [eq] at hx
          exact .inl (List.reverse_inj.mp (hx.trans hy.symm))
        right
        have hi := congrArg UInt8.toNat bits
        rw [last_bit, last_bit] at hi
        exact ⟨xs.reverse, a, b, by simpa using congrArg List.reverse hx,
          by simpa using congrArg List.reverse hy, eq, by omega⟩
  · rintro (rfl | ⟨front, a, b, rfl, rfl, _, same⟩)
    · rfl
    have sameByte : a ||| 1 = b ||| 1 :=
      UInt8.toNat_inj.mp (by rw [last_bit, last_bit, same])
    simp [mark, sameByte]

def Attested (tool : RunTool) (sk pk : Seed) (msg : Bytes) (sig : String) : Prop :=
  ∃ raw err out status,
    tool [der sk, msg] = .exited 0 raw err ∧
    SignatureEncoding.candidate sig = some raw ∧
    tool [publicDer pk, msg, raw] = .exited 0 out status

structure Linked (blake sha : Bytes → Bytes) (json : Submission.Fields → Bytes)
    (tx http : RunTool) (i : Call) (w : Wire) (sk pk : Seed) (payload signing outer : Bytes)
    (keyHex sig : String) : Prop where
  secret : parse .secret i.secret = some sk
  publicKey : parse .verification i.pub = some pk
  payloadSize : payload ≠ [] ∧ payload.length ≤ limit
  payloadText : i.payload64 = encode payload
  messageText : i.message64 = encode signing
  computed : signing = digest blake payload
  size : signing.length = 32
  original : ∀ name, name ∉ ["transaction_payload_b64", "fee_payment", "public_key_hex", "signature_b64"] →
    w.fields name = i.original name
  sent : w.fields "transaction_payload_b64" = some (encode payload)
  quote : w.fields "fee_payment" = some i.fee
  keyField : w.fields "public_key_hex" = some keyHex
  controller : SigningKeys.Projection.decode keyHex.toList = some pk.val
  signature : w.fields "signature_b64" = some sig
  transaction : Attested tx sk pk signing sig
  serialized : w.body = json w.fields
  request : message sha i.network (target i w.body) = some outer
  separated : signing ≠ outer
  header : SignatureEncoding.decode w.headers.publicKey = some pk.val
  account : w.headers.account = RequestSigning.Projection.account (SigningKeys.digits false pk.val)
  authentication : Attested http sk pk outer w.headers.signature

/-- The same parsed key bytes serve both local signatures. Their message
    inputs differ. Both signatures and the two public-key representations
    refer to the fields used for this particular submission. -/
theorem linked {json : Submission.Fields → Bytes} {tx http : RunTool} {i : Call} {w : Wire}
    (ok : submit blake sha json tx http i = some w) :
    ∃ sk pk bs inner outer keyHex sig, Linked blake sha json tx http i w sk pk bs inner outer keyHex sig := by
  unfold submit at ok
  obtain ⟨⟨bs, inner⟩, prep, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨nonempty, boundedSize, text, size, signed, msgText⟩ := prepare_iff.mp prep
  obtain ⟨sig, result, rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨h, made, final⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj final
  have unpack {a : Except String String} (pass : a.toOption = some sig) : a = .ok sig := by
    cases a <;> simp_all only [Except.toOption, Option.some.injEq, reduceCtorEq]
  have txResult := SignatureEncoding.released_iff.mp (unpack result)
  simp only [← SigningKeys.parsed_bytes, Option.getD_some] at txResult
  obtain ⟨sk, pk, raw, err, out, status, secret, publicKey, signPass, candidate, verifyPass⟩ := txResult
  obtain ⟨outer, sk', pk', wireSig, e, stdout, stderr, prepared, skMatch, pkMatch, httpSign, len,
    httpVerify, _, rfl⟩ := RequestSigning.build_iff.mp made
  cases Option.some.inj (skMatch.symm.trans secret)
  cases Option.some.inj (pkMatch.symm.trans publicKey)
  obtain ⟨payloadField, feeField, keyField, sigField⟩ := Submission.overwrite (parts i sig)
  have separation : inner ≠ outer := by
    obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp prepared
    intro same
    have large := Protocol.separate_domains n.bytes
      (CanonicalRequest.target (RequestSigning.Projection.request n
        (target i (json (Submission.assemble (parts i sig))))) (sha (json (Submission.assemble (parts i sig)))))
      n.size
    rw [same] at size
    exact Nat.lt_irrefl _ (lt_of_lt_of_eq large size)
  refine ⟨_, _, bs, inner, outer, (parts i sig).publicHex, sig, secret, publicKey,
    ⟨nonempty, boundedSize⟩, text, msgText, signed, size, Submission.unchanged _,
    payloadField.trans (congrArg some text), feeField, keyField, ?_, sigField,
    ⟨raw, err, out, status, signPass, candidate, verifyPass⟩, rfl, prepared, separation,
    SignatureEncoding.round_trip _, rfl, wireSig, e, stdout, stderr, httpSign,
    SignatureEncoding.candidate_iff.mpr ⟨len, rfl⟩, httpVerify⟩
  simp only [parts, String.toList_ofList, SigningKeys.decode_lower]
  exact ((SigningKeys.parse_iff ..).mp publicKey).2.2

/-- Caller-supplied publication data. The original request includes every
field passed through to the wire. Its contents must already be public. -/
structure Visible where
  original : Submission.Fields
  payload64 : String
  fee : String
  key : List Char
  timestamp : Nat
  nonce : Bytes

def visible (i : Call) : Visible :=
  ⟨i.original, i.payload64, i.fee, (i.pub.toList.drop 6).map Char.toLower, i.timestamp, i.nonce⟩

def signatures (w : Wire) : String × String :=
  ⟨(w.fields "signature_b64").getD "", w.headers.signature⟩

/-- Does not consult any signing key, tool transcript or signing message. -/
def publish (json : Submission.Fields → Bytes) (v : Visible) (sigs : String × String) : Wire :=
  let fields := Submission.assemble ⟨v.original, v.payload64, v.fee, String.ofList v.key, sigs.1⟩
  let pk := (SigningKeys.Projection.decode v.key).getD []
  ⟨fields, json fields, RequestSigning.Projection.account v.key, encode pk, sigs.2,
    CanonicalRequest.decimal v.timestamp, v.nonce⟩

/-- Reconstruction from exactly the public parameters and the two disclosed
signatures holds even for uninterpreted signing, verification and hashes. -/
theorem reconstruct {json : Submission.Fields → Bytes} {tx http : RunTool} {i : Call} {w : Wire}
    (ok : submit blake sha json tx http i = some w) :
    w = publish json (visible i) (signatures w) := by
  unfold submit at ok
  obtain ⟨⟨_, _⟩, _, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sig, _, rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨h, made, final⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj final
  unfold build at made
  obtain ⟨_, _, signed⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, _, encoded⟩ := Option.bind_eq_some_iff.mp signed
  split at encoded
  · contradiction
  obtain ⟨_, read, last⟩ := Option.bind_eq_some_iff.mp encoded
  cases Option.some.inj last
  simp only [publish, visible, read, Option.getD_some]
  rfl

/-- Noninterference modulo the two deliberately released signatures.
This compares successful submissions only. Success, timing and the
signatures themselves are not hidden from the recipient. -/
theorem wire_iff {json : Submission.Fields → Bytes} {tx http tx' http' : RunTool}
    {i j : Call} {w v : Wire} {blake' sha' : Bytes → Bytes}
    (left : submit blake sha json tx http i = some w)
    (right : submit blake' sha' json tx' http' j = some v)
    (same : visible i = visible j) : w = v ↔ signatures w = signatures v := by
  refine ⟨congrArg signatures, fun releases => ?_⟩
  calc
    w = publish json (visible i) (signatures w) := reconstruct left
    _ = publish json (visible j) (signatures v) := by rw [same, releases]
    _ = v := (reconstruct right).symm

theorem change_secret (i : Call) (secret : String) :
    visible {i with secret := secret} = visible i := rfl

end SoraSwap.DetachedSigning
