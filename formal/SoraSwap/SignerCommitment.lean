/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DetachedSigning

/-!
A frozen signer and the native verifier may read different files. Compare
the public keys via the single-key account that both select. Assume faithful
account parsing, CLI conversion, algorithm-to-curve mapping, and a common
personalized digest implementation. The digest below is an arbitrary
function. No injectivity of a cryptographic primitive is built in.
-/
namespace SoraSwap.SignerCommitment

open SigningFiles SigningBoundary

namespace Projection

structure Key where
  curve : UInt8
  payload : Bytes
  deriving DecidableEq

abbrev Hash := Bytes → Bytes → Bytes

def ed (key : Seed) : Key := ⟨1, key.val⟩

def frame (key : Key) : Option Bytes :=
  let n := key.payload.length
  if n ≤ 255 then some ([4, 0, key.curve, n.toUInt8] ++ key.payload)
  else if n ≤ 65535 then
    some ([4, 2, key.curve, (n / 256).toUInt8, n.toUInt8] ++ key.payload)
  else none

def digest (hash : Hash) (input : Bytes) :=
  hash "iroha:acct:id:v1".toUTF8.data.toList input

def account (hash : Hash) (key : Key) : Option Bytes :=
  (frame key).map fun input => [4, key.curve] ++ digest hash input

def binds (hash : Hash) (parsed : Option Bytes) (borrowed : Option Key) : Bool :=
  match parsed, borrowed with
  | some id, some key => id.head? == some 4 && account hash key == some id
  | _, _ => false

end Projection

open Projection

variable {a b : Key} {hash : Hash} {x : Bytes}

/-- Recovering a key does not rely on the digest or on trusting its
    embedded length. The two encodings have disjoint controller tags. -/
theorem frame_injective (lhs : frame a = some x) (rhs : frame b = some x) : a = b := by
  cases a with
  | mk u xs =>
    cases b with
    | mk v ys =>
      simp only [frame] at lhs rhs
      split at lhs <;> split at rhs <;> grind

theorem frame_exists (key : Key) : (frame key).isSome ↔ key.payload.length ≤ 65535 := by
  simp only [frame]
  split
  · simp; omega
  · split <;> simp_all

/-- The address uses the 32-byte verification key. The bytes of the
    configured multihash prefix are excluded from the preimage. -/
theorem ed_frame (pk : Seed) : frame (ed pk) = some ([4, 0, 1, 32] ++ pk.val) := by
  simp [ed, frame, pk.property]

theorem id_size (size : ∀ input, (digest hash input).length = 48)
    (made : account hash a = some x) : x.length = 50 := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp made
  simp [size]

/-- Any distinct keys for one accepted ID give two distinct framed
    preimages with the same personalized digest, on the same curve. -/
def Collision (hash : Hash) (a b : Key) : Prop :=
  ∃ u v, frame a = some u ∧ frame b = some v ∧ u ≠ v ∧ digest hash u = digest hash v

theorem agreement (first : account hash a = some x) (second : account hash b = some x) :
    a.curve = b.curve ∧ (a = b ∨ Collision hash a b) := by
  obtain ⟨u, left, rfl⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨v, right, eq⟩ := Option.map_eq_some_iff.mp second
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at eq
  refine ⟨eq.1.symm, ?_⟩
  by_cases same : u = v
  · exact .inl (frame_injective left (right.trans (congrArg some same.symm)))
  · exact .inr ⟨u, v, left, right, same, eq.2.symm⟩

theorem bound_iff {parsed : Option Bytes} {borrowed : Option Key} :
    binds hash parsed borrowed = true ↔ ∃ k id, borrowed = some k ∧ parsed = some id ∧
      account hash k = some id := by
  cases parsed <;> cases borrowed <;> simp [binds]
  intro made
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp made
  rfl

theorem accepts_ed (pk : Seed) (hash : Hash) :
    binds hash (account hash (ed pk)) (some (ed pk)) = true := by
  simp [binds, account, ed_frame]

/-- A deliberately constant model digest demonstrates why the collision
    alternative cannot be discarded for arbitrary digest functions. -/
theorem need_separation :
    ∃ hash : Hash, ∃ a b : Seed, a ≠ b ∧
      binds hash (account hash (ed a)) (some (ed b)) = true ∧ Collision hash (ed a) (ed b) := by
  let a : Seed := ⟨List.replicate 32 0, by simp⟩
  let b : Seed := ⟨List.replicate 32 1, by simp⟩
  let hash : Hash := fun _ _ => List.replicate 48 0
  refine ⟨hash, a, b, by decide +kernel, by decide +kernel, _, _, ed_frame a, ed_frame b, ?_, rfl⟩
  decide +kernel

/-- Parse the authority text from each side independently. The equality
    of the authorities follows from the exercised intent gates. -/
theorem selected {txHash : Bytes → Bytes} (e : Protocol.Exchange txHash)
    (resolve : String → Option Bytes) (pk : Seed) (borrowed : Option Key)
    (cli : resolve e.draft.scope.account = account hash (ed pk))
    (native : e.keyBound = binds hash (resolve e.selected) borrowed) :
    e.draft.scope.network = e.nativeNetwork ∧
    e.draft.outbound = e.selected ∧
    ∃ key, borrowed = some key ∧ key.curve = 1 ∧
      (key = ed pk ∨ Collision hash (ed pk) key) := by
  obtain ⟨_, same, network, bound, _⟩ := Privacy.intent_before_signature txHash e.draft
    e.size e.selected e.nativeNetwork e.code e.artifact e.canonical e.arguments
    (txHash e.localPayload) e.keyBound e.feeValid e.native e.reached
  obtain ⟨_, _, _, _, _, _, _, _, _, _, outbound⟩ :=
    (Privacy.reaches_signing txHash e.draft).mp e.reached
  rw [native] at bound
  obtain ⟨key, id, keyOK, found, derived⟩ := bound_iff.mp bound
  have matched := agreement (cli.symm.trans ((congrArg resolve same).trans found)) derived
  exact ⟨network, outbound.trans same, key, keyOK, matched.1.symm, matched.2.imp_left Eq.symm⟩

open DetachedSigning.Projection (Call Wire submit)
open SigningResult.Projection (RunTool)
open SigningKeys.Projection (parse)

/-- The four frozen fields used at both signing stages. -/
structure Binding where
  secret : String
  publicKey : String
  authority : String
  network : String

variable {blake sha : Bytes → Bytes} {json : Submission.Fields → Bytes}
  {tx http : RunTool} {i : Call} {wire : Wire}

abbrev Exchange (blake : Bytes → Bytes) :=
  Protocol.Exchange (DetachedSigning.Projection.digest blake)

/-- A run of the two projections on the same call. The CLI derives the
    configured account from the parsed public key, and the native policy
    reads its own key. Neither file identity nor key equality between
    the two reads is a premise. -/
structure Inputs (e : Exchange blake) (i : Call) (hash : Hash)
    (resolve : String → Option Bytes) (borrowed : Option Key) : Prop where
  network : i.network = e.draft.scope.network
  authority : i.original "authority" = some e.draft.outbound
  payload : i.payload64 = SignatureEncoding.encode e.draft.payload
  signing : i.message64 = SignatureEncoding.encode e.draft.signingMessage
  cli : ∀ pk, parse .verification i.pub = some pk →
    resolve e.draft.scope.account = account hash (ed pk)
  native : e.keyBound = binds hash (resolve e.selected) borrowed

variable {e : Exchange blake} {resolve : String → Option Bytes} {borrowed : Option Key}

/-- The body, HTTP headers and both verification calls use the same
    public bytes. Any distinct native key would witness a collision for
    those specific inputs. This does not assert cryptographic soundness. -/
theorem wire_keys (inputs : Inputs e i hash resolve borrowed)
    (sent : submit blake sha json tx http i = some wire) :
    wire.fields "authority" = some e.selected ∧ i.network = e.nativeNetwork ∧
    ∃ sk pk outer keyHex sig key,
      DetachedSigning.Linked blake sha json tx http i wire sk pk
        e.draft.payload e.draft.signingMessage outer keyHex sig ∧
      borrowed = some key ∧ key.curve = 1 ∧
      (key = ed pk ∨ Collision hash (ed pk) key) := by
  obtain ⟨sk, pk, payload, signing, outer, keyHex, sig, link⟩ := DetachedSigning.linked sent
  obtain ⟨network, outbound, key, loaded, curve, same⟩ :=
    selected e resolve pk borrowed (inputs.cli pk link.publicKey) inputs.native
  have message := SignatureEncoding.encode_injective (link.messageText.symm.trans inputs.signing)
  have bytes := SignatureEncoding.encode_injective (link.payloadText.symm.trans inputs.payload)
  subst signing payload
  refine ⟨?_, inputs.network.trans network, sk, pk, outer, keyHex, sig, key, link,
    loaded, curve, same⟩
  exact (link.original "authority" (by decide)).trans
    (inputs.authority.trans (congrArg some outbound))

/-- Specialize the generic derivation to the concrete algorithm executed
    by the HTTP projection. It uses the exact short single-key frame. -/
theorem header_derivation (pk : Seed) :
    account AccountHeader.blake (ed pk) = some (AccountHeader.identifier pk.val) := by
  rw [account, ed_frame]
  rfl

/-- The body authority resolves to exactly the identifier sent on the wire.
    The separately loaded public key derives that identifier too. This
    conclusion holds even in the collision branch of wire_keys. -/
theorem wire_identity (inputs : Inputs e i AccountHeader.blake resolve borrowed)
    (sent : submit blake sha json tx http i = some wire) :
    wire.fields "authority" = some e.selected ∧ i.network = e.nativeNetwork ∧
    ∃ id key, resolve e.selected = some id ∧ id.length = 50 ∧
      wire.headers.account = AccountHeader.hex id ∧
      wire.headers.account.toList.length = 102 ∧
      borrowed = some key ∧ account AccountHeader.blake key = some id := by
  obtain ⟨authority, network, sk, pk, outer, keyHex, sig, key, link, found, _, _⟩ :=
    wire_keys inputs sent
  obtain ⟨_, same, _, bound, _⟩ := Privacy.intent_before_signature _ e.draft
    e.size e.selected e.nativeNetwork e.code e.artifact e.canonical e.arguments
    _ e.keyBound e.feeValid e.native e.reached
  have id := (inputs.cli pk link.publicKey).trans (header_derivation pk)
  rw [same] at id
  rw [inputs.native] at bound
  obtain ⟨other, parsed, loaded, resolved, derived⟩ := bound_iff.mp bound
  have agreed := Option.some.inj (loaded.symm.trans found)
  have equal := Option.some.inj (resolved.symm.trans id)
  rw [agreed, equal] at derived
  have text := link.account.trans (RequestSigning.account_digits pk.val)
  exact ⟨authority, network, _, key, id, AccountHeader.id_size _, text,
    by rw [text, AccountHeader.size], found, derived⟩

/-- The first read fixes the signer used for both signatures. A second
    read can change unrelated fields, but under a local no-collision
    hypothesis its verification key must still match both wire fields. -/
theorem from_file {user : Nat} {before opened after : FileIdentity.File}
    {samples : List FileIdentity.File} {raw : Bytes} {decode : Bytes → Option Binding}
    (accepted : FileIdentity.accepted .signer (decide (e.draft.scope.signerEnv = "production"))
      user before.stamp opened.stamp after.stamp raw.length)
    (history : FileIdentity.History before (opened :: samples) after)
    (read : FileIdentity.Reads 0 samples raw)
    (loaded : decode raw = some ⟨i.secret, i.pub, e.draft.scope.account, i.network⟩)
    (inputs : Inputs e i hash resolve borrowed)
    (sent : submit blake sha json tx http i = some wire)
    (separate : ∀ pk key, parse .verification i.pub = some pk → borrowed = some key →
      ¬ Collision hash (ed pk) key) :
    decode before.bytes = some ⟨i.secret, i.pub, e.selected, e.nativeNetwork⟩ ∧
    wire.fields "authority" = some e.selected ∧
    ∃ sk pk outer keyHex sig,
      parse .secret i.secret = some sk ∧ parse .verification i.pub = some pk ∧
      borrowed = some (ed pk) ∧ wire.fields "public_key_hex" = some keyHex ∧
      SigningKeys.Projection.decode keyHex.toList = some pk.val ∧
      SignatureEncoding.decode wire.headers.publicKey = some pk.val ∧
      DetachedSigning.Attested tx sk pk e.draft.signingMessage sig ∧
      DetachedSigning.Attested http sk pk outer wire.headers.signature := by
  obtain ⟨authority, network, sk, pk, outer, keyHex, sig, key, link, found, _, agree⟩ :=
    wire_keys inputs sent
  have equal := agree.resolve_right (separate pk key link.publicKey found)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, outbound⟩ :=
    (Privacy.reaches_signing _ _).mp e.reached
  have selectedId : e.draft.scope.account = e.selected := by
    rw [← outbound]
    exact Option.some.inj (inputs.authority.symm.trans
      ((link.original "authority" (by decide)).symm.trans authority))
  have coherent := FileIdentity.coherent_read accepted history read
  exact ⟨by rw [← coherent, ← network, ← selectedId, loaded], authority, sk, pk, outer, keyHex,
    sig, link.secret, link.publicKey, found.trans (congrArg some equal), link.keyField,
    link.controller, link.header, link.transaction, link.authentication⟩

end SoraSwap.SignerCommitment
