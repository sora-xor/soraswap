/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserSubmission
import SoraSwap.SignerCommitment

/-!
The browser constructs the detached call from the accepted preparation.
Connect its controller, the two account derivations and the client header
validator. Address resolution and the native key lookup are still inputs.
-/

namespace SoraSwap.AccountHeader

open SigningFiles (Bytes)

/-- Exactly the literal checks of validate_canonical_request_account_literal
    in Iroha's canonical request client, on decoded text. -/
def ValidV1 (s : String) : Prop :=
  s.utf8ByteSize ≤ 36 * 1024 ∧ (∀ c ∈ s.toList, c.utf8Size = 1) ∧
  ∃ payload : List Char, s.toList = "0x".toList ++ payload ∧
    payload ≠ [] ∧ payload.length % 2 = 0 ∧
    ∀ c ∈ payload, (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)

private theorem lower (id : Bytes) (c : Char) (mem : c ∈ SigningKeys.digits false id) :
    c.utf8Size = 1 ∧ ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)) := by
  have table : ∀ i : Fin 16, let ch := Char.ofNat (CanonicalRequest.digit false i.val).toNat
      ch.utf8Size = 1 ∧ ((48 ≤ ch.toNat ∧ ch.toNat ≤ 57) ∨
        (97 ≤ ch.toNat ∧ ch.toNat ≤ 102)) := by decide
  obtain ⟨b, inHex, rfl⟩ := List.mem_map.mp mem
  obtain ⟨v, _, nibble⟩ := List.mem_flatMap.mp inHex
  simp only [CanonicalRequest.hexPair, List.mem_cons, List.not_mem_nil, or_false] at nibble
  have width : v.toNat < 256 := v.toNat_lt
  rcases nibble with rfl | rfl
  · exact table ⟨v.toNat / 16, by omega⟩
  · exact table ⟨v.toNat % 16, by omega⟩

private theorem byteCount (xs : List Char) (ascii : ∀ c ∈ xs, c.utf8Size = 1) :
    (String.ofList xs).utf8ByteSize = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have split : String.ofList (x :: xs) = String.singleton x ++ String.ofList xs := by
      exact String.ofList_append (l₁ := [x]) (l₂ := xs)
    rw [split, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      ascii x (.head _), ih (fun c mem => ascii c (.tail _ mem)), List.length_cons, Nat.add_comm]

theorem valid (pk : Bytes) : ValidV1 (encode pk) ∧ (encode pk).utf8ByteSize = 102 := by
  have ascii : ∀ c ∈ (encode pk).toList, c.utf8Size = 1 := by
    rw [encode, hex, String.toList_ofList]
    intro c mem
    rcases List.mem_append.mp mem with pre | body
    · change c ∈ ['0', 'x'] at pre
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pre
      rcases pre with rfl | rfl <;> decide
    · exact (lower _ _ body).1
  have len := byteCount _ ascii
  rw [String.ofList_toList, size] at len
  have width := (SigningKeys.decode_digits false (identifier pk)).2
  rw [id_size] at width
  refine ⟨⟨by omega, ascii, SigningKeys.digits false (identifier pk),
    String.toList_ofList, ?_, by rw [width], fun c mem => (lower _ c mem).2⟩, len⟩
  intro empty
  rw [empty] at width
  contradiction

end SoraSwap.AccountHeader

namespace SoraSwap.RequestSigning

open SigningFiles (Bytes)
open SigningResult.Projection (RunTool)
open Projection

/-- Covers successful header construction outside the browser as well. -/
theorem literal {sha : Bytes → Bytes} {tool : RunTool} {net sk pk : String}
    {t : Target} {h : Headers} (ok : build sha tool net sk pk t = some h) :
    AccountHeader.ValidV1 h.account ∧ h.account.utf8ByteSize = 102 ∧
    ∃ bytes, SignatureEncoding.decode h.publicKey = some bytes ∧
      bytes.length = 32 ∧ h.account = AccountHeader.encode bytes := by
  obtain ⟨_, key, _, _, _, _, _, made, decoded, _⟩ := verified_headers ok
  have text := made.trans (account_digits key.val)
  have valid := AccountHeader.valid key.val
  rw [← text] at valid
  exact ⟨valid.1, valid.2, key.val, decoded, key.property, text⟩

end SoraSwap.RequestSigning

namespace SoraSwap.BrowserIdentity

open SigningFiles (Bytes)
open SignedCalls (Context)
open BrowserSubmission (Delivery)
open SignerCommitment (Inputs Collision)
open SignerCommitment.Projection (Key account ed binds)

variable {c : Context} {d : Delivery c} {resolve : String → Option Bytes} {borrowed : Option Key}

/-- All relations to the detached call follow from the browser construction
    and successful gates. Only the two external lookups remain to be supplied. -/
theorem inputs
    (cli : resolve d.input.prep.raw.scope.account = account AccountHeader.blake (ed c.pk))
    (native : d.exchange.keyBound = binds AccountHeader.blake (resolve d.exchange.selected) borrowed) :
    Inputs d.exchange d.input.call AccountHeader.blake resolve borrowed := by
  refine ⟨d.sent.selected, d.sent.authority, ?_, ?_, ?_, native⟩
  · rw [d.draft]; rfl
  · rw [d.draft]; rfl
  · intro pk parsed
    have same : pk = c.pk := Option.some.inj (parsed.symm.trans d.input.controller)
    rw [same, d.draft]
    exact cli

theorem delivered
    (cli : resolve d.input.prep.raw.scope.account = account AccountHeader.blake (ed c.pk))
    (native : d.exchange.keyBound = binds AccountHeader.blake (resolve d.exchange.selected) borrowed) :
    d.wire.fields "authority" = some d.exchange.selected ∧
    d.input.call.network = d.exchange.nativeNetwork ∧
    SignatureEncoding.decode d.wire.headers.publicKey = some c.pk.val ∧
    AccountHeader.ValidV1 d.wire.headers.account ∧
    d.wire.headers.account.utf8ByteSize = 102 ∧
    resolve d.exchange.selected = some (AccountHeader.identifier c.pk.val) ∧
    d.wire.headers.account = AccountHeader.encode c.pk.val ∧
    ∃ key, borrowed = some key ∧
      account AccountHeader.blake key = some (AccountHeader.identifier c.pk.val) ∧
      (key = ed c.pk ∨ Collision AccountHeader.blake (ed c.pk) key) := by
  have args := inputs (d := d) cli native
  obtain ⟨authority, network, _, pk, _, _, _, key, link, found, _, agree⟩ :=
    SignerCommitment.wire_keys args d.sent.ok
  have same : pk = c.pk := Option.some.inj (link.publicKey.symm.trans d.input.controller)
  subst pk
  obtain ⟨_, _, id, other, resolved, _, literal, _, loaded, derived⟩ :=
    SignerCommitment.wire_identity args d.sent.ok
  have text := link.account.trans (RequestSigning.account_digits c.pk.val)
  have exactId : id = AccountHeader.identifier c.pk.val :=
    AccountHeader.hex_injective (literal.symm.trans text)
  have exactKey := Option.some.inj (loaded.symm.trans found)
  subst id other
  have valid := AccountHeader.valid c.pk.val
  rw [← text] at valid
  exact ⟨authority, network, link.header, valid.1, valid.2, resolved, text,
    key, found, derived, agree⟩

end SoraSwap.BrowserIdentity
