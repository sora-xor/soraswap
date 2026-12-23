/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRequest

/-!
Connect the first browser release used for a payment to its actual private
observation. The raw credential, key derivation and output guarantees are
proof witnesses only. Output exclusion covers the inspected stream and
its modeled escape decoding.
-/
namespace SoraSwap.NativeSignerSource
open EdPublic (derive)
open PrivateHistory (Observation)
open PrivateReplay (FromRead)
open NativeSeries (Settings Block steps)
open NativePortfolio (Plan)
open NativePrivateRelease (Inspection stream)
open SignerTimeline (Population)
open MultiSigner (Step events)
open BrowserSubmission (Delivery Bound)
open CanonicalRequest (Accepted signed)
open InlinePrivacy (Shielded)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population}

structure Protected (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection)
    (pre : List LedgerEvent) (e : LedgerEvent) (l r : List (Step p n))
    (k : Nat) (req : Accepted) (j : Nat) (delivery : Delivery (p.context j)) : Prop where
  read : NativeRequest.Read d plans s bs xs pre e l r k req j delivery
  same : p.secret k = p.secret j
  publicKey : p.verification k = p.verification j
  key : EdBinding.Key (p.secret k) (p.verification k)
  source : ∃ before after material raw,
    events l = before ++ .send j (.browser delivery) :: after ∧
    (∀ i, SharedObserver.Before (events l) i
      (.signature k (signed (p.sha k) req.val)) ↔ before.length < i) ∧
    PrivatePosition.At derive xs before j delivery (after ++ events r) ∧
    PrivateAuthority.Checked derive xs before.length j delivery req d.chain material ∧
    FromRead s (steps bs) l.length before.length ∧
    (∀ other, FromRead s (steps bs) other before.length → other = l.length) ∧
    InlineSource.load derive raw = some material ∧ InlineSource.Supplied a.credentials raw ∧
    InlineSource.Admitted derive raw (p.secret j) ∧
    InlineSource.borrow derive raw = some (SignerCommitment.Projection.ed material.publicKey) ∧
    p.verification k = material.publicKey ∧ EdBinding.Key (p.secret j) material.publicKey ∧
    (∀ payer, 0 < NativeWallet.paid payer e → d.protect payer.account = true →
      payer.account = d.encoding.name (AccountHeader.identifier material.publicKey.val) ∧
      NativePrivatePayment.Charged d plans bs pre e payer)
  signature : ∃ sig, Bound delivery sig ∧ RequestDigests.Verified delivery.sent sig
  verified : ∀ sig, Bound delivery sig →
    EdDelivery.Checked delivery.sent.tx (p.secret k) (p.verification k)
      (PayloadHash.signing delivery.sent.exchange.draft.payload) sig ∧
    EdDelivery.Checked delivery.sent.http (p.secret k) (p.verification k)
      (signed BodyHash.digest delivery.sent.req) delivery.sent.wire.headers.signature
  credentials : CredentialGuard.Secure CredentialGuard.allUsers (events (steps bs))
  signer : Shielded (p.secret j) (stream a)
  charged : Shielded (p.secret k) (stream a)
  aliases : ∀ i, p.secret i = p.secret j → Shielded (p.secret i) (stream a)
  inspected : ClientEcho.Projection.passed a.codecs a.credentials a.files = true
  privateData : ∀ t ∈ a.privateText, ∀ u : String, u ≠ "" →
    (u = t ∨ u = a.codecs.jsonEscape t ∨ u = a.codecs.urlQuote t ∨ u = a.codecs.base64 t) →
    ¬ List.IsInfix (ClientEcho.utf8 u) (stream a) ∧
    ¬ List.IsInfix (ClientEcho.utf8 u) (OutputEscapes.decode (stream a))

variable {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {plans : List (Plan n)}
  {s : Ledger.State n} {w z : NativeProgram.Store} {bs : List (Block p n)}
  {os : List NativeCompact.Record} {xs : List (Observation p)} {a : Inspection}
  {pre : List LedgerEvent} {e : LedgerEvent} {l r : List (Step p n)}
  {k j : Nat} {req : Accepted} {delivery : Delivery (p.context j)}

theorem protected_read (prior : NativeRequest.Report entries table fs d plans s w bs z os xs a)
    (via : NativeRequest.Read d plans s bs xs pre e l r k req j delivery) :
    Protected d plans s bs xs a pre e l r k req j delivery := by
  obtain ⟨before,after,material,cut,first,position,checked,same,pk,source,unique,charged⟩ :=
    via.1.1.1
  obtain ⟨raw,loaded,supplied,admitted,borrowed,safe⟩ :=
    prior.payment.keys.raw j delivery material (List.mem_of_getElem? checked.position)
  have publicKey := pk.trans checked.controller.symm
  have derived := pk.trans checked.pair
  have keys := prior.payment.keys.payment
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  refine ⟨via,same,publicKey,EdBinding.key.mpr (by rw [same,derived]),
    ⟨before,after,material,raw,cut,first,position,checked,source,unique,loaded,supplied,
      admitted,by rw [checked.pair]; exact borrowed,pk,EdBinding.key.mpr checked.pair,charged⟩,
    ⟨sig,bound,via.2.2 sig bound⟩,?_,keys.payments.history.credentials.protectedCredentials,
    safe,by rw [same]; exact safe,?_,keys.inspected,keys.privateData⟩
  · intro text sent
    have checkedSignature := via.2.2 text sent
    rw [same,derived]
    exact ⟨checkedSignature.transaction,checkedSignature.request⟩
  · intro i alias
    rw [alias]
    exact safe

end SoraSwap.NativeSignerSource
