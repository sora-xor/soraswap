/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IntentFrame
import SoraSwap.PayloadReceipt
import SoraSwap.ArgumentVerifier

/-! The prepared base64 text that feeds the local verifier also supplies the
transaction field in the signed POST. The JSON prefix is an observed byte
string. Its length and preservation are checked here, not its interpretation. -/
namespace SoraSwap.IntentHandoff

open NoritoChecksum (Bytes)
open DetachedSigning.Projection (bounded limit)
open IntentFrame (Fits encode parse verify)
open SignedCalls (Context Sent)
open BrowserSubmission (Delivery)
open PayloadBinding (Certificate inspect rebuild parts)
open CallPayload (bare)

def frame (json : Bytes) (text : String) : Option Bytes :=
  if json.length ≤ 2097152 then (bounded limit text).map (encode json) else none

def check (json : Bytes) (text : String) (built : Bytes) :=
  (frame json text).bind fun raw => verify raw built

variable {j p q raw : Bytes} {text : String} {c other : Context}

theorem contents : frame j text = some raw ↔
    ∃ bs, Fits j bs ∧ text = SignatureEncoding.encode bs ∧ raw = encode j bs := by
  unfold frame
  constructor
  · split
    · rename_i small
      intro hit
      obtain ⟨bs,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨present,size,same⟩ := DetachedSigning.bounded_iff.mp read
      exact ⟨bs,⟨small,List.length_pos_iff.mpr present,size⟩,same,rfl⟩
    · simp
  · rintro ⟨bs,⟨small,present,size⟩,same,rfl⟩
    rw [ite_eq_left small]
    exact Option.map_eq_some_iff.mpr
      ⟨bs,DetachedSigning.bounded_iff.mpr ⟨List.length_pos_iff.mp present,size,same⟩,rfl⟩

/-- Necessary and sufficient conditions for the binary handoff alone.
Account, fee, JSON and digest validation can still refuse the call. -/
theorem exact : check j text p = some q ↔
    Fits j p ∧ text = SignatureEncoding.encode p ∧ q = j := by
  rw [check,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨raw,sent,verified⟩
    obtain ⟨bs,ok,same,rfl⟩ := contents.mp sent
    obtain ⟨fits,eq⟩ := IntentFrame.accepts.mp verified
    obtain ⟨rfl,rfl⟩ := (IntentFrame.unique ok fits).mp eq
    exact ⟨ok,same,rfl⟩
  · rintro ⟨ok,same,rfl⟩
    exact ⟨_,contents.mpr ⟨p,ok,same,rfl⟩,IntentFrame.accepts.mpr ⟨ok,rfl⟩⟩

theorem reject (bad : ¬ Fits j p ∨ text ≠ SignatureEncoding.encode p) : check j text p = none := by
  cases hit : check j text p with
  | none => rfl
  | some _ =>
    obtain ⟨ok,same,_⟩ := exact.mp hit
    exact False.elim (bad.elim (fun no => no ok) (fun no => no same))

theorem prepared (s : Sent c) : s.call.payload64 = SignatureEncoding.encode s.exchange.localPayload := by
  obtain ⟨_,_,bs,_,_,_,_,h⟩ := DetachedSigning.linked s.ok
  have read := s.prepared
  rw [h.payloadText,SignatureEncoding.round_trip] at read
  rw [h.payloadText,Option.some.inj read,s.exchange.payload_eq]

theorem wire (s : Sent c) (len : j.length = s.exchange.size) :
    let p := s.exchange.localPayload
    frame j s.call.payload64 = some (encode j p) ∧
    parse (encode j p) = some (j,p) ∧
    check j s.call.payload64 p = some j ∧
    c.fields s.req.body "transaction_payload_b64" = some s.call.payload64 := by
  obtain ⟨small,same,bounds⟩ := s.exchange.checked
  have ok : Fits j s.exchange.localPayload := by rw [same]; exact ⟨len ▸ small,bounds⟩
  obtain ⟨_,evidence⟩ := s.evidence
  exact ⟨contents.mpr ⟨_,ok,prepared s,rfl⟩,IntentFrame.roundtrip ok,
    exact.mpr ⟨ok,prepared s,rfl⟩,by rw [prepared s,same]; exact evidence.payload⟩

/-- Fixed public inputs determine stdin independently of the signer, its
credentials, both signatures and all subprocess outputs. -/
theorem independent (s : Sent c) (t : Sent other) (json : Bytes)
    (same : s.exchange.localPayload = t.exchange.localPayload) :
    frame json s.call.payload64 = frame json t.call.payload64 := by
  rw [prepared s,prepared t,same]

variable {profile : IdSyntax.Profile} {chain : UInt16} {d : Delivery c}
  {t : AssetIntent.Ticket} {vs : AssetValues.Values} {image : Bytes} {sig : String}

/-- Only the correspondence of the model to the local builder remains.
The delivery itself certifies equality with the prepared transaction. -/
theorem local_iff : inspect profile chain d t image = true ↔
    ∃ x, rebuild profile chain d t image = some x ∧ bare x = d.exchange.localPayload := by
  simp only [inspect,Option.any_eq_true,decide_eq_true_eq,d.exchange.payload_eq,and_self]

theorem asset (cert : Certificate chain d t vs sig) (len : j.length = d.exchange.size) :
    (∃ x, rebuild profile chain d t image = some x ∧ bare x = d.exchange.localPayload) ↔
    ∃ a f, PayloadReceipt.Signed profile chain d t vs sig image a f ∧
      frame j d.sent.call.payload64 = some (encode j (bare (parts d t image a f))) ∧
      check j d.sent.call.payload64 (bare (parts d t image a f)) = some j := by
  rw [← local_iff,PayloadReceipt.exact cert]
  constructor
  · rintro ⟨a,f,receipt⟩
    obtain ⟨framed,_,verified,_⟩ := wire d.sent len
    refine ⟨a,f,receipt,?_,?_⟩
    · rw [receipt.linked.localBytes]; exact framed
    · rw [receipt.linked.localBytes]; exact verified
  · rintro ⟨a,f,receipt,_⟩
    exact ⟨a,f,receipt⟩

end SoraSwap.IntentHandoff
