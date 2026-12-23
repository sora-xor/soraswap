/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IntentFields
import SoraSwap.NestedDisclosure

/-! Connect the browser's credential gate to the local verifier and the
signed HTTP body. The decoder recovers ordered typed rows, representing
nested objects as compact JSON. We make no classification claim about
the contents of a quoted fee or arbitrary strings under unrelated names. -/
namespace SoraSwap.IntentCredentials

open IntentFields (Rows rows stdin released)
open BrowserSubmission (Input Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open NestedDisclosure (Lower Fields Copied Occurs decoded request)
open Privacy (Tree reject SafeRequest request_accepted_iff)
open Privacy.Source (requestKeys)

variable {c : Context} {i : Input c} {d : Delivery c}
    {json : Rows → Bytes} {read : Bytes → Option Rows} {raw : Bytes}
    {lower : Lower} {depth : Nat} {body : Fields} {rs : Rows} {key : String} {v : Tree}

/-- Credential rejection and handoff only. Other intervening checks can
still prevent the invocation of the verifier. -/
def guard (lower : Lower) (body : Fields) (json : Rows → Bytes) (i : Input c) :=
  if reject (request lower body) then none else stdin json i

def recover (read : Bytes → Option Rows) (raw : Bytes) : Option (Rows × Bytes) := do
  let (prefixBytes, payload) ← IntentFrame.parse raw
  let fields ← read prefixBytes
  return (fields, payload)

def prefixRows (i : Input c) :=
  rows (IntentFields.request i) i.prep.raw.signingMessage

theorem blocked (sensitive : key ∈ requestKeys)
    (member : Occurs key v (request lower body))
    (nonblank : ¬ (v = .null ∨ v = .text "")) :
    guard lower body json i = none := by
  unfold guard
  split
  · rfl
  · rename_i admitted
    exact False.elim (nonblank (NestedDisclosure.no_value
      ((request_accepted_iff _).mp (Bool.eq_false_iff.mpr admitted)) sensitive member))

structure Protected (lower : Lower) (depth : Nat) (i : Input c) (rs : Rows) : Prop where
  payload : rs.lookup "payload" = i.prep.payload
  outer : ∀ k ∈ rs.map Prod.fst, BodyCodec.normalizedName k ∉ requestKeys
  reserved : ∀ k ∈ ["public_key_hex","signature_b64","transaction_payload_b64"],
    k ∉ rs.map Prod.fst
  clean : SafeRequest (decoded lower depth (rs.lookup "payload"))

theorem classified (ok : Protected lower depth i rs) (sensitive : key ∈ requestKeys)
    (member : Occurs key v (decoded lower depth (rs.lookup "payload"))) :
    v = .null ∨ v = .text "" :=
  NestedDisclosure.no_value ok.clean sensitive member

theorem safeRows (copy : Copied lower depth body i.prep.payload)
    (ok : SafeRequest (request lower body)) : Protected lower depth i (prefixRows i) := by
  have field : (prefixRows i).lookup "payload" = i.prep.payload := by
    unfold prefixRows IntentFields.request
    cases i.prep.payload <;> rfl
  refine ⟨field,?_,?_,?_⟩
  · rw [prefixRows,IntentFields.keys]
    split <;> decide
  · rw [prefixRows,IntentFields.keys]
    split <;> decide
  · rw [field,← request_accepted_iff,NestedDisclosure.copied_verdict copy]
    exact (request_accepted_iff _).mpr (NestedDisclosure.selected_safe ok)

/-- No success of native verification, signing or transmission is needed. -/
theorem recovered (copy : Copied lower depth body i.prep.payload)
    (codec : read (json (prefixRows i)) = some (prefixRows i))
    (sent : guard lower body json i = some raw) :
    recover read raw = some (prefixRows i,i.prep.raw.payload) ∧
      Protected lower depth i (prefixRows i) := by
  unfold guard at sent
  split at sent
  · contradiction
  rename_i admitted
  obtain ⟨bs,fits,text,rfl⟩ := IntentHandoff.contents.mp sent
  have same : bs = i.prep.raw.payload := by
    have eq := congrArg SignatureEncoding.decode text.symm
    change SignatureEncoding.decode (SignatureEncoding.encode bs) =
      SignatureEncoding.decode (SignatureEncoding.encode i.prep.raw.payload) at eq
    rw [SignatureEncoding.round_trip,SignatureEncoding.round_trip] at eq
    exact Option.some.inj eq
  change IntentFrame.Fits (json (prefixRows i)) bs at fits
  refine ⟨?_,safeRows copy ((request_accepted_iff _).mp (Bool.eq_false_iff.mpr admitted))⟩
  change recover read (IntentFrame.encode (json (prefixRows i)) bs) = _
  subst bs
  simp [recover,IntentFrame.roundtrip fits,codec]

/-- The helper and signed body recover the same nested argument even if
their outer JSON writers use different spacing or escaping. -/
theorem delivered (copy : Copied lower depth body d.input.prep.payload)
    (http : BodyCodec.Codec c)
    (fee : BodyCodec.framed (d.input.writeFee d.prep.stable.fee))
    (sent : NestedDisclosure.dispatch lower body d.input = some (d.exchange,d.wire))
    (codec : read (json (released d)) = some (released d))
    (len : (json (released d)).length = d.exchange.size) :
    ∃ packet, guard lower body json d.input = some packet ∧
      recover read packet = some (released d,d.exchange.localPayload) ∧
      Protected lower depth d.input (released d) ∧
      NestedDisclosure.Protected lower depth d.input d.exchange d.wire ∧
      decoded lower depth ((released d).lookup "payload") =
        NestedDisclosure.onWire lower depth d.wire := by
  have wire := NestedDisclosure.protected_wire http copy fee sent
  have eq : prefixRows d.input = released d := by
    rw [prefixRows, (IntentFields.project d).1, (IntentFields.project d).2]
    rfl
  unfold NestedDisclosure.dispatch at sent
  split at sent
  · contradiction
  rename_i admitted
  have hit : guard lower body json d.input =
      some (IntentFrame.encode (json (released d)) d.exchange.draft.payload) := by
    rw [guard,ite_eq_right admitted,IntentFields.reconstruct len]
  have clean := recovered copy (read := read) (json := json) (by rw [eq,codec]) hit
  rw [eq] at clean
  refine ⟨_,hit,?_,clean.2,wire,?_⟩
  · have tx : d.exchange.localPayload = d.input.prep.raw.payload := by
      rw [d.exchange.payload_eq,d.draft]
      rfl
    rw [tx]
    exact clean.1
  · rw [clean.2.payload,NestedDisclosure.onWire,wire.same]

end SoraSwap.IntentCredentials
