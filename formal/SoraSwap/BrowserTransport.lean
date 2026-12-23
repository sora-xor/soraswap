/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyCodec
import SoraSwap.BrowserDisclosure

/-!
Public information in a successful estimated browser submission. The
observer sees the body and the modeled account authentication headers.
Recovery is total for convenience and specified only on successful sends.
This is neither an input validator nor an authentication algorithm.
-/
namespace SoraSwap.BrowserTransport

open BrowserSubmission (Delivery Input)
open BrowserDisclosure (Public visible released transport publish)
open DetachedSigning.Projection (Wire digest)
open SignedCalls (Context)
open SigningFiles (Bytes)

abbrev Packet := Bytes × RequestSigning.Projection.Headers
abbrev Disclosure := Public × (String × String)

def number (s : String) := Nat.ofDigitChars 10 s.toList 0

theorem number_string (n : Nat) : number (toString n) = n := by
  simp [number, Nat.ofDigitChars_ten_toDigits]

/-- The raw user arguments and the quoted fee remain serialized strings.
    The transaction and verification key are recovered as bytes. -/
def extract (w : Wire) : Disclosure :=
  let field := fun k => (w.fields k).getD ""
  let unbase64 := fun s => (SignatureEncoding.decode s).getD []
  let p : Public :=
    ⟨field "authority", field "contract_address", field "entrypoint", w.fields "payload",
      number (field "creation_time_ms"), number (field "transaction_ttl_ms"),
      field "fee_payment", unbase64 (field "transaction_payload_b64"),
      unbase64 w.headers.publicKey, CanonicalRequest.readDecimal w.headers.timestamp,
      w.headers.nonce⟩
  (p, field "signature_b64", w.headers.signature)

def observe (packet : Packet) : Disclosure :=
  extract (BrowserDisclosure.recover BodyCodec.decode packet)

def emit (data : Disclosure) : Packet :=
  transport (publish BodyCodec.encode data.1 data.2)

theorem extract_publish (json : Submission.Fields → Bytes) (p : Public)
    (sigs : String × String) : extract (publish json p sigs) = (p, sigs) := by
  simp [extract, publish, Public.fields, number, Nat.ofDigitChars_ten_toDigits,
    SignatureEncoding.round_trip,
    CanonicalRequest.read_decimal]

variable {c c' : Context}

def disclosed (d : Delivery c) : Disclosure := (visible d, released d)

theorem read (codec : BodyCodec.Codec c) (d : Delivery c) :
    observe (transport d.wire) = disclosed d := by
  unfold observe
  rw [← codec.fields, BrowserDisclosure.recovered, BrowserDisclosure.reconstruct, extract_publish]
  rfl

theorem write (codec : BodyCodec.Codec c) (d : Delivery c) :
    emit (disclosed d) = transport d.wire := by
  unfold emit disclosed
  rw [BrowserDisclosure.reconstruct d, codec.json]

/-- Start at send, without assuming a round trip for the outer body. -/
theorem sent {i : Input c} {e : Protocol.Exchange (digest c.blake)} {w : Wire}
    (codec : BodyCodec.Codec c) (ok : i.send = some (e, w))
    (fragments : BodyCodec.Fragments i) :
    let d := BodyCodec.delivery codec ok fragments
    observe (transport w) = disclosed d ∧ emit (observe (transport w)) = transport w := by
  let d := BodyCodec.delivery codec ok fragments
  change observe (transport d.wire) = disclosed d ∧
    emit (observe (transport d.wire)) = transport d.wire
  rw [read codec d, write codec d]
  exact ⟨rfl,rfl⟩

/-- Comparing transports requires no advance knowledge that the public
    inputs agree. A change of even one payload, key, quote, time or
    signature is observable. Compare successful sends in their actual order. -/
theorem history_iff (left : BodyCodec.Codec c) (right : BodyCodec.Codec c')
    (xs : List (Delivery c)) (ys : List (Delivery c')) :
    xs.map (fun d => transport d.wire) = ys.map (fun d => transport d.wire) ↔
    xs.map disclosed = ys.map disclosed := by
  constructor
  · intro eq
    simpa only [List.map_map, Function.comp_def, read left, read right] using
      congrArg (List.map observe) eq
  · intro eq
    simpa only [List.map_map, Function.comp_def, write left, write right] using
      congrArg (List.map emit) eq

end SoraSwap.BrowserTransport
