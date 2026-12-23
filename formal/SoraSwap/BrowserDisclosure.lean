/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserSubmission

/-!
Disclosure by successful estimated browser submissions. Compare the same
public data under the same JSON encoder. Secret signing keys, tools, hash
functions, configuration, replies, native verifier data and the initial fee
encoding may vary. Public key bytes, the entire transaction payload, any
nested application data and the final encoded fee are public inputs.

The two signatures are intentional disclosures. This makes no assertion
about what a signature or a public field can reveal. The observation covers
the submitted body and headers, excluding success or failure, other requests,
choice of destination, time taken, diagnostics and process side channels.
-/
namespace SoraSwap.BrowserDisclosure

open BrowserSubmission (Delivery)
open SignedCalls (Context)
open DetachedSigning.Projection (Wire)
open SigningFiles (Bytes)
open SigningKeys (digits)
open SignatureEncoding (encode)
open RequestSigning.Projection (account)

variable {c c' : Context}

/-- Explicit public inputs of one sent request. There is no caller-supplied
    field dictionary and no encoding of the preliminary fee intent. -/
structure Public where
  authority : String
  address : String
  entrypoint : String
  payload : Option String
  created : Nat
  ttl : Nat
  fee : String
  transaction : Bytes
  verificationKey : Bytes
  timestamp : Nat
  nonce : Bytes

def visible (d : Delivery c) : Public :=
  ⟨d.prep.draft.scope.account, d.prep.stable.target.address, d.prep.stable.target.entrypoint,
    d.prep.payload, d.prep.stable.created, d.prep.stable.ttl, d.input.writeFee d.prep.stable.fee,
    d.prep.draft.payload, c.pk.val, d.input.timestamp, d.input.nonce⟩

def released (d : Delivery c) := DetachedSigning.signatures d.wire

def Public.fields (p : Public) (sig : String) : Submission.Fields
  | "authority" => some p.authority
  | "contract_address" => some p.address
  | "entrypoint" => some p.entrypoint
  | "payload" => p.payload
  | "creation_time_ms" => some (toString p.created)
  | "transaction_ttl_ms" => some (toString p.ttl)
  | "fee_payment" => some p.fee
  | "transaction_payload_b64" => some (encode p.transaction)
  | "public_key_hex" => some (String.ofList (digits false p.verificationKey))
  | "signature_b64" => some sig
  | _ => none

def publish (json : Submission.Fields → Bytes) (p : Public) (sigs : String × String) : Wire :=
  let fields := p.fields sigs.1
  ⟨fields, json fields, account (digits false p.verificationKey), encode p.verificationKey,
    sigs.2, CanonicalRequest.decimal p.timestamp, p.nonce⟩

/-- The public-key parser fixes the canonical spelling independently of
    the account digest. No hash injectivity is required. -/
theorem canonical_key (d : Delivery c) :
    (DetachedSigning.visible d.input.call).key = digits false c.pk.val :=
  RequestSigning.normalized c.pk d.input.controller

/-- Compare the actual dictionary to the explicit field list. The original
    fee is never inspected, including when it differs from the quote. -/
private theorem assembled (d : Delivery c) (sig : String) :
    let v := DetachedSigning.visible d.input.call
    Submission.assemble ⟨v.original, v.payload64, v.fee, String.ofList v.key, sig⟩ =
      (visible d).fields sig := by
  obtain ⟨_, proof⟩ := BrowserSubmission.submitted d
  have ready := (Privacy.reaches_submission ..).mp d.gates
  obtain ⟨_, _, _, _, _, _, _, _, _, first, _⟩ := (Privacy.reaches_signing ..).mp ready.1
  have initial : d.prep.raw.initialAccount = d.prep.draft.scope.account := first
  have target : d.prep.stable.target = d.prep.target := proof.budget.1
  have created : d.prep.stable.created = d.prep.created := proof.budget.2.1
  have ttl : d.prep.stable.ttl = CallBudget.window := proof.budget.2.2.2.1
  dsimp only
  rw [canonical_key]
  funext name
  by_cases reserved : name ∈ ["transaction_payload_b64", "fee_payment", "public_key_hex", "signature_b64"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at reserved
    rcases reserved with rfl | rfl | rfl | rfl <;> rfl
  rw [Submission.unchanged _ _ reserved]
  change d.input.original name = (visible d).fields sig name
  simp only [BrowserSubmission.Input.original, Public.fields, visible, target, created, ttl]
  split <;> simp_all

/-- The first release is the actual transaction signature. The second is
    the authenticated request signature in the same evidence record. -/
theorem verified (d : Delivery c) : BrowserSubmission.Bound d (released d).1 := by
  obtain ⟨sig, bound⟩ := BrowserSubmission.submitted d
  have attached := bound.evidence.signature
  rw [bound.evidence.body] at attached
  have same : (released d).1 = sig := by
    change (d.sent.wire.fields "signature_b64").getD "" = _
    rw [attached]
    rfl
  rw [same]
  exact bound

theorem reconstruct (d : Delivery c) : d.wire = publish c.json (visible d) (released d) := by
  calc
    d.wire = DetachedSigning.publish c.json (DetachedSigning.visible d.input.call) (released d) :=
      DetachedSigning.reconstruct d.sent.ok
    _ = publish c.json (visible d) (released d) := by
      simp only [DetachedSigning.publish, publish]
      rw [assembled d, canonical_key, (SigningKeys.decode_digits false _).1]
      rfl

/-- No equality of secrets, subprocesses, hash functions or preliminary
    requests is required. The JSON encoder may be any common function. -/
theorem wire_iff {d : Delivery c} {e : Delivery c'} (json : c.json = c'.json)
    (same : visible d = visible e) : d.wire = e.wire ↔ released d = released e := by
  refine ⟨congrArg DetachedSigning.signatures, fun sigs => ?_⟩
  rw [reconstruct d, reconstruct e, json, same, sigs]

/-- Reconstruct an ordered transcript, including repeated identical calls. -/
theorem reconstruct_history (xs : List (Delivery c)) :
    xs.map Delivery.wire =
      (List.zip (xs.map visible) (xs.map released)).map (fun p => publish c.json p.1 p.2) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.zip_cons_cons]
    rw [reconstruct d, ih]

theorem history_iff {xs : List (Delivery c)} {ys : List (Delivery c')}
    (json : c.json = c'.json) (same : xs.map visible = ys.map visible) :
    xs.map Delivery.wire = ys.map Delivery.wire ↔ xs.map released = ys.map released := by
  constructor
  · intro wires
    have eq := congrArg (List.map DetachedSigning.signatures) wires
    rw [List.map_map, List.map_map] at eq
    exact eq
  · intro sigs
    rw [reconstruct_history xs, reconstruct_history ys, json, same, sigs]

/-- The transport recipient sees the serialized body and headers, without
    a separate copy of the field dictionary. -/
def transport (w : Wire) := (w.body, w.headers)

def recover (read : Bytes → Submission.Fields) (p : Bytes × RequestSigning.Projection.Headers) : Wire :=
  ⟨read p.1, p.1, p.2⟩

/-- Each successful delivery has a decoder round trip on its own body. -/
theorem recovered (d : Delivery c) : recover c.fields (transport d.wire) = d.wire := by
  have parsed : c.fields d.wire.body = d.wire.fields := (verified d).evidence.body
  simp only [recover, transport, parsed]

/-- With a common decoder the equivalence holds for the actual body and
    headers alone. No global injectivity assumption on JSON is needed. -/
theorem transport_iff {d : Delivery c} {e : Delivery c'} (json : c.json = c'.json)
    (read : c.fields = c'.fields) (same : visible d = visible e) :
    transport d.wire = transport e.wire ↔ released d = released e := by
  rw [← wire_iff json same]
  refine ⟨fun sent => ?_, congrArg transport⟩
  calc
    d.wire = recover c.fields (transport d.wire) := (recovered d).symm
    _ = recover c'.fields (transport e.wire) := by rw [read, sent]
    _ = e.wire := recovered e

theorem transport_history_iff {xs : List (Delivery c)} {ys : List (Delivery c')}
    (json : c.json = c'.json) (read : c.fields = c'.fields)
    (same : xs.map visible = ys.map visible) :
    (xs.map Delivery.wire).map transport = (ys.map Delivery.wire).map transport ↔
      xs.map released = ys.map released := by
  rw [← history_iff json same]
  refine ⟨fun sent => ?_, congrArg (List.map transport)⟩
  have restore {k : Context} (ds : List (Delivery k)) :
      ((ds.map Delivery.wire).map transport).map (recover k.fields) = ds.map Delivery.wire := by
    induction ds with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, recovered, ih]
  calc
    xs.map Delivery.wire = ((xs.map Delivery.wire).map transport).map (recover c.fields) :=
      (restore xs).symm
    _ = ((ys.map Delivery.wire).map transport).map (recover c'.fields) := by rw [read, sent]
    _ = ys.map Delivery.wire := restore ys

end SoraSwap.BrowserDisclosure
