/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentHash
import SoraSwap.IntentHandoff

/-! Field order at verify_local_call_intent for an estimated browser call.
Nested fields in Rows stand for the compact sorted fragments of the
HTTP body. The verifier writer needs the original object key orders too.
A single writer below fixes this extra input. The ordered theorem makes
it explicit for calls with different insertion orders.
The helper's config and artifact paths are separate from stdin. -/
namespace SoraSwap.IntentFields

open BrowserSubmission (Input Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open DetachedSigning.Projection (digest)
open ArgumentHash (hex)

abbrev Rows := List (String × String)

structure Fields where
  authority : String
  address : String
  method : String
  payload : Option String
  fee : String
  created : String
  ttl : String
  code : String
  arguments : String

/-- Both replacements keep their old slots. The prepared argument
digest and the digest of the transaction are distinct fields. -/
def rows (v : Fields) (msg : Bytes) : Rows :=
  [("authority",v.authority),("contract_address",v.address),("entrypoint",v.method)] ++
  v.payload.toList.map (fun x => ("payload",x)) ++
  [("fee_payment",v.fee),("creation_time_ms",v.created),("transaction_ttl_ms",v.ttl),
   ("code_hash_hex",v.code),("payload_digest_hex",v.arguments),("signing_message_hex",hex msg)]

variable {c c' : Context} {d : Delivery c} {e : Delivery c'} {v w : Fields} {m n : Bytes}

theorem keys (v : Fields) (msg : Bytes) :
    (rows v msg).map Prod.fst = ["authority","contract_address","entrypoint"] ++
      (if v.payload.isSome then ["payload"] else []) ++
      ["fee_payment","creation_time_ms","transaction_ttl_ms","code_hash_hex",
       "payload_digest_hex","signing_message_hex"] := by
  cases v with
  | mk a b k p f t l h g => cases p <;> rfl

theorem unique : rows v m = rows w n ↔ v = w ∧ m = n := by
  have h : hex m = hex n ↔ m = n := ⟨ArgumentHash.hex_injective,congrArg hex⟩
  cases v with
  | mk _ _ _ p _ _ _ _ _ =>
    cases w with
    | mk _ _ _ q _ _ _ _ _ =>
      cases p <;> cases q <;> simp [rows,h,and_assoc]

def request (i : Input c) : Fields :=
  ⟨i.prep.raw.initialAccount, i.prep.target.address, i.prep.target.entrypoint, i.prep.payload,
   i.writeFee i.prep.stable.fee, toString i.prep.stable.created, toString CallBudget.window,
   i.prep.stable.code.codeHash, i.prep.stable.payloadDigest⟩

def stdin (json : Rows → Bytes) (i : Input c) :=
  IntentHandoff.frame (json (rows (request i) i.prep.raw.signingMessage)) i.call.payload64

/-- Even for attempts that fail, replacing the signing tools, secret,
controller, nonce or timestamp cannot change this part of the call when
the preparation and the fee rendering are fixed. -/
theorem independent {i : Input c} {k : Input c'} (json : Rows → Bytes)
    (prep : i.prep = k.prep)
    (fee : i.writeFee i.prep.stable.fee = k.writeFee k.prep.stable.fee) :
    stdin json i = stdin json k := by
  unfold stdin request BrowserSubmission.Input.call
  dsimp only
  rw [fee,prep]

/-- Read normalized request values from the delivered body and two
prepared hashes. The unsorted key order is not part of this record. -/
def posted (d : Delivery c) : Fields :=
  let body := c.fields d.sent.req.body
  ⟨(body "authority").getD "", (body "contract_address").getD "",
   (body "entrypoint").getD "", body "payload", (body "fee_payment").getD "",
   (body "creation_time_ms").getD "", (body "transaction_ttl_ms").getD "",
   d.prep.stable.code.codeHash, d.prep.stable.payloadDigest⟩

theorem project (d : Delivery c) :
    request d.input = posted d ∧
    d.prep.raw.signingMessage = digest c.blake d.exchange.draft.payload := by
  obtain ⟨_,b⟩ := BrowserSubmission.submitted d
  obtain ⟨sign,_⟩ := (Privacy.reaches_submission ..).mp d.gates
  obtain ⟨_,_,_,_,_,msg⟩ := CallBudget.signing sign
  constructor
  · have authority : c.fields d.sent.req.body "authority" = some d.prep.raw.initialAccount :=
      BrowserSubmission.unchanged d _ (by decide)
    simp only [posted,authority,b.address,b.entry,b.payload,b.fee,b.created,b.ttl,
      b.budget.1,b.budget.2.2.2.1]
    rfl
  · rw [d.draft]
    exact msg

def released (d : Delivery c) :=
  rows (posted d) (digest c.blake d.exchange.draft.payload)

theorem reconstruct {json : Rows → Bytes} (len : (json (released d)).length = d.exchange.size) :
    stdin json d.input =
      some (IntentFrame.encode (json (released d)) d.exchange.draft.payload) := by
  unfold stdin
  rw [(project d).1, (project d).2]
  have wire := (IntentHandoff.wire d.sent len).1
  change _ = some (IntentFrame.encode _ d.exchange.localPayload) at wire
  rw [d.exchange.payload_eq] at wire
  exact wire

/-- For a fixed writer including its insertion orders, equality of the
posted fields, both prepared digests and transaction bytes suffices.
This direction needs no assumption on JSON decoding. -/
theorem same {json : Rows → Bytes} (left : (json (released d)).length = d.exchange.size)
    (right : (json (released e)).length = e.exchange.size) (hash : c.blake = c'.blake)
    (fields : posted d = posted e) (tx : d.exchange.draft.payload = e.exchange.draft.payload) :
    stdin json d.input = stdin json e.input := by
  have h := congrArg (fun f => digest f e.exchange.draft.payload) hash
  rw [reconstruct left,reconstruct right,released,released,fields,tx,h]

theorem exact {json : Rows → Bytes} {read : Bytes → Option Rows}
    (left : (json (released d)).length = d.exchange.size)
    (right : (json (released e)).length = e.exchange.size) (hash : c.blake = c'.blake)
    (one : read (json (released d)) = some (released d))
    (two : read (json (released e)) = some (released e)) :
    stdin json d.input = stdin json e.input ↔
      posted d = posted e ∧ d.exchange.draft.payload = e.exchange.draft.payload := by
  refine ⟨?_, fun ⟨fields,tx⟩ => same left right hash fields tx⟩
  have fits {a : Context} (x : Delivery a) (len : (json (released x)).length = x.exchange.size) :
      IntentFrame.Fits (json (released x)) x.exchange.draft.payload :=
    ⟨len ▸ x.exchange.checked.1,x.exchange.checked.2.2⟩
  rw [reconstruct left,reconstruct right,Option.some.injEq,
      IntentFrame.unique (fits d left) (fits e right)]
  rintro ⟨eq,tx⟩
  rw [eq,two] at one
  exact ⟨(unique.mp (Option.some.inj one.symm)).1,tx⟩

/-- One list of keys per object in preorder, traversing arrays in order
and objects in insertion order. Empty objects contribute an empty list.
The two JSON codecs and their correspondence to Python are premises. -/
structure Order where
  payload : List (List String)
  fee : List (List String)

/-- A decoder recovers both the original key orders and the normalized
values on the two delivered prefixes. Thus a difference in either order
is observable even at fixed HTTP values and transaction bytes. -/
theorem ordered {write : Order → Rows → Bytes} {read : Bytes → Option (Order × Rows)}
    {a b : Order} (left : (write a (released d)).length = d.exchange.size)
    (right : (write b (released e)).length = e.exchange.size) (hash : c.blake = c'.blake)
    (one : read (write a (released d)) = some (a,released d))
    (two : read (write b (released e)) = some (b,released e)) :
    stdin (write a) d.input = stdin (write b) e.input ↔
      a = b ∧ posted d = posted e ∧ d.exchange.draft.payload = e.exchange.draft.payload := by
  constructor
  · have fits {ctx : Context} (x : Delivery ctx) (j : Bytes) (len : j.length = x.exchange.size) :
        IntentFrame.Fits j x.exchange.draft.payload :=
      ⟨len ▸ x.exchange.checked.1,x.exchange.checked.2.2⟩
    rw [reconstruct left,reconstruct right,Option.some.injEq,
      IntentFrame.unique (fits d _ left) (fits e _ right)]
    rintro ⟨eq,tx⟩
    rw [eq,two] at one
    obtain ⟨order,values⟩ := Prod.mk.inj (Option.some.inj one.symm)
    exact ⟨order,(unique.mp values).1,tx⟩
  · rintro ⟨rfl,fields,tx⟩
    exact same left right hash fields tx

end SoraSwap.IntentFields
