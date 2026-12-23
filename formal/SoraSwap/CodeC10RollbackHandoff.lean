/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackPayload

/-! Prepared /v1/contracts/call. The native payload type, decoder
and encoder are parameters. Require full cursor consumption, canonical
bytes and agreement with the locally built transaction. This models
selection of the payload passed to the signed transaction builder,
before further admission checks. -/
namespace SoraSwap.CodeC10RollbackHandoff
open NoritoChecksum (Bytes)
open CodeC10RollbackPayload (Single)
open CodeC10ArgumentBrowser (Seed image)
open SignatureEncoding (encode)

def maximum := 16 * 1024 * 1024

variable {P : Type} [DecidableEq P]

def select (read : String → Option Bytes) (decode : Bytes → Option (P × Nat))
    (write : P → Bytes) (builder : P) (posted : Option String) : Option P := do
  let text ← posted
  guard (0 < text.length ∧ text.length ≤ 4 * ((maximum + 2) / 3))
  let raw ← read text
  guard (0 < raw.length ∧ raw.length ≤ maximum ∧ encode raw = text)
  let (payload,cursor) ← decode raw
  guard (cursor = raw.length ∧ write payload = raw)
  guard (payload = builder ∧ raw = write builder)
  return payload

variable {read : String → Option Bytes} {decode : Bytes → Option (P × Nat)}
  {write : P → Bytes} {builder payload : P} {raw : Bytes}

theorem exact :
    select read decode write builder (some (encode raw)) = some payload ↔
      0 < raw.length ∧ raw.length ≤ maximum ∧
      read (encode raw) = some raw ∧ decode raw = some (payload,raw.length) ∧
      write payload = raw ∧ payload = builder := by
  constructor
  · intro ok
    simp only [select,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.exists] at ok
    obtain ⟨_,rfl,_,_,bs,decoded,_,bytes,_,cursor,seen,_,done,_,same,rfl⟩ := ok
    simp [guard] at bytes done same
    cases SignatureEncoding.encode_injective bytes.2.2
    rw [done.1] at seen
    exact ⟨bytes.1,bytes.2.1,decoded,seen,done.2,same.1⟩
  · rintro ⟨positive,small,decoded,seen,eq,rfl⟩
    have size : 0 < (encode raw).length ∧ (encode raw).length ≤ 4 * ((maximum + 2) / 3) := by
      rw [(SignatureEncoding.shape raw).1]
      omega
    simp [select,guard,size,decoded,positive,small,seen,eq]

variable {ctx : SignedCalls.Context} {d : BrowserSubmission.Delivery ctx}
  {e : Seed} {t : AssetIntent.Ticket} {sig : String}

def field {ctx : SignedCalls.Context} (d : BrowserSubmission.Delivery ctx) :=
  ctx.fields d.sent.req.body "transaction_payload_b64"

theorem posted (sent : BrowserSubmission.Bound d sig) :
    field d = some (encode d.exchange.draft.payload) := by
  rw [field,sent.transaction,d.draft]
  rfl

theorem retained (sent : BrowserSubmission.Bound d sig)
    (payment : CodeC10RollbackPayload.Bound e t d)
    (go : select read decode write builder (field d) = some payload) :
    payload = builder ∧ write payload = d.exchange.localPayload ∧
      decode d.exchange.localPayload = some (payload,d.exchange.localPayload.length) ∧
      ∃ arg, Single (write payload) (CallBinding.make t (image e) arg) := by
  obtain ⟨arg,single,_,eq⟩ := payment
  rw [posted sent,← eq] at go
  obtain ⟨_,_,_,native,original,same⟩ := exact.mp go
  exact ⟨same,original,native,arg,by rw [original]; exact single⟩

def Handoff (e : Seed) (t : AssetIntent.Ticket) {ctx : SignedCalls.Context}
    (d : BrowserSubmission.Delivery ctx) :=
  ∀ {A : Type} [DecidableEq A] (read : String → Option Bytes)
    (decode : Bytes → Option (A × Nat)) (write : A → Bytes) (builder payload : A),
    select read decode write builder (field d) = some payload →
      payload = builder ∧ write payload = d.exchange.localPayload ∧
      decode d.exchange.localPayload = some (payload,d.exchange.localPayload.length) ∧
      ∃ arg, Single (write payload) (CallBinding.make t (image e) arg)

theorem handoff (sent : BrowserSubmission.Bound d sig)
    (payment : CodeC10RollbackPayload.Bound e t d) : Handoff e t d := by
  intro A dec read decode write builder payload
  exact retained sent payment

-- A small byte-valued decoder exercises the cursor and equality checks.
-- Real payload objects and their codecs remain supplied by the caller.
private def sample (cursor : Nat) (expected : Bytes) (text : String) :=
  select SignatureEncoding.decode (fun bs => some (bs,cursor)) id expected (some text)

theorem examples :
    sample 2 [1,0] "AQA=" = some [1,0] ∧
    sample 1 [1,0] "AQA=" = none ∧ sample 3 [1,0] "AQA=" = none ∧
    sample 2 [1,1] "AQA=" = none ∧ sample 2 [1,0] "AQB=" = none ∧
    sample 2 [1,0] "AQA" = none ∧ sample 0 [] "" = none := by decide +kernel

end SoraSwap.CodeC10RollbackHandoff
