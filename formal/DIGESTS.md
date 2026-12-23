# What was signed for a payment

The generated [nativeRequest](NativeRequest.lean) theorem checks two
signatures on each recorded call. It recomputes the two message digests
and the separate [BLAKE3 argument digest](ARGUMENT_DIGESTS.md). It
requires the submitted transaction payload to match the local copy
byte for byte. [The signing path](CALL_PAYLOAD.md#before-signing) now
enforces that equality directly. For recorded calls, `RequestDigests.concrete`
derives both equality and the BLAKE2b length bound from the exchange.
Independent records still undergo the explicit comparison. The earlier
[signature check](ED25519.md#signature-inputs) accepts the digest
functions supplied by its signing context.

For example, two raw digests ending in `a8` and `a9` with identical
first 31 bytes give the same marked transaction message. A signature
on that message cannot distinguish the two values.
[RequestControls.low_bit](SoraSwap/RequestControls.lean) proves that
the digest check still rejects the changed raw value. This example
changes the recorded digest, without finding a second payload that
hashes to it.

## From bytes to messages

| Signed input | What Lean checks |
| --- | --- |
| Transaction | [PayloadHash](SoraSwap/PayloadHash.lean) hashes the draft payload with unkeyed BLAKE2b configured for 32 output bytes. The context's raw digest on the local bytes must agree. The signing message sets the low bit of the last byte. |
| HTTP request | [BodyHash](SoraSwap/BodyHash.lean) computes SHA-256 of the complete submitted body. The digest in the [canonical request](SoraSwap/CanonicalRequest.lean) must agree. The signed bytes also bind the network, normalized method, path, ordered query pairs, timestamp and nonce. |

[RequestDigests.correct](SoraSwap/RequestDigests.lean) characterizes
success in both directions. The local and submitted payloads must
agree and each digest must have a valid computation trace. At fixed
local bytes and fixed body bytes, [unique](SoraSwap/RequestControls.lean)
proves that all five fields of an accepted input are determined.
`same_transaction` characterizes equality of transaction messages by
equality of raw hashes or a difference confined to the marked bit.
`same_request` concludes equality of **body hashes** and the remaining
canonical fields. Neither result assumes collision resistance or
recovers a body from its hash.

### Computation traces

* [BlakeMix](SoraSwap/BlakeMix.lean) relates fixed-width mixing to
  modular arithmetic, checks the message permutations and proves that
  the diagonal and column mappings undo each other.
  [BlakeBlock](SoraSwap/BlakeBlock.lean) relates the little-endian words,
  counter, final flag and twelve rounds to a block trace.
  `PayloadHash.exact` equates a complete trace with a payload shorter
  than 2¹²⁸ bytes and the computed digest. It treats the empty message
  separately and keeps the final block of an exact multiple of 128
  bytes. See [RFC 7693 §3](https://www.rfc-editor.org/rfc/rfc7693.html#section-3).
* [BodyHash.exact](SoraSwap/BodyHash.lean) gives the corresponding
  result for a body shorter than 2⁶¹ bytes. The trace covers padding
  with the bit length, 64-byte blocks, big-endian words, the expanded
  schedule, 64 rounds per block and the final serialization. See
  [RFC 6234 §6.2](https://www.rfc-editor.org/rfc/rfc6234.html#section-6.2).
  [BodyBytes.serialized](SoraSwap/BodyBytes.lean) proves that streaming
  the UTF-8 characters of the [modeled JSON](BODY_CODEC.md) gives the
  exact bytes of the body encoder.

These are algorithmic length bounds. The [submission model](SoraSwap/DetachedSigning.lean)
also requires a nonempty prepared payload of at most 16 MiB.

## From messages to operations

1. [RequestDigests](SoraSwap/RequestDigests.lean) checks every recorded
   browser send and every direct call submission in other traffic,
   including calls that make no payment. Preparations and unrelated
   HTTP traffic contribute no digest pair. Appending observations
   preserves failure. [ArgumentDelivery](SoraSwap/ArgumentDelivery.lean)
   checks the same submissions against their canonical argument bytes.
2. With the [derived key and signature checks](ED25519.md),
   `Verified` binds the body field `transaction_payload_b64` to the
   local payload and proves that the two distinct messages pass the
   Ed25519 equations for the same signer. `All` requires this evidence
   across the recorded submissions.
3. [NativeRequest.Report](NativeRequest.lean) keeps this evidence at
   the same earliest delivery, approval and signer read for every
   relevant physical operation and each positive
   [opening funding requirement](FUNDING.md). It also retains the
   private credential and output checks of [NativeEdRelease](NativeEdRelease.lean).

[The operation proof](OPERATIONS.md) preserves both signature checks
when identifying the exact instruction, its source site and the
balances on either side of the corresponding journal row.

The [joint image and signer proof](IMAGE_EVIDENCE.md#which-signature-authorized-this-ledger-event)
uses that same instruction and signature pair when selecting a local
artifact. It checks matching deliveries across block boundaries,
including retries under another profile with the same key.

The generated [nativeRequestExample](NativeRequestExample.lean) uses a
published test key and a one-unit reserve transfer. The owner example
hashes the [700-byte submission](NativeHttpBody.lean). Four inline
spellings and both file endings release the same single record. Lean
also proves refusal on a missing scanner input, a raw seed echo in the
inline case and every split of the file seed across two inspected files.
The [direct and browser examples](SoraSwap/FixedDigests.lean) check the
digests of their own serialized bodies.

## Comparing submissions

For every ordered pair of submissions under the same verification
key, [RequestPairs](SoraSwap/RequestPairs.lean) compares the signature
fields. This includes equal keys held under different profile numbers.
The `pairs` field in the payment report covers the recorded history.
The `histories` theorem also works across two accepted histories.

| Reused signature text | What must hold |
| --- | --- |
| Transaction on two calls | The payloads agree, different payloads have equal raw or marked digests, or the reduced Ed25519 challenges collide. |
| HTTP on two calls | The canonical requests agree, only the bodies differ and have equal SHA-256 digests, or the reduced challenges collide. |
| Transaction on one call and HTTP on another or the same call | The reduced challenges collide. The transaction message is 32 bytes and the canonical HTTP message is longer. |

A [reduced challenge collision](ED25519.md#when-one-signature-verifies-two-messages)
means distinct inputs give equal remainders modulo the group order.
These are necessary conditions for the observed reuse. The theorem
does not exclude collisions or impose a new replay policy.
[ReuseControls](SoraSwap/ReuseControls.lean) proves the actual
remainders differ for a changed published test message, a transaction
signature checked as an HTTP signature and a direct HTTP signature
checked on the browser message.

### Separate committed payments

[PaymentHeaders.ordered](SoraSwap/PaymentHeaders.lean) gives a stronger
conclusion when both calls committed nonempty lists of operations.
It locates the first call in the execution and considers every posted
batch in its suffix, starting at that call's actual closing ledger.
The [history check](SoraSwap/EdHistory.lean) supplies a direct browser
source for each call and already rules out repeated requests and
signing messages under the same verification key.

For such a pair, the HTTP signing messages differ for **every**
recorded browser source satisfying the release conditions. This
includes the earliest delivery, even through a different profile.
Equal HTTP signature text would therefore imply distinct challenge
inputs with equal remainders. The proof gives this implication without
a collision-resistance assumption. It puts no such restriction on
multiple transfer legs within one invocation. The `headers` field of
[NativeRequest.Report](NativeRequest.lean) carries the result.

## What remains private

The digest projection includes the local payload and body. Treat
these inputs as sensitive. `RequestDigests.independent` requires equality
of the entire projected input list. [ArgumentDelivery.independent](SoraSwap/ArgumentDelivery.lean)
also fixes the payload, the recorded digest fields and the browser code
comparison for its check. Neither result licenses sharing the inputs. With linked observations and the modeled decoder,
`NativeRequest.disclosure` proves that two final outputs agree exactly
when both refuse or both accept with the same visible payment history.
Acceptance and the released financial records can reveal user activity.
The observation excludes logs, timing, intermediate values and other
outputs. See the [scanner limits](PRIVACY.md#checking-the-scanners-credential-list).

The joint payment theorem requires authentic complete observations,
corresponding scanner inputs, the stated decoder, compatible opening
balances and scale, modeled execution and a successful release. It
checks the context's digest values only at the observed inputs. An
[additional transaction check](CALL_PAYLOAD.md) reconstructs the nine
fields of a bounded browser payload from approved inputs and a supplied
local image. The proof requires this comparison to pass. Cryptographic
hardness, secure storage and faithful execution by a browser,
cryptographic library, deployed binary or network remain open. The
[settlement conditions](ASSET_COVERAGE.md#reading-the-evidence) still apply.

## Reproduce

Run `make verify-lean` from the repository root for the full generated
payment proof and source checks. For the application proofs and
independent checks alone, run the following commands.

```sh
(cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 scripts/check_payment_digests.py --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_payment_digests.py'
python3 -m unittest discover -s tests -p 'test_asset_continuity.py'
```

The [Python checker](../scripts/check_payment_digests.py) reconstructs
initial words and SHA-256 constants using integer roots, checks the
BLAKE2b schedule and rotations, and compares ten digest literals with
`hashlib`. Lean evaluates those examples in the kernel, including
[127, 128, 129 and 256 bytes](SoraSwap/PayloadVectors.lean). The
[continuity tests](../tests/test_asset_continuity.py) exercise changes
to the reviewed definitions and theorem statements. These comparisons
supplement the proofs of the general trace relations.
