# Comparing the signed browser transaction

The browser's fee quote, contract arguments and two payload byte
strings are separate observations. [PayloadBinding.inspect](SoraSwap/PayloadBinding.lean)
rebuilds a transaction from the approved fields and a supplied local
artifact. It compares the result byte for byte with **both** the local
and submitted payloads.

[NativeOperation.Signed](NativeOperation.lean) and the
[wallet debit proof](NativeWalletAuthority.lean) carry a certificate for
this extra comparison at the same delivery, ticket, typed values and
signature. [PayloadReceipt.exact](SoraSwap/PayloadReceipt.lean)
characterizes success in both directions. This is an additional Lean
check on recorded evidence. The ordinary payment proof supplies the
certificate. It does not assert success of this check on every receipt.

## Before signing

The [shared caller](../scripts/serve_contract_console.py) sends the
[helper](../tools/contract_deploy/src/call_intent.rs) a four-byte
little-endian JSON length, the JSON intent and the entire decoded
transaction on stdin. The helper reads up to one byte beyond the 16 MiB
payload limit so a long suffix cannot be mistaken for a valid prefix.
It also limits JSON to 2 MiB. It compares the payload with
`TransactionBuilder.encode_payload()` before returning the network and
transaction ID. A digest match cannot override unequal bytes.

[IntentFrame](SoraSwap/IntentFrame.lean) proves round trip and uniqueness,
including rejection of truncation, extra bytes and a changed payload for
the same JSON. The split treats JSON as bytes. Successful decoding as a
call is an additional native requirement.
[IntentHandoff.exact](SoraSwap/IntentHandoff.lean) gives necessary and
sufficient conditions for the frame and byte comparison to succeed.
`wire` ties the canonical base64 input to the transaction field of the
signed request. For fixed JSON and payload, changing other credentials or
subprocess outputs cannot change this input. The frame reveals both fields
to the helper and must be kept out of logs.

[Protocol.Exchange.checked](SoraSwap/Protocol.lean) derives the length
bounds and exact payload equality from the modeled guards for **any**
digest function. [ArgumentVerifier.payload_mismatch](SoraSwap/ArgumentVerifier.lean)
proves a mismatch blocks the modeled signing step, even for a constant hash.
These results assume the verifier flag reflects the reviewed checks.
The helper's two reply fields alone cannot prove this.

For a certified delivery, `IntentHandoff.asset` reduces the additional
receipt check to matching the reconstructed transaction to the local
builder. The equality of the prepared and local bytes now follows from
the signing path. The reconstruction still needs the supplied artifact,
approved inputs and faithful native encoding.

## Nine fields in order

The model covers the browser's network-domain contract call with an
explicit lifetime, authority-paid gas and no transaction nonce or
attachments. [CallPayload](SoraSwap/CallPayload.lean) uses the bare
compact payload. Each row has its own length prefix.

| Field | Value checked |
| --- | --- |
| Domain | Network variant 0 and the marked 32-byte network ID of the signed HTTP request |
| Authority | Counted 50-byte account identifier computed from the verified public key |
| Creation | Positive 64-bit creation time in milliseconds |
| Executable | [Bare contract call](CALL_FRAMES.md) including the target, marked code hash and optional [argument record](IDENTIFIERS.md) |
| Lifetime | A present 64-bit duration matching the approved 900,000 ms browser window |
| Transaction nonce | Absent. The HTTP authentication nonce belongs to a different message. |
| Fee | Authority payer, ordered charge limits and present gas limit |
| Metadata | Ordered contract address, code hash, entrypoint and optional argument object |
| Attachments | Absent |

The executable field's length prefix starts at byte offset 106.
[PayloadFields](SoraSwap/PayloadFields.lean) proves recovery of the
ordered fields with any suffix. The transaction parser checks the
whole re-encoding. It rejects a changed tag, field length, extra byte
or other alteration as the original transaction. This projection
requires a bare payload shorter than 16,384 bytes so that all compact
lengths fit in one or two bytes. Larger payloads and other transaction
variants need separate encoders.

## Why all current writers fit

[PayloadCapacity.exact](SoraSwap/PayloadCapacity.lean) proves an
if-and-only-if result for a certified call with a 60-byte address.
Reconstruction succeeds precisely when the supplied image fits the
16 MiB limit and matches the approved code hash, the argument profile
admits the identifiers, the fee terms are encodable, the network has
its marker bit and the creation time fits an unsigned 64-bit integer.
The browser certificate already provides the positive time, lifetime
and gas bounds. [ContractTarget.domain](SoraSwap/ContractTarget.lean)
derives the address width from the [V1 address structure](CALL_FRAMES.md#contract-addresses).

The proof derives the following conservative bounds. No maximum-size
example or payload-length assumption is needed.

| Encoded component | Upper bound in bytes | Derivation |
| --- | ---: | --- |
| One quoted value | 512 | [All seven value types](SoraSwap/ArgumentSize.lean), including 255-byte names and [JSON escapes](SoraSwap/QuotedSize.lean) |
| Argument object | 7,035 | [All 87 ABIs](SoraSwap/ObjectSize.lean) have at most 13 parameters, each with a quoted key of at most 27 bytes |
| Contract executable | 4,860 | Literal address, code hash, method, argument record and framing |
| Metadata | 8,401 | Four ordered entries including escaped address and method, code hash and argument object |
| Fee | 266 | Gas and up to two charge limits |
| Full bare transaction | **13,660** | [All nine fields](SoraSwap/TransactionSize.lean) with their length prefixes |

Thus the reconstructed bytes fit below the 16,384-byte compact layout
cutoff. `PayloadCapacity.receipt` transfers the bound to the prepared bytes
when the local builder agrees with the reconstruction. This assumption
remains explicit. The 16 MiB transport limit also covers other payloads.

## Fees and approvals

[PayloadCharge](SoraSwap/PayloadCharge.lean) parses the asset ID of
each charge, encodes its UUID and uses a minimally encoded signed
mantissa and a four-byte scale. This is the bare fee quantity format.
The quantity pointers inside contract arguments use their own
[numeric frame](NUMERIC_FRAMES.md). The fee decoder recovers component,
canonical asset spelling, mantissa and scale. A redundant trailing
fractional zero is refused. The UI's digit count is checked in the
quote and omitted from the encoded terms.
[QuoteTerms.exact](SoraSwap/QuoteTerms.lean) requires a canonical asset
address for each UUID and either zero scale or a mantissa with no
trailing zero. `same` proves that successful fee encodings agree exactly
when gas and all ordered charge terms agree.

[PayloadFee](SoraSwap/PayloadFee.lean) proves that decoding an accepted
fee returns the approved gas limit and charge terms in order. It uses
the browser's quote bounds, including at most two ordered components
and positive amounts. The proof concerns authorized limits. It makes
no inference about the actual fee collected or how a chain resolves
the applicable asset and rate.

## Signature and receipt

Given the certificate, success proves that the request's
`transaction_payload_b64` is the base64 encoding of the reconstructed
bytes. The authority is derived from the same key used in the verified
[inner and outer signatures](DIGESTS.md). The approved creation time,
lifetime, fee and signature also match their submitted fields.

The signing message is the marked BLAKE2b-256 hash of the bare payload.
The transaction ID hashes the external entrypoint variant and its
length-prefixed payload. Lean proves the preimages differ. It requires no
assumption that the digests differ. If the modeled browser accepts a
response using this recomputed ID, its transaction and entrypoint hashes
and both receipt hashes equal the ID, with the same stable preparation.

## What can be recovered

[PayloadMetadata](SoraSwap/PayloadMetadata.lean) shows that the canonical
argument bytes are available directly from the fourth metadata entry,
or empty when that entry is absent. The reader needs no signing key,
account directory, ABI or identifier profile. It operates on a known
checked payload. Use the comparison before treating these bytes as an
approved call.

Given the operation's [argument evidence](SoraSwap/ArgumentOperands.lean),
[PayloadDisclosure.both](SoraSwap/PayloadDisclosure.lean) proves that
the record reader, with the ABI, chain and profile, recovers the same
bytes as the metadata reader and that they reproduce the stable
argument digest. Holding the public key, network, target, ABI, arguments,
expected code hash, time, fee terms, image, chain and profile fixed,
reconstruction is independent of the other credential and delivery
fields. Equal submitted bytes also determine the same account identifier,
network, timing, fee terms and argument bytes. This does not establish
equality of private keys.

[IntentFields.project](SoraSwap/IntentFields.lean) recovers the
estimated browser call's normalized JSON values from the posted
request, two prepared hashes and the transaction. The verifier sees
these top-level fields in order, with the optional payload omitted
when absent.

1. The submitted authority, address, entrypoint and optional payload
2. The quoted fee, creation time and lifetime
3. The code hash, argument digest and transaction signing message in hex

Replacing the fee and creation time leaves their original positions
unchanged. The last field is computed from the same transaction bytes.
Neither a signature nor a private key is an additional input to this
projection. Before submission, `independent` holds even for attempts
that fail, given a fixed preparation, fee rendering and writer including
its nested key orders. It describes the bytes constructed, without
asserting that a subprocess runs.

**The HTTP body loses insertion order.** The
[HTTP serializer](../scripts/check_canonical_request.py) recursively
sorts keys. The verifier preserves the original order. For instance,
a payload whose keys arrive as `z, a` and one with `a, z` can yield
the same HTTP bytes and argument digest but different helper frames.
The [regression test](../tests/test_native_intent_frames.py) captures
the actual bytes before the HTTP signature and at the helper boundary.

`IntentFields.ordered` models the extra information as the list of
keys of every object in the payload and quoted fee, in traversal order.
It takes the compact sorted values from HTTP. Given a writer that uses
those orders and a decoder recovering both orders and normalized rows
on the two calls, identical frames are equivalent to agreement on
those orders, posted values, two prepared hashes and transaction bytes.
The transaction digest function must be shared and the measured prefix
sizes must match. `same` and `exact` cover one fixed writer including
its orders. The forward construction needs no decoder.

The [browser](../scripts/check_call_budget.py) and
[helper](../scripts/check_privacy.py) source checks pin the respective
dictionary constructions. The correspondence assumes Python insertion
order, stable inputs through callbacks and faithful formatting. This
field projection covers the estimated browser paths after address
selection. Shell inputs have separate timing and selection rules.

[IntentCredentials](SoraSwap/IntentCredentials.lean) composes that
projection with the [browser credential filter](NESTED_DISCLOSURE.md).
A nonblank classified member anywhere in the input request blocks the
modeled handoff. Given a faithfully copied payload and a decoder that
recovers the top-level rows with normalized nested values, `recovered` proves that parsing an emitted
frame returns the original transaction and a payload that passes the
same filter. This also covers calls rejected by the helper. No outer
key is a classified credential, signature, public key or Base64
transaction field. The transaction itself is carried as raw bytes.

For a delivery, `delivered` recovers the local builder bytes and proves
that the verifier and signed HTTP message carry the same normalized user
payload. It assumes the two JSON codecs and fee framing described in
the linked proofs. The filter checks user argument names. It does not
classify the contents of fees or arbitrary text under other names.

[IntentDisclosure.frame](SoraSwap/IntentDisclosure.lean) gives a
two-way statement for two signed payment records with checked operand
provenance under the same ABI, chain and identifier profile. The helper
receives identical frames exactly when the JSON bytes agree and the
transactions agree on the following observations.

* Request network and public account identifier
* Literal contract address, marked code hash and method
* Argument fields up to permutation
* Creation time, gas limit and ordered fee terms

The lifetime is fixed by the browser protocol. The proof allows different
private inputs, keys producing the same account identifier, and artifacts
with the same marked code hash. A changed spelling or field order in the
JSON prefix remains observable even when the transaction bytes coincide.
The result covers the verifier's input for successful checked calls.
It places no restriction on what a user puts in an argument, what a
helper can read from a configuration file, or how failures are observed.

Treat the payload as sensitive. The disclosure result does not hide
data entered into public fields, protect external logs or prove that
a device keeps private keys secret. The new results are proof witnesses.
The wallet statement retains its existing output format.

## Evidence and limits

```sh
make verify-lean
make verify-native-intent
python3 scripts/check_call_payload.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_call_payload.py'
```

The [source checker](../scripts/check_call_payload.py) pins selected
local and Iroha source and compares a synthetic example for each of
the 87 writer signatures with a saved inventory digest. A separate
[offline Rust comparison](../scripts/check_native_intent_frames.py)
takes the shared caller's binary stdin at a mocked process boundary and
runs the actual frame parser, call decoder, authority check and payload
comparison. It runs 90 synthetic cases and repeats them with the 19
compiled contracts containing the 87 writers. The compiled run calls
Iroha's `trusted_contract_intent` and compares its admitted invocation,
argument record and metadata to the independent encodings. Both runs
build and decode the transaction, check both hashes, flip one bit at
every payload byte position and test short and extended inputs.

The same target also builds the production `verify-call` binary and
sends it the 90 compiled frames over stdin. It requires an exact
two-field reply with the expected network and transaction ID. Each
case also runs with one payload bit flipped, the last byte removed,
one byte appended and the old JSON-only input. Each of those 360
commands must exit with status 1 and empty stdout. The process uses a
private temporary directory, a synthetic network and the published
RFC 8032 test 1 pair in the native client's canonical spelling. It
receives no operator environment or config. The command verifies
locally without signing or contacting a node. These executable tests
sample the correspondence with the Lean model.

`make verify-native-intent` requires cached Cargo dependencies and local
compiler outputs. Use `scripts/compile_contracts.sh` to generate them.
The [drift tests](../tests/test_native_intent_frames.py) exercise missing,
swapped and inconsistent artifacts on temporary copies. They also check
both payload-presence cases and show how reordering nested JSON changes
the frame while preserving the parsed values and argument digest. Build records
bind the selected files. They do not establish compiler correctness or
source freshness. The [kernel examples](SoraSwap/CallPayloadVectors.lean) check fee bytes, metadata,
the full payload and both marked hashes.

| Example | Fee bytes | Metadata bytes | Payload bytes |
| --- | ---: | ---: | ---: |
| DLMM hook tick with no charges | 25 | 226 | 497 |
| Reserve funding with one charge | 76 | 257 | 768 |
| n3x claim with two charges | 139 | 388 | 1,016 |

The examples use synthetic images, public test inputs and fixed timing.
They are encoding tests, with no live signing or execution. The proof
assumes authentic observations, the reviewed JSON and fee conversion,
profile and resolver decisions, valid native inputs and faithful
handoff to the modeled verification functions. Source checks and
examples leave full equivalence with the compiler, browser, Rust
libraries, VM and chain open. Cryptographic hardness, operating-system
key isolation and governed settlement remain separate requirements.
