# Matching a signed call to the compared contracts

A contract name or a code hash can identify a candidate file. For a
receipt, the exact file matters. The bytecode gate checks that the local
file, each compiler input, and the file selected for a signed call agree
byte for byte under the observation and audit conditions below. It also
checks where each imported call goes, including read-only quotes.

The [compiled call proof](CODE_TARGETS.md) identifies the storage key
that supplies each receiver and checks the binding against the complete
local child artifact and its embedded interface. A storage key gives no
evidence of its current value. The observations below address that
separate question.

## Running the checks

Run `make verify-lean-bytecode` for the local comparison and the theorem
for **any** observation passing the checks. The gate covers all 370
public functions, including the 87 that can reach a transfer, mint, burn
or registration. It needs no address snapshot or credentials.

An optional offline check accepts one public JSON capture. Supply the
expected NetworkId from an independent record. With the local artifacts
already compiled and `lake build` complete in `formal/`, run from the
repository root with the paths and network set in your shell.

```sh
python3 -B scripts/check_image_evidence.py "$capture" --network-id "$expected_network"
```

This compares the observation to local files and the ABI profile. It
does not consume bytecode reports. To regenerate the certificates and
specialize the journal theorem to the same observation, run the full gate.

```sh
zsh scripts/verify_lean.sh --bytecode --image-evidence "$capture" --network-id "$expected_network"
```

For a separate certificate run with an already prepared toolchain and
artifacts, the final verifier takes the same paired options.

```sh
python3 -B scripts/verify_contract_proofs.py "$koto" "$iroha/formal/lean" --bytecode \
  --image-evidence "$capture" --network-id "$expected_network"
```

These commands perform no deployment, signing or network capture.
The offline network argument only checks the input. It never changes
the fixed Taira identity or contributes release evidence.

## What belongs in a capture

The input is one UTF-8 JSON object with exactly three fields. Use only
public contract metadata. Never include keys, account files, HTTP
headers, signatures, or transaction bodies.

| Field | Content |
| --- | --- |
| `network_id` | Canonical Iroha NetworkId literal, equal to the independently supplied value |
| `instances` | Array of all relevant instances with at least one address per compiled contract |
| `artifacts` | One complete code reply per distinct pair of dataspace and code hash |

Each instance has exactly the following fields.

| Field | Content |
| --- | --- |
| `contract` | Dotted key from [iroha.contracts.toml](../iroha.contracts.toml), such as `dlmm.dlmm_router` |
| `contract_address` | Canonical V1 `irohac1…` contract address, unique in the capture |
| `dataspace_id` | Unsigned 64-bit JSON integer matching the address |
| `code_hash`, `abi_hash` | Separate canonical Iroha hash literals |
| `imports` | Object mapping each direct dependency's dotted key to the address configured in **this instance**. Use `{}` for a leaf. |

For example, a router row needs a `dlmm.dlmm_pool` slot containing the
actual pool address. A hook needs the router address. Two routers can
share bytecode and select different pools. Capture each of their slots
from the same state as the code records. A missing target fails even
when another instance has the expected file.

Each artifact is the Torii contract-code reply with `network_id`,
`artifact_id` (exactly `dataspace_id` and `code_hash`) and `code_b64`
(the complete canonically padded base64 artifact). The wrapper and
instance rows are an offline projection. The checker does not infer
slots from filenames or assign a pool by its order in the array.

## What the gate proves

1. [ImageCatalog](SoraSwap/ImageCatalog.lean) assigns one key and path to
   each file. It connects each import to the same bytes compared as a
   top-level artifact. [ImageHeader](SoraSwap/ImageHeader.lean) checks
   the production C10 prefix against every local file and the advertised
   ABI of each observed instance. The 48-byte header places the mode at
   byte 6, trace bound at 7 through 14, version at 15 and ABI hash at 16
   through 47. Ordinary execution requires zero mode and trace bound.
   CNTR must follow immediately. [CodeC10Header](SoraSwap/CodeC10Header.lean)
   decodes the directory separately in the [instruction check](CODE_C10.md).
2. [ImageData](SoraSwap/ImageData.lean) and
   [ImageEvidence](SoraSwap/ImageEvidence.lean) check address, network,
   dataspace, code identity, exact reply bytes, slot inventory, and the
   absence of missing, duplicate or unused replies.
   [ImageExpansion](SoraSwap/ImageExpansion.lean) checks short references
   efficiently. A single substitution must reconstruct **both** original
   lists by definitional equality. Different payloads cannot pass by
   assigning them the same reference.
3. [ImageMethods](SoraSwap/ImageMethods.lean) checks the list of successful
   comparison units against the independent source plans. Every declared
   import, including nested views, has a path through the observed
   addresses and the compiler reports. For a restored request, the
   signed contract and method select one of these units.
   [ImagePrediction](SoraSwap/ImagePrediction.lean) follows each prefix of
   every predicted write's call chain with the same resolver used for
   its operands and amount.
4. [WriterArtifact](SoraSwap/WriterArtifact.lean) and
   [ImageReceipt](SoraSwap/ImageReceipt.lean) join the earliest matching
   release, verified transaction target, local deployment record, path,
   file read and observed root reply. The model relates the code hash
   to the marked digest of the complete file. File equality uses the
   literal bytes and requires no collision-resistance assumption.
5. [ImageProtection](SoraSwap/ImageProtection.lean) derives the journal
   conclusion from the [source replay](SOURCE_REPLAY.md) and
   [shared signer checks](EFFECT_AUDIT.md#payments-across-signer-profiles).
   At each successful nonempty invocation, the recorded entry name
   equals the selected rule name. Each wallet's private computation
   gives the gross debit and credit of that exact operation list.
   Every prefix has an exact statement, committed request keys are
   distinct, and the modeled observer cannot obtain a protected key
   or sign arbitrary messages across the history.

## Checking the local releases

[ImageInspection](SoraSwap/ImageInspection.lean) gives a finite sufficient
test for the journal's local checks. It restores each committed request,
checks its root and directory entry, and requires at least one browser
send with the same verification key and canonical request. **Every**
matching send must agree with the file, including retries after the
commit and sends from another profile sharing the verification key.
The signer audit separately establishes the earliest authorized release
before the invocation. An empty event log cannot certify a committed
request.

[ImageReview](SoraSwap/ImageReview.lean) proves the same test can run
on one packet per request. A packet contains the credential index and
complete request, the account, the result of looking up the submitted
address, and one row per matching send. Each row contains the deployment
query (environment, address and expected code and ABI hashes) and the
reported code and artifact digests. The packet checker also needs the
catalog, deployment and file snapshot, and observed images. It has no
input for a private signing key, password, or full browser transcript.

The packet stays identical across different signer populations when
those directory values and selected rows agree. The request and the
number of matching sends are still sensitive. The observer preparing
packets must select all the right rows. The theorem proves consistency
with a possible local verification run given the recorded verdict and
reads. It cannot authenticate a submitted packet or establish that a
process actually ran. The offline image JSON contains no such packets.

## What the file reviewer learns

The signer auditor can keep the packets private. The Lean model defines
three steps for an independent review of the files.

1. [ImageSummary](SoraSwap/ImageSummary.lean) keeps one row if all matching
   rows agree. It returns no summary for missing or conflicting evidence.
   With the body codec fixed, the single-row check gives the same answer
   as inspecting the full log, including on failure. A consistently wrong
   image still fails the file comparison.
2. [ImageDisclosure](SoraSwap/ImageDisclosure.lean) decodes the request
   locally. The notice contains the network, contract address, contract
   key, fully qualified method and one image row. Its type omits the
   credential index, user account, payload, timestamps, nonce and
   signatures. Extraction failures remain in the batch and cause rejection.
   Comparing distinct notices gives exactly the full inspection verdict.
   On success, every committed request has a notice and every notice has
   at least one such request. Multiple requests can share one notice.
3. [ImagePrivacy.output](SoraSwap/ImagePrivacy.lean) returns no output on
   failure. On success it sorts the distinct notices by contract address
   and method. Sorting matters because the intermediate batch retains
   first appearance order.

The `observable` theorem characterizes the **entire sorted output** for
two accepted histories with the same catalog, image observation and local
deployment and file snapshot. The outputs are equal if and only if the
same set of address and method pairs occurred in successful, nonempty
principal invocations. The histories can differ in signer population,
ledger size, order, number of payments and amounts. The result follows
from the actual invocation tags and recorded entry names. It does not
count denied calls or successful calls with no principal operations.

Thus a reviewer learns the distinct targets and can see the corresponding
network, deployment environment and code identities. Changing a target
is observable. The theorem concerns this one output, without timing,
other logs, or auxiliary information. It does not imply anonymity or
protect someone already identifiable by their choice of contract. No
publication or packet exchange occurs in the scripts.

The complete log and faithful extraction are essential. An independently
supplied subset can omit a conflicting release. A standalone notice
cannot establish a signature, user authorization or method execution.
The full signer and ledger audits use the original history.

## What an individual reviewer needs

[ImagePrivate](SoraSwap/ImagePrivate.lean) proves that each such receipt
survives replay with the private inputs restricted to one request. The
ticket, rule, observed instance, file, first release, deployment choice
and signed bytes are the same. The proof permits arbitrary default pool
and basket values wherever those inputs are unused.

In that restricted view other signer accounts are blank, and their
address resolution returns no result. The retained signer resolves only
the submitted address. Other tickets have no operation word or tick
evidence. The two indexed storage readers return no value for other
tickets, addresses or positions beyond the retained word. The catalog,
import resolver, public deployment metadata and shared model inputs
remain available. This result does not establish deletion from the
original store or prevent inference from a disclosed balance.

## How a receipt reaches the native ledger

[NativeBranchOrigin](NativeBranchOrigin.lean) connects each signed
image receipt to a [private choice list](NATIVE_BRANCH_RECOVERY.md).
The generated `branchImages` and `observedBranches` theorems recover
that request's ordered operations and exact ledger transition from its
own slice of the list and its opening ledger, given the retained inputs.

The generated [nativeImageReplay](NativeImageReplay.lean) theorem uses
the same source bundle, rules and writer functions. Given the image
theorem for a particular snapshot and an accepted constrained native
audit, it associates the receipt with a position for **each** operation
in the recorded invocation. Earlier operations in that invocation count
toward the position. This distinguishes repeated payments with identical
amounts and recipients.

[PostedIndex](SoraSwap/PostedIndex.lean) proves uniqueness down to the
invocation, finish state and split of its operation list.
[NativeImageIndex](NativeImageIndex.lean) proves a one-to-one match.
Each committed leg has exactly one relevant event, and each such event
comes from exactly one committed leg. Comparing **full** trace positions
gives the same order as comparing invocation positions and then the
offsets within each invocation. The proof allows uncounted events
between matches.

Each pair carries a signed receipt. Its authorization and balance
transition use the actual invocation's grant policy. The application
states at those two points are the very states related to the native
ledger by the replay proof. Both pairs of states are unique. The
`NativeImageIndex.observable` theorem therefore also characterizes the
sorted file review by the address and method pairs associated with
these physical events. Deriving the association requires the matched
journal. Reading ledger events alone does not recover the signer.

The proof splits the complete native trace on the matching event. The
relevant events on either side equal the mapped principal operations on
the corresponding side of the split. It recovers matching application
and native ledger states before and after the event and proves that both
single steps take those states to their recorded successors. Application
replay assumes admission after the original successful authorization.
The result inherits the [native model and capture assumptions](SOURCE_REPLAY.md#native-ledger-events).

## Which signature authorized this ledger event?

The native bytecode projection builds eight additional theorems. They
share the generated entrypoint, call path, operand and image tables.
These are local Lean verifiers. Generating the theorems does not run a
private audit of a user's account.

| Theorem | Required check | What a successful result connects |
| --- | --- | --- |
| `signedImages` | [NativeImageRelease.release](NativeImageRelease.lean) with a checked snapshot and matching import resolution | Each principal event, its journal row, the approved instruction, the first signing observation and the compared files |
| `stateImages` | [NativeImageState.release](NativeImageState.lean) with a checked snapshot, an opening commitment and state proofs | The same receipts with strict product replay, numeric scales, storage lookups and recomputed quantities |
| `auditedImages` | [NativeImageState.audit](NativeImageState.lean) on an offline capture | Checks the capture before deriving storage owners and import routes and running the state and payment checks |
| `walletImages` | [NativeImageWallet.release](NativeImageWallet.lean) for one enrolled wallet after the capture audit | Each disclosed debit or credit with its position, amount calculation and signed receipt |
| `controlledImages` | [NativeControlAudit.audit and wallet](NativeControlAudit.lean) with original blocks and state frames | Each payment and wallet row with its replayed product inputs, signing evidence and ordered state frame |
| `readerImages` | [NativeStatementReader.replies](NativeStatementReader.lean) with a ticket book and spent nonces | Each disclosed statement with a signed read grant and each debit with its own payment signatures |
| `batchOutcomes` | [Principal path audit](PATH_COUNTS.md#which-batches-succeeded) of the projected methods | Exact possible success flags for fixed receipts and ledger states in the path model |
| `paymentRows` | [NativePathPayment](NativePathPayment.lean) using the signed reader, exact path counts and [payment recovery](SITE_RECOVERY.md) | Each returned debit or credit with its position in the signed call, proof of membership among possible payments, amount bound and any swap or tick quote |
| `idleReader` | [NativeStatementIdle](NativeStatementIdle.lean) for a verified capture on the synthetic test network | One signed request for an idle interval returns an empty statement and consumes the nonce before a repeat |
| `retryReader` | [NativeStatementRecovery](NativeStatementRecovery.lean) using a trusted atomic nonce store | A release requires the first eligible reservation, a finished job and the same audited statement |
| `retryIdle` | [Interrupted requests](STATEMENT_READER.md#concurrent-requests-and-restarts) for the same verified idle wallet | A retry can succeed after interruption before reservation. A lost response after reservation consumes the nonce |

An optional verified capture also gives `observedSigned` and
`observedState` for its particular addresses and replies. Interpreting
a release as a record of actual activity requires faithful observations
and the execution premises of the corresponding theorem. The idle
example uses a constructed review with an empty history.

**Position.** [NativeImageSeries](NativeImageSeries.lean) recovers each
block's checks from the accepted request history. It uses the opening
ledger after all preceding blocks and the approvals, controls and
resolver for this block. [NativeImagePosition](NativeImagePosition.lean)
adds the count of prior principal operations to the index within the
block. Equality of journal positions identifies the exact invocation,
the instruction within it and the application states before and after
that instruction. Auxiliary events stay in the physical trace.

**Signer and code.** Each paying block needs its own qualifying send.
The first qualifying send across the full history can occur earlier.
For each committed request the verifier checks local image notices and
all browser deliveries with that public verification key and canonical
request in the full log, including later retries. The signer proof
separately checks shared secret identity. [ImageEarliest](SoraSwap/ImageEarliest.lean)
proves that prefixes of that log agree on the first observable signing
event for a given key and request whenever both have such an event.

[NativeImageSigning](NativeImageSigning.lean) identifies the restored
ticket with the approved ticket and matches the source site and operand
binding at the same instruction index. The compared file, import path,
transaction signature, HTTP signature, request digest and payment all
use those witnesses. The local file comparison depends on the
deployment selection and read transcript. The wire does not carry the
file bytes. [NativeSignerSource](NativeSignerSource.lean)
binds the admitted credential and derived public key to the observation
used for that charge. The report includes protected debits in wallet
statements and the event witnessing each positive opening requirement.
This does not require a separate signature per leg of a multi-leg call.

**State.** The state audit uses a single snapshot throughout the
series. It looks up contract owners by address, installs the snapshot's
import slots and uses the same opening proofs and intervening writes
for the state and payment checks. Its conclusion assumes a matching
opening commitment, a store of size below 2⁶⁴, the stated absence of
conflicting point proofs and a faithful host event record. Successful
account, asset and map lookups use stable opening values. Indexed
amounts and internal scalar reads use the journal. For `auditedImages`
and `walletImages` the caller supplies
the identifier and subject mappings, numeric layout, block height,
trigger escrow ID, position scan ID and TWAMM scan slot. The verifier
checks scales against that layout and checks formulas where the amount
binding selects a formula. Changes to code or import routing require a
new coherent observation.

**Disclosure.** The two release functions and the capture audit keep
the private witnesses in Lean propositions. The final output is an
optional list of compact records. Under linked observations and the
specified body decoder, two audit outputs agree exactly when both
refuse, or both accept with equal visible histories. The visible history
contains per-block event segments, call orders and opening ledger
readings. These can reveal financial activity. This result covers the
final output only. See [the signer and stream limits](PRIVACY.md).

### Deriving payment inputs

Use [NativeControlAudit](NativeControlAudit.lean) to check the entire
capture or to show a single wallet without supplying a separate tick
snapshot or a control lookup function. Each input interval consists of
an original block and its state frames. The audit replays the nonempty
committed calls in order, starting each interval at the ledger left by
the preceding intervals. A failed replay or duplicate payment ticket
within an interval rejects the history. Other addresses, unknown
tickets and indices beyond the last operation cannot supply a value.

| External read | Source in the checked replay |
| --- | --- |
| `context::block_height()` | The manager clock for the allocation claim or liquidation pass |
| `trigger.escrow_id` | The name in the manager's trigger event for the approved ticket, checked against its identifier mapping |
| `scan.position_id` | The liquidated position that paid this keeper fee or owner residual |
| `scan.twamm_slot` | The slot of the order filled by this four-transfer route |

[ControlResolution](SoraSwap/ControlResolution.lean) proves that replacing
storage readers preserves approval lookup and the four relevant product
steps. The [interval proof](NativeControl.lean) uses that equality when
installing the capture, state proofs and controls. For a sale, escrow,
TWAMM or perpetuals window, [ProductControl](SoraSwap/ProductControl.lean)
runs the corresponding product step before advancing. Other windows
produce no external values and remain subject to the full product audit.

The payment index counts actual transfers. A [liquidation](SoraSwap/LiquidationControl.lean)
can emit zero, one or two. The proof identifies the transfer's role
even if the keeper and owner receive equal amounts at the same account.
A [TWAMM tick](SoraSwap/TwammControl.lean) can skip orders or wrap
between slots. Each fill contributes four transfers. The checker uses
the product state immediately before the tick for both the image proof
and the schedule. [ControlOrder](SoraSwap/ControlOrder.lean) checks
`TwammOrderBySlot` at the first transfer of every fill and checks later
observations of that slot when present. A missing first read, an observed
empty cell or a different order name fails.

[ControlFrame](SoraSwap/ControlFrame.lean) matches the ordered tickets
and payment counts of the replay to the frames with payments. Calls
without payments can still write state. Their effects remain in the
[full journal](NativeControlJournal.lean), which identifies a unique
payment marker for each successful external read and the typed source
of the first slot read for a TWAMM fill.
[NativeControlReceipt](NativeControlReceipt.lean) connects that replay
to the same approved ticket, signed delivery, operand and ledger
occurrence used in the image and amount checks.

The manager's clock and trigger event, the opening product state,
identifier mappings and faithful capture still require independent
evidence. A state-only change to a product book still requires the
appropriate interval boundary. Proving consistency across the checks
does not authenticate these inputs.

### Showing one wallet

[NativeImageWallet](NativeImageWallet.lean) applies wallet selection to
the audit result. A missing, ambiguous, unprotected or mismatched wallet
or any failed audit yields no statement. A selected wallet with no
movements can receive an empty statement. Each row contains the amounts
paid and received, in order. Lean proves that a proposed list passes the
row checker exactly when the audit and selection produce that list.
Every row corresponds to a wallet movement with the same signed
operation and the same state replay as in the full audit.

Two viewers get equal outputs exactly when both receive no statement
or both receive the same ordered amounts. Inserting events with no
movement on the selected balance leaves the statement unchanged if
both histories remain accepted. Success, amounts, order and counts can
still disclose financial activity. Public key selection in these
[wallet projections](WALLET_STATEMENT.md) checks a binding to the
target. It does not authenticate the requesting reader.

The same disclosure criterion holds for `NativeControlAudit.wallet`.
The checker returns only the ordered debit and credit amounts, or no
statement. Neither the payment markers nor the order identifiers are
additional fields in that result.

[Signed statement requests](STATEMENT_READER.md) add a local check on
top of this result. The verifier uses `NativeStatementReader.replies`
and carries the spent nonces into subsequent reviews. Its caller must
bind the channel and snapshot, supply trusted time and persist nonce
updates. A release through the lower-level wallet projection alone
does not apply the request check.

## Checked examples

The [product examples](SoraSwap/ProductControlExamples.lean) check both
liquidation routes, a schedule followed by a paid tick, a sale claim and
an escrow trigger. They also test bounds, replay refusal and duplicate
tickets. The [order examples](SoraSwap/ControlOrder.lean) exercise sparse,
repeated, missing, empty and conflicting observations.
The [encoded slot example](SoraSwap/ControlBytes.lean) writes the
mapping on scheduling and reads it during a tick. A consistent write
and read of a different order still pass the storage check. The
scheduler comparison rejects that substitution.

The [two-hop fixture](SoraSwap/ImageEvidenceExamples.lean) exercises a
view through one of two routers. The [signed fill](SoraSwap/ImageReceiptExamples.lean)
uses a synthetic signer transcript and a four-byte sample file. It pays
ten input units and a one-unit fee. Denying the fee rolls back both legs.
Changed network, address, ABI, or file bytes fail their respective checks.
[Release examples](SoraSwap/ImageInspectionExamples.lean) check the
funded history and its reduced packet. An unrelated deposit is omitted.
Changing the deployment, omitting the file or all matching sends, or
including a conflicting later send through a key alias fails the test.
[Summary examples](SoraSwap/ImageSummaryExamples.lean) cover arbitrary
retries and a single stale record. [Disclosure examples](SoraSwap/ImageDisclosureExamples.lean)
change the nonce, timestamp, account and arguments. Even an unsigned
body can yield the same valid file comparison. A malformed body, different
network, changed file, or method owned by a different contract fails.
The [physical position example](NativeImageIndexExample.lean) funds two
identical transfers in separate invocations. An account creation falls
between them. The principal indices are 0 and 1, and their positions in
the full trace are 0 and 2. Lean checks the balances in both ledgers,
the bijection and rejection of either swapped position. This fixture
tests the accounting and deliberately omits signer tags.

The [signer example](NativeImageSigningExample.lean) checks two file
endings and four inline forms of a public test seed. It rules out
substituting the public key for the seed. The [reserve example](NativeImageReserve.lean)
uses [a delivery with a computed file digest](NativeImageDelivery.lean).
Its single transfer passes the joint release. Changing one byte in the
local file or echoing the seed across two inspected files at any split
point prevents release. Its singleton catalog checks a four-byte sample.
It does not exercise the full deployment or the opening state proofs.

These are mathematical examples with simulated inputs.

## Limits on the conclusion

[Python](../scripts/image_evidence.py) checks the JSON shape and duplicate
fields, canonical Iroha literals and checksums, address and dataspace,
base64 and the domain-separated marked BLAKE2b-256 digest of each reply.
The [projector](../scripts/check_image_evidence.py) supplies normalized
values to Lean. The compiler, extraction of method tables, proof reports,
filesystem reads and faithful projection of those values remain trusted.
The Lean proof does not parse an arbitrary binary or JSON response.

An accepted capture establishes consistency. Its provenance, freshness,
coherent block state, correct import slots and relationship to actual
host execution still need independent evidence. The signed journal
theorem additionally assumes matching storage resolution, approval and
product checks, the correct body codec, a coherent signer directory,
the full event and ledger audit, and accurate records of the matching
releases and local checks. Supplying a capture specializes this theorem.
It supplies no journal, user authorization, signer transcript or host
execution by itself. Private inputs and secrets remain subject to the
[observer and transport assumptions](PRIVACY.md). The proof does not
establish cryptographic hardness, endpoint security or remote SCCP
settlement.
