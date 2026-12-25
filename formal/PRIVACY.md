# User data and signer proofs

For C10 images the [capture and disclosure proofs](CODE_C10.md)
identify the fields and locations visible in recorded asset writes.
[The incremental scanner](SoraSwap/CodeC10Scan.lean) checks raw and
decoded views across arbitrary byte partitions. Its
[read-status check](SoraSwap/CodeC10Readback.lean) requires all reads of
the publication, frame and combined streams to succeed. An interrupted
read that delivers a clean prefix still blocks approval for the whole
history. These Lean models assume complete input selection and faithful
capture when all reads succeed. They do not establish confidentiality
for public ledger data.

[Ledger locality](SoraSwap/LedgerLocality.lean) identifies the fields
used by the built-in eligibility checks. Two ledgers can differ elsewhere.
The external admission policies must return the same decision for the
operation whenever the selected fields agree.

| Operation | Fields required by eligibility on the named asset |
| --- | --- |
| Registration | Policy and supply |
| Transfer | Policy and source balance |
| Mint | Policy |
| Burn | Policy, source balance and supply |

Under these conditions, every prefix of the same ordered batch has the
same success or failure on both ledgers, and successful prefixes agree on
the selected fields. If a receiver becomes a sender later, the view must
include that balance. An external admission policy may require a wider
view. A [regression](../tests/test_ledger_locality.py) demonstrates that
a policy consulting a hidden receiver balance can change the outcome.

The [N3x two-run proof](SoraSwap/CodeC10N3xLocality.lean) covers whole
journals, including rejected attempts. It fixes the book, paid fees,
requests, actors, initialization, asset permissions and scale-readiness
decisions. It compares the hub policies, token supply, vault collateral
and the balances of actors who can be charged. Each plan's grants must
respect that view. Scratch tables, evaluation depths, unrelated balances
and the admission implementations may differ. The resulting acceptance
bits, committed operations, closing book, paid fees and viewed ledger
fields agree. With fixed names and scope the three modeled byte streams
also agree. For two different signer populations or sets of private
strings, each scan must pass separately to obtain both prefix guarantees.
This result says nothing about timing or unobserved runtime channels.

The [N3x disclosure check](SoraSwap/CodeC10N3xDisclosure.lean) computes
the same three streams from ordered hub plans. It scans the concatenation
across calls and checks each possible byte cut. On approval, covered
signers' seed representations and the specified raw, JSON, URL and Base64
forms of listed private strings are excluded under the scanner's codec
assumptions. [The history theorem](CODE_C10.md#n3x-caller-and-committed-history)
relates this check to the symbolic caller. A committed history excludes
failed calls. If an observer can see attempted writes too, those bytes
must also be represented in that observer's scan.

With resolvable names, the ordered operations determine the structured
packets and can be distinguished by them. Under the custody invariant,
matching scales and the opening ledger bounds in the
[amount proof](SoraSwap/CodeC10N3xAmountsRead.lean), either structured
channel lets an observer decode the committed operations. Adding the
opening ledger lets that observer reconstruct the closing ledger.
A passing private-data scan still permits this disclosure.

The [byte execution theorem](SoraSwap/CodeC10N3xSettlement.lean)
compares the decoded mint or redemption quote and its rejection status.
Two runs must agree on the request, configuration, book, initialization
and scale check. Their actors, initial registers, memory, scratch data,
stack addresses, handle encodings and host implementations can differ
subject to the [runtime assumptions](CODE_C10.md#n3x-caller-and-committed-history).
Authorization and balances can still affect settlement. The comparison
excludes raw handles, other memory, timing and public actor fields.

**Combining output channels.** An observer can read a fragment of a
publication followed by a fragment of an argument frame. A token can
span their join even when all three standard channel scans pass.
The [range check](SoraSwap/CodeC10Slices.lean) verifies a specified
sequence of channel, byte offset and length triples. Offsets count
UTF-8 bytes from zero. A read must succeed, stay within the selected
stream and match the concatenated bytes in order. Splitting these bytes
into different successful reads preserves the verdict. The checker
keeps a single cursor across the joins and checks every prefix, including
a cut inside an escape. [Synthetic cases](../tests/test_c10_slices.py)
cover the cross-channel join, escaped text and an idle signer.

Under the C10 coverage, recording and name assumptions, `disclosure`
binds the selected bytes to the observed packets. The ordered operations,
registration domains and fixed public names and literals determine the
selected bytes. For [N3x histories](SoraSwap/CodeC10N3xViews.lean), the
two runs can have different signer populations and protected strings.
Each must pass its own check. At every prefix the proof excludes covered
key spellings and nonempty private text forms in raw, decoded and
supported quoted readings, including substrings. This guarantee applies
to the checked order. A different combination, including extra bytes
from another source, needs its own check. This is an offline verifier.
It does not establish that every client capture passes it.

[Privacy.lean](SoraSwap/Privacy.lean) checks security properties of selected SoraSwap boundaries. [PrivacySource.lean](SoraSwap/PrivacySource.lean) records the corresponding source expressions. All results below refer to the Lean model. The table distinguishes predicates extracted from the application from recursive algorithms modeled by hand.

The [compiled instruction proof](CODE_FLOW.md#executions-and-private-inputs)
excludes direct debug output, private VM input and test actor signing
syscalls at every instruction in the checked files. The [call setup
proof](CODE_TARGETS.md#argument-integrity-and-privacy) fixes the outgoing
argument sources at all 14 cross-contract sites. Two executions agreeing
on those words and the specified frame inputs emit the same modeled
frame, regardless of unrelated incoming register values or stale
argument-table contents. The allowed words themselves may be sensitive.
The [direct asset observer](CODE_TARGETS.md#direct-asset-instructions)
distinguishes exactly the published argument values for the same
operation, assuming preservation of payloads and fixed registration
constants. For example, unrelated registers can differ while a changed
transfer amount remains observable. The [selection and sequence
proofs](CODE_ORIGINS.md#disclosure-boundary) extend this to ordered
observations of operations and interpreted arguments. To hide private
data or keys from this observer, changing them must leave the sequence
of operations and selected values unchanged. Count and order also matter.
Other channels, earlier computations and live key custody remain open.

The [private transfer helpers](CODE_ORIGINS.md#the-private-transfer-helpers)
narrow the required inputs further. For 13 helpers the observation
depends on captured words, scope and any named settlement asset.
For margin and perpetuals the model also observes whether the tests
accept the specified success path. Given the same modeled host and
interpretation, the four captured words and, when present, one selected
collateral word suffice. This assumes the stated memory separation.

The [complete helper proof](CODE_MOVE.md#attribution-and-disclosure)
also covers skipped calls and aborts. A failed payment can expose
both accounts, the selected market key or a conversion attempt.
Under matching reads and grants, changing unrelated wallet balances
preserves receipt order, success and visible closing balances.
The modeled release checks the entire concatenated rendering for
covered key material and selected private text, including matches
across receipt boundaries. This does not protect raw host records
or guarantee that a deployed client runs that check.

The [C10 liquidity executor proof](CODE_SEED.md#user-data-and-keys)
shows that public views disclose all executor fields. Two snapshots
around one seed reveal both deposits, the issued shares and the slot.
The host sees permission JSON before the name check. The
[window proof](SoraSwap/CodeC10SeedTotals.lean) derives the closing
snapshot from the accepted credits. Refused attempts contribute no
public volume, even when the host observed their inputs. With fixed
pause requests and decisions, an [adaptive view reader](SoraSwap/CodeC10SeedObserver.lean)
cannot distinguish changes to permission requests by these replies and
storage reads alone.

The [cover proof](CODE_COVER.md#user-data-and-keys) describes all
twelve public views, including policy terms and the most recent
observation. Changing the owner alone does not change these replies.
The host can observe the owner, and a direct claim tests ownership.
The journal proof links browser submissions to the exact compiled
payment and states the conditions for secret exclusion.

The [farm privacy proof](CODE_FARM.md#user-data-and-keys) distinguishes
public position data from the owner used by the authorization check. VM host publications
include the owner during a comparison, even when it fails.
For mixed sessions, the addressed rows including their owners and
relevant admission decisions must agree. The publication guard checks
a complete rendered stream and can refuse it.

The [portfolio margin proofs](CODE_MARGIN.md#user-data-and-keys)
separate public account data from identities used by the host. A
failed owner comparison can publish the owner. Lean checks adaptive
receipts, admission decisions and exclusions for the full rendered
stream under explicit coverage assumptions.

The [operator registry proofs](CODE_OPERATOR.md#user-data-and-keys)
cover public scores and deadlines, host publications and signed
receipts. Owner checks may reveal the stored owner to the host on
rejection. Lean relates adaptive calls with differing private records
and checks the rendered output including surrounding bytes.

The [referral registry proofs](CODE_REFERRAL.md#user-data-and-keys)
distinguish the public views from host observations. The member view
returns both sets of counters. A rejected claim can publish the stored
owner to the host. Lean relates adaptive sessions with different owner
identities outside the claim scope and checks the complete rendered
stream against each supplied set of secrets.

The [intent router proofs](CODE_INTENT.md#user-data-and-keys) cover
the public state query, host publications, admission decisions and
rendered output. The nonce is public. An unsuccessful fill can still
disclose proposed transfers to the host. Adaptive comparisons require
matching accessible records, registration, payer balances and compatible
admission rules. The release theorem requires complete coverage of the
output stream and the secrets to exclude.

The [escrow proofs](CODE_ESCROW.md#user-data-and-keys) separate
public views from host observations. The condition code is public.
The host sees the supplied trigger JSON. With matching accessible
records, registration and payer balances, a public authorization
rule yields the same adaptive responses despite changes to other
wallets. Output protection requires a successful scan of the whole
rendered session and complete coverage of sensitive inputs.

The [bridge receipt proof](CODE_BRIDGE.md#user-data-and-keys) covers
adaptive calls with the same public inputs and storage scope. Only the
occupancy of duplicate listing and outbound IDs matters. Admission
decisions remain observable. The signed payment proof binds the request
and browser preparation to the journal row under the checked directory.
The output check includes token fragments split across receipts.

The [RWA query proof](CODE_RWA.md#user-data-and-keys) characterizes
the results of all six public queries, including adaptive sequences.
Ticket prices, shares, payouts, deadlines and statuses are public.
Holder and controller accounts can appear in host publications and
ledger transfers. The release proofs require credential coverage and
a scan of the entire rendered stream, including surrounding chunks.

The [vault receipt proof](CODE_VAULT.md#user-data-and-keys) separates
the proposed payments and concrete host publications from ledger
admission. Even a rejected claim can publish two accounts for the
ownership comparison. Unrelated requests and private signer material
cannot affect the modeled receipt when the stated inputs agree.
The output theorem requires a passing scan of the complete rendering.

The [N3x return proof](CODE_ORIGINS.md#n3x-authority-across-private-calls)
separately establishes preservation of the authority under isolated
frame reads.

The [DLMM router disclosure proof](CODE_ROUTER.md#public-data-and-signing-keys)
covers each new history row and the complete concatenated payment
interval. The public reader reveals the trader and block height even
though both are absent from the event payload. For a fixed audited
history, [row attribution](SoraSwap/CodeRouteAttribution.lean) links
each changed reply to exactly one charged request and earliest browser
delivery. Protection of the rendered output for both credentials
depends on passing the scan for the complete interval. The
[bin replay proof](CODE_BIN.md#receipts-and-privacy) extends that
scan to the selected payment's compact requests and decimal replies.
For fixed public inputs and effective asset ticks, changing private
host data leaves the quote result and reconstructed trace unchanged.

The [pool disclosure proof](CODE_POOL.md#data-and-key-boundary) reads back
the published fill list and staged payments. It checks private text and
credential coverage across field boundaries, including bytes supplied
before the first bin and after the payout.
The [C10 invocation check](CODE_C10.md#dlmm-pool-swaps-and-private-results)
screens the pool's pointer and final quantity envelope together with
the router's pointer and envelope when present, and the adjacent reads.
A [second scan](SoraSwap/CodeC10DlmmPackets.lean) inserts the transfer
envelopes at the boundary between the earlier reads and the pool pointer.
Both scans check every contiguous fragment against the reviewed signers,
declared private text and the private paths and values from the same
state openings. The checker returns only the original stream.
These are checks on captured outputs. They require accurate labels,
complete captures and coverage of the protected credential forms.
The [planner proof](CODE_PLAN.md#host-records-and-the-heap) shows
that stale unindexed records and unrelated links cannot change the
payment proposal. The active anchor's link remains relevant after
its price disappears. Unused allocation bytes can retain old data.
The [fill-loop proof](CODE_FILL.md#data-and-keys) includes optional
relative read offsets in the scanned output. It also compares proposed
and committed state across different scratch data and list locations
on both success and refusal. The refusal trace can reveal how many rows
were read. The key exclusion theorem concerns scanned successful receipts.
For [batches from different signing profiles](CODE_FILL.md#batches-from-different-signing-profiles),
every participant's scan must accept the complete concatenation. The
receipt bytes are determined by the ordered trade fields when both
releases pass. The scan decision itself can depend on private inputs.

The [N3x data boundary](CODE_BASKET.md#data-and-key-boundary) describes
which inputs can affect quotes and settlement receipts. It relates a
reviewed request to the signing profile and carries a passing private-data
scan over to the committed disclosure.

For an audited journal, the [compiled receipt](CODE_ORIGINS.md#signed-operations-and-receipts)
retains the modeled key protection predicate and identifies the
expected writer. The reviewer can recompute the ledger fields using
the signed request's restricted lookup tables. The projection still
includes shared configuration and the approved request itself.

The [committed argument proof](CODE_ORIGINS.md#what-the-committed-arguments-reveal)
makes the financial disclosure precise. A complete, correctly interpreted
sequence of committed principal calls plus the account and asset
dictionaries reveals the ordered ledger operations. Given the initial
state, it reveals final balances, supply and issuance policies. A change
in final state therefore implies a change visible in this sequence for
the same initial state and dictionaries. Identical final balances alone
do not hide the order, amounts, scope or registration domain.

[CodeLogProtection.result](SoraSwap/CodeLogProtection.lean) uses an
audited history, individual compiled event histories, alignment to
committed rows, canonical identity spelling and a passing
[offline scan](SoraSwap/PrivateCoverage.lean). It proves that scanning
the reconstructed argument list with the actual scopes and registration
extras checks the same UTF-8 stream as the modeled publication. The
stream joins values in order, without separators, across arguments and
events. The proof excludes the covered signer seed forms and the supplied
nonempty private strings in their modeled plain, JSON-escaped, URL-quoted
and base64 forms, including after escape decoding. It also retains the
ideal key protection condition for the signer identified by each receipt.

This is conditional on a passing scan with all relevant credentials and
the chosen private strings. The theorem does not run a scan on live user
data. No secret needs to be sent to a contract or public observer. The
result excludes neither inference from legitimate financial activity nor
leakage through other encodings, pointers, rejected calls, timing, logs,
wallet storage or the signing device.

The [signed wallet reader](STATEMENT_READER.md) checks a one-use
authorization for one balance and snapshot. Its disclosure theorem
covers readers who adapt their next request to earlier replies. It
specifies the observable decisions and amounts and the assumptions
about private storage, enrollment and transport. For a fixed
[retry schedule](STATEMENT_READER.md#concurrent-requests-and-restarts)
the final flags and replies can differ between two reviews with the
same public claims and initial flags exactly when the private reads
differ at a winning request that finishes.

The [image receipt proof](IMAGE_EVIDENCE.md#what-an-individual-reviewer-needs)
keeps the same signed file and operation list when replaying one request
with other signer accounts, unrelated addresses and unused indexed
readings withheld. The [release check](IMAGE_EVIDENCE.md#checking-the-local-releases)
also has a reduced input. Its result is independent of unrelated events
and other directory entries given the same request, selected lookup
and matching target and digest rows. The signer audit still needs the
original event history.

[ImagePrivacy.observable](SoraSwap/ImagePrivacy.lean) gives an exact
[disclosure result for file review](IMAGE_EVIDENCE.md#what-the-file-reviewer-learns).
For accepted histories and fixed public snapshots the sorted output
discloses the set of contract addresses and methods with successful
nonempty principal invocations. Order and multiplicity do not affect
this output. The theorem does not cover the intermediate packets,
other channel observations or deductions from the disclosed targets.

The [combined payment audit](IMAGE_EVIDENCE.md#which-signature-authorized-this-ledger-event)
uses the earliest matching browser send in the entire history. Its
[signer certificate](NativeSignerSource.lean) ties the supplied material,
derived key and both signatures to that observation. The proof excludes
the modeled seed forms for the signer and aliases from the inspected
stream. It also excludes each listed nonempty private text and its
modeled JSON, URL and base64 representations before and after escape
decoding. Coverage depends on which streams, encodings and private
values the caller supplies. The audit can disclose success, failure
and the accepted financial history.

## Reconstructing secrets from separate outputs

An observer might copy the end of a private field from one release,
then the beginning from a different output. The offline
[fragment checker](SoraSwap/FragmentBudget.lean) allows up to a chosen
number of contiguous pieces. The observer may leave gaps, change order,
reuse bytes and overlap pieces. Lean proves that the greedy search
accepts a reconstruction exactly when such a list of pieces exists.

[Window checks](SoraSwap/FragmentWindows.lean) reject if the observer
can assemble any contiguous part of a protected value of at least the
chosen width. For a shorter value, the whole value is protected. A zero
budget, zero width or empty target fails. For example, a two-piece
budget can join `chi` and `ps` from different messages. A width of three
also catches just `hip` from `h` and `ip`. See the
[positive and negative examples](SoraSwap/FragmentExamples.lean) and
[exhaustive small-input comparison](../tests/test_fragment_budget.py).

[Credential enrollment](SoraSwap/FragmentSecrets.lean) checks active
signers, listed idle signers and supplied sensitive texts against the
selected inventory. The proof covers the raw seed, hexadecimal digits
with ASCII case folding, the modeled Base64 forms and every complete
[modeled spelling](SoraSwap/SignerSpelling.lean). For confidential text it
covers nonempty original, escaped JSON, quoted URL and Base64 forms from
the supplied codecs.

The [success review](C10PrincipalPrivacy.lean) and
[rejection review](C10PrincipalRollback.lean) use this policy on the
following views, each with a whole-view escape decoding as well.

* The released bytes and audit read stream, including the principal
  operand bytes on success.
* Publication, frame and combined host streams, posted bodies, browser
  transaction payloads and the [projected public client fields](SoraSwap/PrincipalPrivacy.lean).
* Encoded host instructions, gas quotes, committed ledger events and
  status. A missing encoding rejects the review. Native handler failure
  has no committed events to select. In the synthetic
  [split status example](C10PrincipalRollback.lean) the diagnostic
  contains `0p`. A two-piece review also detects a protected `1p` by
  combining one byte from the full quote with one from the status.
* Additional releases and extra views supplied for this comparison.

[Selected request fields](SoraSwap/FragmentOutput.lean) have a separate
response policy on success. It binds the selected root arguments to
guest memory and checks their wire and modeled text representations.
It also checks the collected child arguments, including their nonempty
payloads. This comparison uses the response and `policy.releases`.
The request and asset instructions can legitimately contain those
fields. `policy.extra` participates only in the credential review.

The budget, width, fields, codecs and captured history are inputs to
these local checks. Supply earlier releases to assess disclosure across
requests. No running service enforces this extra policy here. An
acceptance leaves shorter fragments, larger numbers of pieces,
unmodeled decodings, omitted outputs, inference and side channels
outside the guarantee. It cannot make public ledger data confidential,
certify host isolation or prove the security of a cryptographic primitive.

## Control observations

The [control projection](SoraSwap/CodeC10ControlPrivacy.lean) exposes
the branch choices and whether a return passed its aligned-link check.
It can reproduce an accepted prefix from the number of steps and branch
choices alone. A register value hidden from every control read can vary
without changing the result, provided both traces agree on the visible
registers at each step. This includes the case of rejection.

The generated `branchPrivacy` theorem also checks a
[per-image inventory](SoraSwap/CodeC10Predicates.lean). For the reviewed
20 images each conditional branch tests a register against zero or
compares two signed values. No branch reads the link register. With the
same starting control state and equally long observation lists, Lean
proves two guarantees.

* For two successful prefixes, matching the specified zero tests and
  signed comparison results at each observation fixes the entire control
  history and protected stack. The raw operands may differ.
* For matching aligned links as well, the control decision records agree
  even if one prefix stops early. Both replays reject or both return the
  same control state and history.

The [asset observer proof](SoraSwap/CodeC10ByteAudit.lean) covers ordered
publication fields and service frames. Under operand preservation and
byte-replay evidence, two such observation lists agree exactly when their
ordered service frames and operation names agree. The
[native receipt](NativeC10ByteReceipt.lean) uses the same evidence for
the recorded principal events.

A secret can still affect a later comparison, service field, running
time or unmodeled output. These results assume the relevant predicates
or public frames agree. They leave data flow into those inputs, completeness
of the capture, memory access patterns and real key storage outside the
control proof. Register observations are mathematical inputs. The
certificate generator reads compiled files and requires no private keys.

[Frame initialization](CODE_C10.md#returning-initialized-bytes) addresses
a separate disclosure channel. The contents of a checked result at
return are independent of memory left by a previous frame when the
recorded writes agree. The proof also allows the writes to differ.
Two fully initialized slices agree exactly when the last values written
to their respective bytes agree. This leaves the classification of
newly written data and physical memory erasure outside the guarantee.

## Guest returns and credentials

[The computed guest proof](SoraSwap/CodeC10GuestPrivacy.lean) compares
two runs from the same entry, gas limit, prepared registers and host
function. The argument bytes agree. Below the stack floor the memories
agree outside the reserved result range. All other old stack and result
bytes may differ. Each private call begins with fresh initialization
bits, including when its stack addresses have been used before.

For every number of instructions the two runs stop together or expose
the same PCs, saved links, current register values, service count,
readable bytes, next action and host response. Checked returns produce
the same bytes. The proof derives this agreement from the initial
conditions. It does not require a list of matching branch outcomes or
matching stores. External state hidden inside the host must be fixed
across the comparison.

The [offline disclosure check](SoraSwap/CodeC10GuestDisclosure.lean)
covers a different question. Even a freshly computed value can contain
sensitive data. The check takes the returned table between two ordered
lists of readbacks and runs the prefix scanner over the whole sequence.
A missing result, failed read or missing credential blocks release.
For a passing check, Lean identifies every result byte in the combined
stream with its final guest memory address. It proves the following
properties for every prefix, including one ending inside an escape.

* Raw and decoded views exclude the covered signer spellings, including
  for selected idle signers. Taking a fragment of a checked view
  preserves this exclusion.
* Selected private text and its nonempty JSON, URL and Base64 forms
  are absent under the supplied codecs.
* With a reviewed source history the protection also applies to the
  signers identified by its requests. The `resultDisclosure` theorem
  combines this history with the return and readback checks.

[Examples](SoraSwap/CodeC10DisclosureChecks.lean) split a watched string
across both boundaries of a table and complete an escape in its first
byte. The check is a Lean model of an offline decision. Runtime
enforcement, faithful selection of credentials, complete readbacks,
the actual codecs and correct ordering remain external obligations.
A returned handle covers its own bytes. Data later fetched through it
requires its own capture. These properties do not address arbitrary
encodings, timing, hardware isolation or physical erasure.

## Reconstructed guest state

[FrameCalls.hidden](SoraSwap/CodeC10FrameCalls.lean) compares runs from
the same registers, host and code. The initial memories agree on the
root arguments and below the stack floor outside the result table.
Changing stale stack and result bytes then leaves the entire projected
guest state unchanged at every instruction count, including failure.

[FrameReceipts.isolated](C10FrameReceipts.lean) applies this comparison
to signed payments. Under the root memory condition `Safe` and the
recursive child condition `Parallel`, the two checks agree on rejection,
root result, root calls, ordered principal operations and the projected
states of the root and descendants at any chosen step and tree depth.

The [memory projection](SoraSwap/CodeC10FrameTrim.lean) zeros the
stack and table locations in one logical array. Registers, saved
arguments, logs and the external heap can still contain user data.
Keep these proof inputs and intermediate states private. The projection
provides no physical erasure or device key custody guarantee.

For responses accepted by the separate release check, `responses`
ties the reconstructed instructions to the ticket's signing identity.
For every contiguous part of the captured stream and every modeled
reading of that part, no substring contains a covered spelling of the
signer's secret. This depends on accurate signer bindings and complete
captures. Other encodings, inference from partial data and side
channels remain outside the claim.

## Memory visible to a host

[OwnerIsolation.hidden](SoraSwap/CodeC10OwnerIsolation.lean) compares two
executions with identical code, registers and host behavior. At entry,
only readable bytes below the stack outside the result table need agree.
The old stack, result table and gaps in the VM map may differ arbitrarily.
Lean proves equality of the modeled observations at every step count,
including failure, the output cursor and the restricted read ports.
[The journal](SoraSwap/CodeC10OwnerJournal.lean) also agrees. A host
receives a filtered byte reader. A host with separate access to the
underlying memory falls outside this argument.

[Reset](SoraSwap/CodeC10OwnerReset.lean) replaces every old OUTPUT byte
with zero. Browser and child argument loading preserve this property.
In [OwnerReceipts.isolated](C10OwnerReceipts.lean), changing the root
and child memory under the argument loader's `Safe` and `Parallel`
conditions preserves rejection or the exact bytes returned by the
stricter publication checker. These conditions keep live arguments,
host choices and other public inputs fixed. The separate guest theorem
above allows changes to unmapped gaps after argument installation.

[Reader cursor matching](SoraSwap/CodeC10OwnerCursors.lean) uses the
live guest's source and the ordered reader records. The paired runs
make the same decision even when the check fails. Bounds alone cannot
authenticate cursor readings or the supplied private labels and tags.

For accepted responses, `OwnerReceipts.responses` joins the
[checked history](CODE_C10.md#ordinary-memory-and-output) to settlement,
the selected signer and the existing exclusion of covered secret
spellings in captured bytes and their modeled readings. A uniquely
attributed write may contain private data. Only the separate release
check authorizes the modeled response. The proof assumes accurate
credential bindings, host replies and complete capture. It does not
cover other channels, inference, device storage or physical erasure.

## Deriving runtime privacy tags

[TagReceipts](C10TagReceipts.lean) reconstructs the old state before
[cleanup](#private-cleanup-before-vm-reuse). It accepts the earlier
snapshot, operations and available range capacities. No per-write tag
is supplied. The [tree verifier](SoraSwap/CodeC10TagTree.lean) rejects
the whole launch if any root or child fails reconstruction. For every
accepted launch, a newest-first replay of the derived writes checks
the final memory bytes and interval labels. It uses the register file
computed by the forward interpreter. The recorder, logs and register
dirty bit must already describe the instant before cleanup, including
any recording capacity consumed by prior operations. The proof also
explains each nonzero stack byte in the newly loaded program.

* [Range queries](SoraSwap/CodeC10TagIntersect.lean) use the lower bound
  and at most one predecessor. On canonical intervals, the saturating
  sum counts exactly the covered bytes of a range with a 64-bit endpoint.
  The overlap test also handles empty and reversed intervals.
* In private mode, [scalar loads](SoraSwap/CodeC10TagMemory.lean)
  accept a public range or a fully private stack word. Mixed words
  and private heap reads are refused. A private address register is
  refused. Private scalar spills must fit the stack. Public writes can
  replace or split a private interval.
* [Register updates](SoraSwap/CodeC10TagRegisters.lean) sample the old
  operands, join tags for binary results and copy the source tag for
  immediate results. Register zero is unchanged. The
  [effect interpreter](SoraSwap/CodeC10TagMachine.lean) marks an accepted
  private input's heap storage and the pointer in register 10. It also
  checks the two register tags on entry. The general interpreter
  takes the host write as an input. The [raw record checker](#private-input-records-and-gas)
  derives this write for GET_PRIVATE_INPUT.
* [Scalar word replay](SoraSwap/CodeC10TagWords.lean) checks canonical
  instruction words against the C10 decoder and lowering functions.
  Every successful scalar step agrees with the data-only register
  and memory evaluator. An input record must carry the code for
  GET_PRIVATE_INPUT. Public host writes are supplied explicitly.
  This optional layer does not fetch the previous program, enforce its
  control flow or verify ordinary address and frame permissions.

[Isolation](SoraSwap/CodeC10TagIsolation.lean) compares two fixed
operation paths. The two inputs agree on layout, mode, initial tags,
untagged bytes and registers, recorder admission inputs, public writes,
instruction operands, envelope ranges and available capacities.
Private input contents, tagged values and prior recorded contents may
differ. Both paths refuse or the resulting public views agree. With
the same launch choices, installation verdicts, host and receipt inputs,
the response check produces identical bytes or refuses both paths.
Raw recorder rows can still contain the old private bytes.

The tag model assumes an accurate starting image, complete successful
operations and accurate host effects. It does not verify the capture
process, cryptography, allocator, physical erasure, timing or device
security. The synthetic [Rust comparison](../scripts/compare_tags.py)
checks 4,446 cases for interval queries, load classification, public
reads, spill checks, register propagation and trap operand checks.
It uses selected methods, synthetic intervals, register tag masks
and stack limits. It supplies no live register words or memory bytes.

## Staged numeric inputs and outputs

[CodeC10InputStages](SoraSwap/CodeC10InputStages.lean) replaces private
record selection with the [field decoder](CODE_C10.md#field-checks-for-v1-asset-amounts).
It preserves every modeled return, failure, event, remaining budget,
cursor and guest state through the root and nested private programs.
The existing isolation theorem therefore applies under the same
similarity conditions. In particular it still requires matching
availability and envelope widths, which can reveal information.

[The child input proof](SoraSwap/CodeC10NumericPrivacy.lean) checks the
accessible byte range, nominal kind and complete envelope. For checked
child returns, a successful numeric parse determines the exact display
text. [NumericReceipts.responses](C10NumericReceipts.lean) excludes the
complete envelope, frame and configured nonempty display forms from the
supported readings of every contiguous part of the released response.
It includes the signing key protection for the same approved request.
The result covers complete protected representations. It does not hide
their individual bytes, general arithmetic inferences or unrelated
channels.

### Which private records affect a response

[CodeC10InputReads](SoraSwap/CodeC10InputReads.lean) follows the register
indices in one replay. It includes a lookup even when the selected
record is missing or malformed and stops at the first failed command.
The command charge, selector tags, service budget and nominal type
can prevent a lookup. With the same initial machine, code, path, gas,
cursor and transport admission decision, agreement at just those
indices gives the same lookup sequence and entire replay result.
Other rows may change length, contents, validity or presence.

[CodeC10InputErase](SoraSwap/CodeC10InputErase.lean) replaces unused
records with empty rows, retaining indices and packet length on
admitted packets. A rejected transport becomes 65 empty rows, a fixed
rejected input containing no original payload. Repeating the operation
has no further effect. It applies recursively to every private capture.
For fixed publication inputs outside the batch,
[NumericReceipts.unused and cleaned](C10NumericReceipts.lean) prove that
the response bytes or refusal stay identical.

[Examples](SoraSwap/NumericStageExamples.lean) check a two-read program,
including a one-unit budget shortfall and a failed lookup. A successful
one-read case erases a valid second integer even though doing so changes
the result of a hypothetical read of that integer.

Erasure here constructs an equivalent input to the Lean checker. It
does not overwrite a live packet or guarantee physical memory deletion.
The result allows disclosure of the packet count and transport decision.
It gives no timing guarantee or independent secrecy claim for records
the program actually reads.

## Private input records and gas

[InputReceipts.responses](C10InputReceipts.lean) adds a check before
tag replay for the root and each nested call. A private snapshot
comes with raw records, a starting cursor, a gas budget and an ordered
list of commands. An ordinary snapshot must be idle. Publication
requires successful [reconstruction](SoraSwap/CodeC10InputTree.lean)
of the entire supplied tree and the existing settlement, cleanup
and signer disclosure checks.

* [Transport](SoraSwap/CodeC10InputTransport.lean) admits at most
  64 records of at most 512 bytes each. Lean proves the aggregate
  limit of 32,768 bytes. Only a selected row is parsed. The
  [decoder](SoraSwap/CodeC10InputRecord.lean) succeeds exactly on the
  canonical encoding of a valid modeled scalar. It compares all bytes,
  including the outer schema, checksum, lengths and inner frame.
  The [fixture check](../scripts/check_private_records.py) compares
  20 public records with a pinned Rust digest and checks 100 refusals
  in Lean. Full equivalence with the Rust decoder remains open.
* [Selection](SoraSwap/CodeC10InputSelector.lean) reads the index and
  nominal kind from untagged registers 10 and 11. For a successful
  request, both are small enough to exclude references to private
  memory under either direct or variable-length pointer inspection.
  The proof holds for every supplied frame permission predicate.
* The [meter](SoraSwap/CodeC10InputHost.lean) preserves gas on a failed
  selector gate or insufficient budget. After admission it charges
  2,048 units even if fetching the record or reserving heap space fails.
  The successful [path proof](SoraSwap/CodeC10InputSteps.lean) accounts
  for every service fee plus the supplied non-service charges.
* At each successful input, [placement](SoraSwap/CodeC10InputEffects.lean)
  checks the bytes and privacy labels of the envelope and the tagged
  result pointer. Other registers and bytes outside the write,
  including alignment padding, are preserved at that step. Successive
  input spans are ordered and disjoint. The [two-read example](SoraSwap/CodeC10InputChecks.lean)
  replaces the first tagged pointer with a public index before the
  second read. Two service charges of 2,048, two SCALL charges of
  5 and one ADDI charge of 1 require exactly 4,107 units. This assumes
  no extra padding cycles. At that budget the run finishes with zero
  gas and at 4,106 it refuses.

[Budget stability](SoraSwap/CodeC10InputBudget.lean) applies to every
captured path that succeeds for at least one budget. Keeping all other
inputs and charges fixed, replay succeeds exactly for unsigned 64-bit
budgets covering the sum of charges. A larger budget changes only the
remaining gas. The statement covers the modeled path up to its last
command. For runs that reach the padding step, the separate
[finish check](SoraSwap/CodeC10InputBudget.lean) adds one unit per
remaining cycle up to the supplied bound. It assumes any required
recorder backing is available. In the two-read example the free HALT
counts as the fourth cycle. With a 16-cycle target, 4,118 units let
the reads complete but cause a late trap. At 4,119 units the padded
run succeeds. Lean proves the general threshold for arbitrary bounds,
the residual gas on success, and the unchanged gas and advanced cycle
counter on that late trap. For equal cycle counts and bounds the same
isolation relation holds through padding. The receipt checker consumes
the captured command path and leaves the later padding verdict separate.

[Isolation](SoraSwap/CodeC10InputReplay.lean) compares runs with the
same packet admission verdict and the same success and envelope length
for every index and kind. Replacing a valid record by another of the
same kind and envelope length preserves this relation. The initial
public state, cursors, budgets, command paths, costs, public writes,
child structure and later receipt inputs are fixed. Under these
conditions, both checks refuse or both return identical published
bytes. This includes the [signed reserve example](CODE_C10.md#paying-after-a-private-read).

The checker assumes faithful capture, an admitted runtime context,
available recording facilities and separate frame authorization on
the actual store. It models a path where only these reads advance
the heap. Error timing, detailed refusal codes, diagnostic contents
and gas remaining on a failed path are outside the public observation.
It does not establish physical erasure, device security, cryptographic
security or that the Rust VM implements the entire model.

## Private cleanup before VM reuse

[The cleanup model](SoraSwap/CodeC10ScrubState.lean) separates VM bytes
and registers from attached logs and the optional external recorder.
For [accepted reuse](CODE_C10.md#reloading-a-guest-for-a-payment), Lean
checks that every tagged byte and every tagged general purpose register
is zero at tag retirement. Untagged data is preserved at this step.
The model clears local trace and access logs on private context cleanup.
Repeating successful cleanup leaves the modeled image unchanged.

* [Range edits](SoraSwap/CodeC10ScrubRangesWalk.lean) start at the lower
  bound with at most one predecessor. Inserting a private range coalesces
  touching runs. A public replacement can split a run. Lean proves when
  a new slot is needed and the exact label at every byte after each edit.
* [History](SoraSwap/CodeC10ScrubHistory.lean) takes successful writes
  newest first, with their effective privacy bits and available capacity
  after reservation. A surviving nonzero byte must come from an untagged
  final write or untouched public memory. This relies on truthful tags.
* [Iteration](SoraSwap/CodeC10ScrubWalk.lean) covers every canonical
  interval in order. Both endpoints, backing length and permitted heap
  or stack region are checked before the first zero write.
* [Recorder preflight](SoraSwap/CodeC10ScrubRecorder.lean) checks the
  started flag, 32-bit byte offsets, 64-bit totals, free rows and
  ordinal overflow before publication. Empty labels bypass this step.
  A refused private cleanup preserves the prior image, tags and recorder.

**Keep the raw recorder private.** Each new diagnostic row includes
the previous byte as well as the zero replacement. With fixed recorder
state and ranges, two successful recordings have equal row lists exactly
when every covered old byte agrees. Their coordinates agree independently
of those values. A public post-state tag says nothing about the old byte.

[Isolation](SoraSwap/CodeC10ScrubIsolation.lean) permits arbitrary changes
to tagged bytes, tagged register values and prior recorded contents,
holding public bytes, public registers, geometry, labels and the recorder
admission inputs fixed. Under these conditions the next program sees the
same memory and register file or both cleanups fail. This applies to
all prepared VMs and the exact response or refusal of
[ScrubReceipts.publish](C10ScrubReceipts.lean). The compared observation
excludes diagnostic rows, snapshots, traces, intermediate state and timing.

[Write replay](SoraSwap/CodeC10ScrubReplay.lean) accepts a snapshot
and a newest-first list of nonempty effective writes in the heap and
stack. Memory and range labels start at the snapshot. The other fields
come from just before cleanup, including register tags and recorder
state. The verifier checks the bounds and capacity at each write and
reconstructs memory and tags. A nonzero initial stack byte in the loaded
program is exactly the last public value at that address or an untouched
public snapshot byte. A later private write suppresses the older value.

For two [call trees](SoraSwap/CodeC10ScrubReplayTree.lean) with the same
public snapshot, original labels, register tags, write locations, lengths,
order, effective privacy decisions, capacities and final publicly written
values, [the response check](C10ScrubReplayed.lean) gives identical bytes
or refuses both. This holds with fixed recorder admission inputs, program
and launch choices, host inputs and receipt evidence. Earlier overwritten
values can differ. Replay assumes a faithful snapshot, complete successful
writes and accurate effective tags. It does not derive the labels from
the instruction stream or attest that a runtime provided all writes.

[The synthetic comparison](../scripts/compare_scrub.py) runs selected
Rust methods against Lean on 2,381 cases. It checks range edits, reserve
decisions, visits, bytes, registers, row contents and log-clear calls.
Short backing images exercise the underlying range guard separately
from the stricter import guard. The fixture uses synthetic storage,
successful allocation, single-threaded recording, ordinary zero writes
and stand-ins for trace and Merkle updates. The proofs concern logical
state. They do not establish physical erasure, concurrent behavior or
protection of keys held by devices and external signers.

## Private inputs across calls

[`guestIsolation`](SoraSwap/CodeC10GuestIsolation.lean) permits independent
changes to stale stack and result bytes in a root and each nested
invocation. Under the same input and host assumptions, the result and
the complete ordered journal agree. This includes the dispatch ancestry
of every principal effect.

[`guestConfidentiality`](SoraSwap/CodeC10GuestConfidentiality.lean) also
allows different pointer tables, private balances and admission
functions. The comparison fixes the opening queue, catalog, prices and
host responses to guest requests. Both settings lists align with the same
windows, including matching cases of missing or extra settings.

* At each principal write, agree on register visibility for its ABI window and
  typed values for the handles the decoder can use. The two immediate
  registration flags need no pointer lookup. A zero transfer scope
  needs no resolved value. The effective authority, active frame and
  grant must agree.
* The [ledger view](SoraSwap/LedgerLocality.lean) must include the policy
  and the fields used by the eligibility tests for each operation.
  For a transfer this includes the sender's balance. A recipient's
  opening balance can remain private if no other check needs it.
  The admission functions must agree on states equal in that view.

The theorem gives identical queue replay, success or rejection, charges
and decoded requests, and agreement of the closing ledgers on that view.
It excludes the rest of the ledger from the observation. A host that
reads an unrelated secret and changes its reply is outside the comparison.

[`sequenceDisclosure`](SoraSwap/CodeC10GuestSequence.lean) scans a
caller-ordered list of guest returns and readbacks as one stream.
Each returned byte has a position in the stream and an address in its
own result table. A failed read or missing guest result blocks release.
Every prefix of an accepted stream has the signer and selected-text
protections described above, even across different invocations.
[The examples](SoraSwap/CodeC10NestedChecks.lean) split a literal
between two returns and split an escape across a return, a readback
and another return. Credential selection, codecs and completeness of
the supplied stream remain assumptions of this offline check.

For a verified payment, [`journalReceipts`](NativeC10JournalReceipt.lean)
derives the signer from the attested browser submission. Its
`ProtectedOutput` conclusion inserts the exact payment invocation
between the surrounding stream parts. The check must reject a missing
signer credential. When it accepts, every prefix protects that signer's
seed and the selected private text. This is a conditional release rule.
The payment verifier alone does not run the local scanner.

The tests assemble the repository's public signing test vector from
two guest returns and two readbacks. Lean proves that the joint stream
is rejected with this signer in scope for any choice of credentials
and codecs. With the same test credential supplied, an eight-byte
all-zero return passes.

## Memory before argument loading

[`CodeC10ArgumentPrivacy.prepared`](SoraSwap/CodeC10ArgumentPrivacy.lean)
compares two preparations of the [same browser payment](CODE_C10.md#signed-writer-arguments).
Fix the delivery, signer, directory, identifier profile, chain, image,
entrypoint, allocation cursors, registers, step count and host context.
Before loading, the two memory images may differ in the following places.

* The exact byte ranges that the loader overwrites with argument
  envelopes and pointer words.
* The reserved result table and fresh stack, subject to the guest's
  rules for reading initialized bytes.

All other bytes below the stack must agree, including alignment padding.
If preparation succeeds in the first memory, it also succeeds in the
second. The loader places the same pointers and supplies the same
registers. Lean proves equality of the guest result and the ordered
principal and dispatch calls, including the case where execution fails.

[`NativeC10ArgumentReceipt.isolated`](NativeC10ArgumentReceipt.lean) carries
the comparison through payment selection and receipt verification. It fixes
the payment history and candidate host receipt. The same public inputs
select the same payload, including when selection fails. The two verifier
runs agree on acceptance or refusal. When both accept, the same ordered
journal satisfies the complete guest tree check in both runs for
[corresponding child inputs](SoraSwap/CodeC10GuestIsolation.lean).

The proof concerns the effects of old memory on these observations.
The [argument values](#signed-asset-argument-names) themselves remain
readable. The loader leaves the old result bytes in place, and the proof
gives no guarantee of physical erasure. The separate output scan still
requires the signer's credential and the full stream to be checked.

## Memory across nested calls

[`NativeC10ChildReceipt.isolated`](NativeC10ChildReceipt.lean) compares
verification of the same posted payment and native receipt with different
old memory at the root and at any number of child invocations. Each host
choice fixes the address, image, entry, gas limit, host service function,
registers, allocation cursors and step count. The registry stays fixed.

The [child memory condition](SoraSwap/CodeC10ChildPrivacy.lean) applies
to every well-typed input that can be installed for the chosen method.
For each such installation, old bytes below the stack must agree outside
the argument bytes, the word table and the reserved result range. This
includes the padding between allocations. The condition allows a child
to start with a different stack and different old bytes in the reserved
ranges before any guest instruction executes.

[Paired replay](SoraSwap/CodeC10ChildIsolation.lean) derives the same
live requests, reloaded arguments and matching child observations.
The two verifiers agree on success or refusal. On success they return
the same root result, root service occurrences selected for the journal
and ordered principal writes with their caller paths. These internal
observations include register values. They can contain sensitive data.
This proof gives no permission to publish a trace or a memory dump.
[Output checks](#checking-private-writer-fields) still require a complete
stream, codecs and the protected values.

## Protecting internal results

[`NativeC10DeliveryReceipt.isolated`](NativeC10DeliveryReceipt.lean)
extends the paired replay above through the result check. In addition
to the existing fixed inputs, hold the publication cursors fixed.
The verifier compares the completed child packet, the child read port
and the parent memory immediately after dispatch. Varying old memory
within the admitted ranges preserves acceptance, refusal and the
selected guest observations. The proof does not assume identical host
stores or returned asset values in advance.

[`CodeC10DeliveryOutput.release`](SoraSwap/CodeC10DeliveryOutput.lean)
is a stricter optional offline policy. It runs the selected writer
field and signer checks, then traverses the actual child tree. It
collects the internal results again from each completed child. A
missing return, an unsupported method or insufficient traversal fuel
fails the check. No caller-supplied list chooses which results to scan.

For a passing stream, every prefix of the original and escape-decoded
bytes excludes each result envelope and each nonempty pointer payload.
The check also covers nonempty plain, JSON-escaped, URL-quoted and
Base64 forms of the modeled amount or identifier text, and blob text
when it is valid UTF-8. The [router example](C10DeliveryExamples.lean)
proves rejection of a returned account envelope split at any offset
between two neighboring output chunks.

Some of these values are public. Protecting all of them can reject
legitimate output, particularly a short number. The check needs the
actual credentials, codecs and complete output stream. It does not
prevent inference from transactions or balances, detect arbitrary
transformations, or secure storage or signing hardware.

## Direct asset operations

[Register validation](SoraSwap/CodeC10PrincipalFrame.lean) checks
every scalar and pointer register of the four [principal
operations](CODE_C10.md#direct-asset-inputs). This includes implicit
probes of the two registration flags and the zero scope word. The
typed reader independently checks the address and every byte from
the start of the envelope through its final digest byte. A tag on
register 14 prevents a transfer. Mint and burn use registers 10–12.

With public memory, registers, effective labels, frame permissions,
allocation and identifier resolution fixed, changing bytes inside
the marked ranges preserves the decoded request or refusal. The
[access proof](SoraSwap/CodeC10PrincipalFrame.lean) also gives the
agreement required by [queue and ledger privacy](SoraSwap/CodeC10GuestConfidentiality.lean)
when the ledger outside an observer's view varies. The latter requires
sufficient coverage of each operation and agreement on its admission.

The [principal disclosure check](SoraSwap/CodeC10PrincipalDisclosure.lean)
uses the events of the enclosing signer history. It checks the bytes of
each dereferenced field, in execution and register order, between the
supplied earlier and later reads. An incomplete read fails the check.
A credential can span fields, different operations or the boundary with
a surrounding read. Lean proves exclusion on every contiguous fragment
for the covered signer spellings and declared private text forms in the
modeled views. This check does not hide the operations or amounts. Its
coverage excludes unobserved channels and additional serializations.
The host still supplies the memory labels, encodings and any idle key
identifiers. The separate DLMM check also covers state proof material.

[Byte isolation](SoraSwap/CodeC10PrincipalIsolation.lean) compares
guest trees with matching public inputs and host settings. Initial
memory agrees below the stack floor except in the result area, and
argument bytes agree everywhere. At each dereference, the reader
uses the memory permissions in that guest’s frame. The proof shows
equality of the entire optional diagnostic result, including rejection,
when the permitted stale bytes change. It does not assume the original
memory has been erased.

[The combined verifier](NativeC10PrincipalReceipt.lean) checks these
rules on the issuing guest in execution order. Its separate isolation
theorem covers changing unused initial bytes in related guest trees.
Both proofs need accurate labels and the same policies. As with
[nested calls](#private-bytes-in-a-contract-call), the conservative
header and heap checks can reject a VM-permitted input.

The [price check](SoraSwap/CodeC10PriceSchedule.lean) gives the same
optional reservation and charge after changes confined to marked
private bytes, including when decoding refuses the input. This
uses the same public registers, labels and permissions. The
[priced receipt](NativeC10PriceReceipt.lean) also preserves the
ordered payments and projected execution result when unused initial
memory changes in related guests with the same gas readings and
policy. A public reservation can reveal the sum of payload lengths.
The offline checker validates the typed request before accepting a
price. The native VM can inspect headers before a host refusal.

These results concern the offline decode decision and modeled effects.
Keep raw memories, dictionaries, policies and evidence private. A
successful payment can expose the accounts, asset and amount. The
proofs do not establish secrecy of those fields on a public ledger,
constant-time verification, privacy of preflight pricing or that
all copies of a private record were marked.

## Host input reconstruction

[The reader proof](SoraSwap/CodeC10HostReaderPrivacy.lean) compares two
executions at the same ordered asset visits. They must have matching
register windows, files, stack bounds and cut availability. At each
available cut the memory frames and bytes outside the marked ranges
must agree. With the same observations, origins, mappings and policies,
the builder then either refuses both sequences or returns identical
host inputs. This includes the checks on register probes. An arbitrary
private edit that changes control flow need not preserve those premises.

[The receipt proof](NativeC10HostReceipt.lean) separately shows that
changing unused initial memory under the root safety and child pairing
conditions preserves the projected result, including refusal. Keep the
full result private. It contains guest execution state and reader
functions. When origins are reconstructed from the retained rows,
`rowsIsolated` preserves the same projection with the rows and invocation
fixed. These results do not establish that all sensitive bytes were
marked or that device keys are safe.

[The negative example](C10CoverAutomatic.lean) marks a required byte of
the amount envelope. Reconstruction then fails. When the transfer
succeeds its amount and accounts are public.

## Transfer helpers and sale creation

The [nine guarded helpers](SoraSwap/CodeC10Guarded.lean) always compare
the amount with zero. Even a skipped payment exposes that comparison to
the host. Positive amounts publish both accounts before testing equality.
An abort then publishes the error table. A successful payment publishes
source, destination, asset, quantity and global scope. Changing replies
to unasked questions cannot change the modeled log. Two corresponding
batches have the same success flag and final visible balances if their
arguments agree, the same source wallets are visible when debited,
initial views agree and grants agree on equal views.

[The other six helpers](SoraSwap/CodeC10MovePrivacy.lean) record
resolved publication values, storage selectors, market keys on keyed
reads, allocation, conversion, payments and aborts. Internal Boolean
results are excluded from this observation. An options call for zero
skips before publishing accounts. A positive seed transfer to self
publishes both accounts before skipping. A failed perpetuals conversion
can publish the whole amount, and a failed margin fetch can expose the
market key. Such values must be public to the intended host.

For all 15 helpers, `isolated` shows that changing unobserved storage
and conversion replies preserves each modeled observation and decoded
payment decision for a fixed call list. The specialized side needs
agreement on the settlement asset only when read, vault presence only
after the first collateral test, the final collateral read only after
both tests pass and conversion only for positive whole amounts between
distinct accounts. The statement compares the supplied call projections.
It does not imply execution past an abort or hide the calls themselves.

### Transfer diagnostics and credentials

The [diagnostic history](SoraSwap/CodeC10MoveReleaseHistory.lean)
interprets both families of C10 helper logs. It retains the first
failed call and stops there, including when the ledger refuses a
transfer after the helper returned successfully. `private_history`
and `independent` compare two histories with the same arguments and
equal initial balances in the chosen view. They require agreement
on observed host replies, visibility of the source of each proposed
payment, and equal grants on equal views. Under these conditions the
reports, commit flag, final visible balances and rendered output agree.
An unobserved vault payload can vary while its presence stays fixed.

`moveDisclosure` certifies [the optional local renderer](SoraSwap/CodeC10MoveRelease.lean).
It joins the leading bytes, rendered fields, commit or rollback status
and trailing bytes before scanning. Given the same trusted codecs and
credential inputs, the release decision is also independent of the
unobserved state. A missing capture or a missing credential for an
active or listed idle signer prevents release. On success every
contiguous byte interval passes the protected-text and credential
checks, including the supported decoded readings. The
[synthetic examples](SoraSwap/CodeC10MoveReleaseExamples.lean)
exercise split secrets, nested escapes and failure paths.

The renderer intentionally includes accounts, amounts, storage keys
and comparison results implied by the public arguments. Its stream is
a typed diagnostic representation. The theorem does not cover arbitrary
network serialization, timing, unlisted secrets or device key storage.
The [signed journal theorem](CODE_C10.md#signed-transfer-rows-and-storage-openings)
separately retains the checks on selected response bytes.

### Sale creation and response bytes

For [sale creation](NativeC10Sale.lean), the registration domain is
public. The verifier compares it with the signed ticket separately
because the accounting projection omits this field. With the same
manager, sale identifier, names and literal interpretation, accepted
runs have identical principal packets even when the remaining private
state differs. This statement concerns the principal packets. The
receipt check separately protects the selected output bytes. Keep the
sale book, evidence, approval details and unselected host data private.

## Combined receipt output

[The receipt verifier](NativeC10ReceiptOutput.lean) binds the selected
publication, register frame, queue, gas, event or status bytes to the
actual modeled view. The guest result has a fixed offset equal to the
byte count of the first selection. The verifier checks the concatenation
before returning any bytes. Keep the evidence, policies, readers and
full result private. [The error path](NativeC10FailureOutput.lean) uses
the same credential check over selected host and status bytes. It has
no successful guest result, signed argument policy or committed event
output. Supply any additional sensitive error text to that check.

[The interval check](SoraSwap/CodeC10Intervals.lean) starts a fresh
prefix scan at every byte offset, including the end. It is equivalent
to applying the credential policy to every contiguous fragment. A
fragment can span multiple reads or channels. Restarting the decoder
can change what an escape means. [A synthetic example](SoraSwap/CodeC10IntervalChecks.lean)
checks a case where every prefix from the beginning passes but a
decoded interior fragment contains a protected value. This exhaustive
offline check can be expensive on large responses.

On acceptance, every active signer and each listed idle signer has
a matching input in the scanner. The spelling proof covers the
representations in [SignerSpelling](SoraSwap/SignerSpelling.lean) in
literal, escape-decoded and quoted readings. The credential check
also covers nonempty configured password forms, Basic credentials
and selected text, including the supplied JSON, URL and Base64 forms.
The [field check](SoraSwap/CodeC10IntervalOutput.lean) recovers named
arguments from the posted request and links them to installed guest
bytes. The checker collects all completed child returns once. It checks
the selected argument representations and the configured binary and
textual forms of child results in every fragment. Unknown argument
names and unavailable required values fail the check.

With the plan, receipt and other public inputs fixed, changing unused
memory under the root safety and child pairing hypotheses preserves the
exact release result or refusal. These are conditional offline guarantees.
They assume faithful encoders and complete evidence, and cover neither
unlisted credentials and data nor arbitrary transformations, reordered
fragments after release or timing. Public ledger fields stay public.
The examples use synthetic status encodings and identity text codecs.
No production output filter is installed by the proof.

## Account operands in receipt output

[The combined principal check](NativeC10PrincipalOutput.lean) verifies
one complete private diagnostic and a separate, shorter response. The
same signer, idle key and text policy covers every contiguous fragment
of the diagnostic, including a secret split across operands and the
response. The public candidate must also pass the existing signed
argument and child delivery checks. The disclosure decision and bytes
are unchanged under the permitted variations of unused guest memory,
given the same public inputs and the reviewed receipt premises.

For channels that must omit payment identities, use
[`NativeC10AccountOutput.publish`](NativeC10AccountOutput.lean).
It derives the transfer source and destination, mint destination and
burn source from the operation list. Registration contributes no account
operand. Each name must parse on the given network. The `operand`
theorem connects that name to the exact envelope at the
[authenticated operation position](NativeC10PrincipalPosition.lean).
The filter rejects a matching binary payload, complete envelope or
nonempty account spelling in the supplied plain, JSON-escaped,
URL-quoted and Base64 forms. It checks every response interval in the
modeled literal and escape-decoded readings, including fragments of
those readings.

When returning multiple receipts, [`NativeC10AccountStream.verify`](NativeC10AccountStream.lean)
applies each row’s policies to the full response sequence and checks the
final capture against the ordered row bytes. It retains the underlying
stream requirements for arguments, child deliveries and hub state.
A separate receipt proof is needed for every row whose origin matters.
In the [split identifier example](C10CoverAccounts.lean), the two
25-byte pieces pass independently and the concatenation fails.

[Response comparison](NativeC10ResponsePrivacy.lean) fixes the public
operation order, registration domains, authority stamps, guest return
bytes, native opening state and host configuration, names and literals,
slice order and encoders. The two histories, credentials, captured reads
and private text lists can differ. The `projected` theorem derives
identical native observations at every prefix and the same optional
candidate before the disclosure decision. If both reviews accept, the
public bytes agree, including when the read boundaries differ. A policy
change can still change acceptance. Keep refusal diagnostics private.

This policy is for response review. The native ledger, transaction,
host rows and private diagnostic still contain identifiers. It gives
no anonymity guarantee against correlation by amount, order, timing,
a different serialization or another channel. Accurate account names,
network, encoders, credential inventory, memory labels and complete
captures remain necessary. The proof adds no production logging or
runtime filter.

## Signed cover payment

[The cover example](C10CoverFunding.lean) checks the signatures on the
transaction digest and canonical HTTP request for the same browser event.
Its timeline has one active signer. All signer indices use the same
public test key. At every prefix the symbolic observer cannot derive a
key or password, a pair containing either, or signatures for arbitrary
messages. `exposedCredential` proves the local credential check rejects
any history with an explicit key or password exposure, including before
or after a valid delivery.

[The publication proof](C10CoverDisclosure.lean) derives the complete
structured transfer packet from the ordered operation. Its fields are
the sender, reserve, settlement asset, amount `0.25` and scope `0`.
`recoveredPayment` decodes the operation using only the identity mappings
and this service packet. This describes the interpreted transfer event.
It does not bound disclosure through all HTTP fields, host logs or timing.

[Freshness](C10CoverFresh.lean) compares posted requests and signed
messages across the supplied history. A single receipt cannot show that
the same request was never posted in a different or omitted history.

The test seed is public. The observer treats byte strings as data and
models credentials with distinct constructors. These results depend on
faithful event recording and classification. They do not protect an
unmodeled copy in memory, logs or storage, prove private key custody, or
establish secrecy of amounts and identities. The [guest check](C10CoverGas.lean)
rejects the transfer when a required byte is marked private. It relies
on the supplied labels.

## n3x hub responses

[NativeC10Hub.release](NativeC10Hub.lean) extends the requested private
field list with all keys of the signed method, even for an empty
selection. The [argument check](SoraSwap/CodeC10HubPrivacy.lean) requires
the exact payload schema and checks the protected representations of
each quantity, including zero, and the fee recipient. It checks the
assembled byte stream including contiguous spans decoded under the
configured escape rules. The inherited credential checks still apply.

For [both authenticated snapshots](SoraSwap/CodeC10HubProtection.lean),
the response must also exclude each complete scoped path and each full
stored record. This policy can reject otherwise legitimate responses
when a protected value also occurs in public data. Keep proof witnesses,
intermediate state and execution captures local. The result applies to
the checked stream and encodings. It does not hide public ledger events,
arbitrary pieces of records, timing or independent logs, or establish
key security on a signing device. See the [receipt assumptions](CODE_C10.md#n3x-receipts-and-fee-history).

## Joined receipt responses

[NativeC10Stream.publish](NativeC10Stream.lean) checks the exact
concatenation of a list of responses. `readback` proves that the
bytes match all successful reads in order and that every read succeeded.
Each row supplies a run, a credential policy and a completed call tree.
For each participant with the corresponding native `Released` proof,
`protectedStream` rechecks the entire stream against that participant's
selected signed arguments and nested call representations. `signer` covers
that ticket's key and the configured nonempty password in every supported
reading of every contiguous fragment, including fragments spanning calls.

The three n3x asset writers also require hub evidence. With `Attached`
for the same evidence, `snapshots` extends the full-record and signed
argument checks to the entire stream. Callers must retain the matching
receipts and opening evidence locally and check the final byte order
before publication. Changing the order, inserting separators or joining
later output requires a fresh check on the resulting stream.

The kernel example `boundaries` splits a Unicode escape between two
responses. Both pieces pass separately. Joining them in the original
order fails because the escape yields the first participant's private
text. A second example covers a literal token split across responses
and selected only by the second participant.

## Signed writer responses

`CodeC10WriterInventory.checked` counts 87 distinct public asset writers
and 196 parameter slots. Three writers have no parameters. The maximum
arity is 13. `CodeC10WriterFields.Full` connects each signed argument to
its unique ABI slot, type, value and installed wire packet. It accounts
for payload order independently of ABI order. Register 11 gives the
arity and register 10 selects the argument table.

The additional `NativeC10Writer.release` check recovers the posted ticket
from the same run used for the host response. It extends the requested
field names with every declared parameter. It screens nonempty request
bodies, nonces and canonical signing messages as bytes, and the
authority, contract address and payload under the supplied text codecs.
It retains the existing checks for arguments, child deliveries, signer
material and credentials. A missing required field makes the check fail.

`NativeC10WriterStream.publish` screens the complete concatenation under
each row’s policy. Rows must carry the full field selection. Checks cover
contiguous slices, including those across read and receipt boundaries,
under the literal, decoded and quoted readings defined by
`CurlRelease.Reading`. `NativeC10WriterHistory.sound` requires a linked
native receipt for each row and successful history and publication
checks. It proves the bytes came from the ordered successful reads and
provides a secured witness for every index. The stream filter alone does
not establish receipt provenance. Recognized n3x writers require hub
evidence in the joined check. Retain the dedicated state checks for hub,
cover and other route-specific guarantees.

`C10WriterCredentials.lean` adds an optional check over the full signed
history. `WriterCredentials.release` checks the joined response, each
native channel (publication, frame and combined) and one requested
concatenation of these byte strings. Each string must pass both the
history policy and every row’s credential policy. The order matters.
For example, an incomplete escape in one channel can decode to a private
value when followed by a second channel. `boundaries` checks both
orders. `withheld` proves that one failing contiguous slice prevents
release of an otherwise accepted response.

`WriterCredentials.audited` combines the batch and funding results with
these checks. It covers every key used to send or sign a detached
request in any batch, plus idle signer indices explicitly listed by the
history or a row. The population is shared across the linked records.
The result also excludes explicit password and key exposure events,
listed text forms and covered credentials. Argument and request
metadata checks apply to the response. The extra channel checks concern
credentials and designated text. Additional layouts require their own
check.

This is an exclusion result for the specified complete representations
of each field and the modeled key and password spellings. The codecs,
identities, credentials, signing and host observations must describe
the real execution. Partial or inferred secrets, arbitrary encodings,
other output channels, device storage and key custody remain outside
this result. Compiling these verifiers alone does not enforce them on
a running service.

## Secrets split between receipts

[CustodyPrivacy.everyCut](C10CustodyPrivacy.lean) splits a linked,
accepted `NativeScope.release` at any receipt boundary. It joins any
suffix on the left to any prefix on the right before applying the
modeled readings. This includes a split inside an escape sequence.
The signers in scope are those used on either side and the idle
signers declared globally or in any row. The exclusions for signer
spellings, passwords, covered credentials and configured private text
hold at receipt boundaries within the response and each checked
channel. For the combined output, `Secured.ordered` covers splits
between entries of the supplied channel order. Regrouping channels
by receipt would need its own check. `refused` shows that a recognized
signer spelling across a receipt boundary in the response or a checked
channel rules out acceptance under the linked history.

For the captured response, `Signed` also excludes the complete
argument values and modeled forms, argument wire packets, nonempty
request frames and covered metadata from either side of the split.
These results concern whole protected values in the supported
readings. They require complete sensitive inputs and the actual
output order. They do not address omitted fragments, inference from
public amounts, unmodeled encodings, key generation or device storage.

## Writer channels and vault records

[VaultReleaseCheck.receipt](C10VaultRelease.lean) separates the public
ledger from the captured response. `captured` proves credential, signer
and declared text protection across every selected channel. It requires
the full signed argument, metadata and vault record checks on the
response. A user who needs a value kept off the ledger must treat its
appearance there as a disclosure.

[WriterChannels.release](C10WriterChannels.lean) extends the credential
check for all 87 C10 asset writers. It tests each row on the raw receipt
stream, publication, frame, combined stream and one caller-selected
concatenation. This includes matches across boundaries in that order.
Given a linked history, `secured` keeps each receipt tied to its ticket
on every checked output. The checks cover modeled signer key spellings,
declared idle signers, passwords, protected text and the representations
checked for arguments, metadata, child calls and hub evidence.
`withheld` proves rejection when a protected argument appears in a
supported reading of a slice.

[VaultReleaseCheck.release](C10VaultRelease.lean) also applies
[the vault checks](SoraSwap/CodeC10VaultPrivacy.lean) to those outputs.
They cover whole proof paths and present payloads on both sides of each
payment, plus nonempty UTF-8 spellings of the declared vault names,
request IDs and account names, including accounts that never sign.
Text forms include the supplied JSON, URL and base64 encodings.
`boundaries` exercises split disclosures, including an escaped spelling.

The strict policy can withhold a valid payment. `frameAmount` proves
every linked mint and burn exposes the amount in the ledger frame.
For vault deposits and redemption requests this matches a signed
argument, so `publicQuantity` and `unavailable` prove rejection by both
strict checks. The receipt policy never promises confidentiality of
public ledger fields. Neither policy automatically falls back to the
other.

These are optional Lean release checks. Their conclusions depend on the
chosen channels and order, supplied data and codecs, and supported literal
and escaped readings. They do not cover arbitrary encodings, inference
from partial disclosures, unobserved outputs or key storage on a device.

## DLMM position identifiers

`C10DlmmCredentials.lean` composes the [payment history](CODE_C10.md#dlmm-payment-histories)
with the signer and credential checks above. `DlmmCredentials.release`
always selects signed `position_id` fields and also accepts a list of
additional parameter names. It recovers the values from each signed
call and checks the complete output of every modeled channel, the raw
publication and a caller-specified concatenation in the given order.
Failure withholds the entire result.

`DlmmCredentials.secured` ties each protected value to the argument
installed at its ABI slot. For every accepted output it excludes the
typed wire representation and nonempty UTF-8, JSON-escaped, URL-quoted
and base64 spellings supplied by the codecs, including in modeled
decoded readings of byte intervals. `boundaries` checks both a literal
and an escaped name assembled across channels. The signer and password
guarantees retain the population, credential coverage and codec
assumptions of `WriterCredentials.Confidential`.

This is an optional release check. It only protects captured outputs
and the requested order. Check each additional output order before
release. It gives no secrecy guarantee for public on-chain arguments,
unobserved channels, client storage, process memory or signing devices.

When `DlmmStorage.release` checks [position openings](CODE_C10.md#committed-dlmm-positions),
it also screens the complete physical paths and present record payloads
from both endpoints against each of those same outputs. A value split
across the selected channel boundaries is covered by the check on their
concatenation. The verifier returns only the screened publication bytes.
Keep point proofs and state roots local. This check covers whole path
and payload byte strings. It does not screen roots or sibling hashes
individually. It does not hide
individual fields of the stored payload unless a separate policy covers
them. Treat the proof inputs themselves as sensitive.

## DLMM pool openings

[`DlmmBooks.release`](CODE_C10.md#committed-dlmm-pool-accounting) applies
the same output policy to the complete paths and present payloads of
all pool and position openings at both endpoints of each row. This
includes positions that the row leaves untouched.

`DlmmBooks.protectedUsers` also covers the UTF-8 name of every
non-reserved modeled position after every prefix. The verifier adds
the names already present in the opening book to the interval check.
`DlmmBooks.provenance` shows that a new slot must use either the
reserved launchpad name or a signed `position_id` argument, which the
receipt check already protects. A position remains covered when its
shares fall to zero. This guarantee concerns identifiers as complete
strings. The reserved public name and owner account aliases are
outside this additional identifier check.

The same theorem excludes modeled key and password disclosure events
and applies the signer checks to active and listed idle keys. The checks
cover the selected receipt and channel outputs, including the combined
bytes. `DlmmBooks.withheld` proves rejection when a proposed output
literally includes one of those strings. The interval check also uses
the supported decoders. Keep the evidence local. This additional check
does not independently protect individual fields, roots, tree siblings
or other encodings. It inherits the credential assumptions of the
underlying receipt check and makes no claim about device key storage,
memory erasure or side channels.

## Privacy between DLMM transfers

[DlmmLegPrivacy.secured](C10DlmmLegPrivacy.lean) splits packet streams
by the number of principal transfers already observed. Captured reads
divide at the start of the enclosing receipt. For example, two of four
router transfers may be complete while the whole receipt remains on the
right. Signer protection holds for every split of the signer history.
The proof assigns no emission time to individual response bytes.

For each checked channel, take any suffix of the left side and any
prefix of the right. The check protects their concatenation even when
an escape spans the boundary. It also covers splits of the selected
channel order. The protected data include active and listed idle
signer keys, configured credentials and private texts, position names
from the opening book, signed position identifiers, configured argument
fields, and the checked pool and position proof representations.
The captured response also has the signed argument and request
guarantees of [CustodyPrivacy](C10CustodyPrivacy.lean).

These conclusions inherit the supported readings, credential coverage
and complete-string limits above. Reordering fragments, unlisted
channels, other encodings, device memory and real key custody remain
outside the proof.

## Cover reserve responses

[The reserve gate](SoraSwap/CodeC10ReservePrivacy.lean) checks every
contiguous portion of the assembled response literally and under
`OutputEscapes.decode`. It protects the two scoped paths and complete
stored values, the four operand envelopes and the text forms of both
account identifiers, asset and signed amount. Text forms include the
canonical value and the nonempty JSON, URL and base64 outputs of the
given codecs. These checks apply even with an empty field selection.
[The receipt theorem](NativeC10Reserve.lean) retains the credential
and signed argument checks on the same bytes.

[The signer proof](C10ReserveCredentials.lean) uses the key index of
the accepted ticket. A released receipt has no key or password exposure
event for any user. For the active signer, every response interval
excludes the modeled seed encodings and readable private records.
The supported readings exclude accepted key spellings and a configured
nonempty login password. With a matching signed request, two consistent
key reads, a checked export and the same credential source, the proof
also excludes the exported bytes and DER encoding from literal and
decoded intervals. These file and export premises are additional inputs.

[The public test case](C10CoverState.lean) uses identity text codecs.
The private check accepts the captured response, rejects a copy of
the recipient envelope or account path, and refuses a failed payment
with no posted request. Its native publication theorem is conditional
on the journal check. This is a local Lean checker. Live response
handling, alternative encodings, partial values, lengths, timing and
copies made before the check are outside its guarantee.

## State used by transfer helpers

`moveStatePrivacy` instantiates [the helper proofs](SoraSwap/CodeC10MoveStatePrivacy.lean)
for all fifteen transfer helpers. Successful openings of the same
writer, operation and market agree on the call, modeled observations,
captured fields and emitted payment. With the same trusted store,
prefix, codec, resolver and relevant contract addresses, they also
agree on the queried bytes and journal. A separate result permits
unrelated or overwritten records to change when the relevant reads
agree. For the margin vault only presence matters. [The examples](SoraSwap/CodeC10MoveStatePrivacyChecks.lean)
preserve behavior when the payload changes and reject a missing vault.

Keep proof paths, siblings, records, execution states and journals
private. These results constrain the helper observations and the
selected response. They do not make the evidence itself secret or hide
public ledger events.

## Private bytes in a contract call

The [nested call checker](SoraSwap/CodeC10CallAdmission.lean) uses
the bank and memory at the exact service instruction. For each accepted
call it checks the following inputs.

* Registers 10 through 15 must be public. Each readable direct word,
  seven-byte header and complete self-described envelope must be
  disjoint from private ranges. This check also covers the two counts
  if their bit patterns happen to address readable memory.
* The [address and binding](SoraSwap/CodeC10CallOwner.lean) occupy
  complete envelopes. The binding must start at the compiled literal
  index and end at that entry's boundary. A pointer into code must
  name a whole pointer literal. Other pointers fit in allocated HEAP
  or the INPUT region.
* The [argument table](SoraSwap/CodeC10CallData.lean) fits in the
  caller's allocation and is readable and public. An empty table has
  address zero. Every slot is checked, including the inline Boolean.
  Each numeric pointer is loaded from its own slot and checked through
  the last digest byte, including repeated pointers.

The [permission model](SoraSwap/CodeC10CallInspect.lean) uses the
current frame stack and the actual write history. It is conservative
in two places. It tests implicit register references across the entire
possible heap, even if the configured heap limit is lower. It rejects
a private byte in a readable seven-byte header even if neither the
direct eight-byte read nor the complete envelope would be accessible.
These cases can prevent certification of a call the VM could accept.

### Changing private data at dispatch

Fix the caller's registers, frame permissions, compiled images,
declaration, labels and allocation cursor. Two memories may differ
arbitrarily inside the private ranges, provided they agree everywhere
else. [The isolation proof](SoraSwap/CodeC10CallIsolation.lean)
shows that the checked capture returns the same optional argument tape,
including the failure case. On success, the child request extractor gives
the same result for any fixed address and result count. This is a local
statement at the call boundary. It does not assume that replacing a
secret before an earlier branch would reach that same boundary.

### Additional application policy

The [C10 image check](SoraSwap/CodeC10Image.lean) requires mode zero.
Do not assume the VM automatically tags customer records or signing
material in these images. The [offline policy](SoraSwap/CodeC10CallPolicy.lean)
can add ranges to the caller's effective private bytes, add caller
register tags and separately mark child result ranges. A client must
identify the actual locations to protect. Equal numeric addresses in
different guests do not imply shared memory.

Use [`NativeC10ReturnReceipt.restricted`](NativeC10ReturnReceipt.lean)
with the ordinary receipt inputs and one policy node per dispatch.
[The tree check](SoraSwap/CodeC10CallRestrictions.lean) requires matching
depth and sibling order. The `baseline` theorem gives the same execution,
outputs and bill under the original checks after any successful stricter
verification. An added rule can prevent certification. It cannot make a
previously refused receipt pass. The local `hidden` theorem also lets the
caller vary every byte in an added private range on successful admission.

In the [compiled fixture](C10ReturnExamples.lean), the full 99-byte
contract address and the 117-byte binding are public for every accepted
snapshot. A policy marking even the last byte of either one rejects the
receipt. A caller-only mark at the child's return address passes. The
[synthetic quote](SoraSwap/CodeC10CallChecks.lean) also exercises a
repeated quantity, a separate integer and the Boolean slot.

These checks require faithful snapshots and adequate policy coverage.
They do not discover copies of a secret in unmarked memory, enforce a
policy on a deployed VM or erase any stored data. The separate
[credential checks](#checking-all-credentials) and [output checks](#protecting-internal-results)
cover different disclosure paths.


## Private ranges at child return

[Return admission](SoraSwap/CodeC10ReturnAccess.lean) takes effective
private ranges from the child at completion and the caller at publication.
It also needs the caller's effective private register tags. Supply empty
lists only when the corresponding effective sets are empty. Treat these
snapshots, raw guest bytes and cost records as internal data.

The checker requires public inputs in registers 10 through 15. It checks
the caller's writable result table, the child's completed table and the
entire envelope at each pointer loaded from that table. A private byte
even at the end of the digest prevents certification. Heap bounds,
validated code literal starts, stack bounds and the input region determine
the permitted ranges. The local `insensitive` theorem proves byte equality
on all child ranges read by this check when two final memories agree
outside the marked regions. It holds with fixed ranges and addresses.

[The receipt comparison](NativeC10ReturnReceipt.lean) uses a separate
condition on unused initial bytes across the two call trees. With the
same host behavior, labels, limits, gas snapshots and delivered cursors,
changing those unused bytes preserves verification success or rejection,
nested charges, the modeled journal result and guest observations.
This does not promise secrecy if a changed input affects the executed
path, host replies, tags or gas. Faithful tag propagation, the rest of
syscall preflight, host memory permissions and runtime correspondence
remain assumptions. The [output check](#protecting-internal-results)
still matters for sensitive application values carried in public VM data.

## State and reads after rollback

[The durable state proof](SoraSwap/CodeC10RollbackState.lean) tracks
a separate journal at each nesting level. On the first write to a path,
all open journals record its earlier overlay entry and authorization.
An absent entry, a deletion and a value have distinct representations.
Reverting a call restores both maps, the set of write keys and the
ordered write log. This holds even if a child committed inside that
call, or reverted and left an earlier journal populated. The modeled
caller context includes its authority and argument record.

**Read logs can survive a rollback.** [Read accounting](SoraSwap/CodeC10RollbackReads.lean)
counts each new logical key and each new durable path once within its
own set. A successful view or recoverable error keeps those reads.
The model restores the earlier counters and reserves the new reads
together, using the UTF-8 length plus 64 bytes per item. The proof
tracks incomplete logs and sticky refusals. The exact uncapped bound
requires limits strictly below the 64-bit maximum. A failed call
restores the earlier read log on successful cleanup.

For the approved browser payment, [`original`](NativeC10RollbackReceipt.lean)
ties the signed event to the local and draft payloads. The [field proof](SoraSwap/CodeC10RollbackPayload.lean)
excludes attachment data and an unparsed suffix from both. An option
with extra bytes after the absence tag is rejected too. The separate
HTTP nonce is still required. This result concerns the signed call
format. It says nothing about metadata secrecy or other transaction
profiles that explicitly support attachments.

[The payment theorem](NativeC10RollbackReceipt.lean) extends the
[old memory conditions](#memory-across-nested-calls) to the reconstructed
dispatch plan and its principal queue result. Either run can fail.
Both runs use the same settings, host behavior, prices and initial
queue. This comparison covers neither arbitrary changes to live
arguments nor disclosure through retained read names, timing, gas
or external logs. Restoring a logical mapping makes no claim about
physical erasure or the custody of real signing keys.

## Checking private writer fields

[`CodeC10ArgumentOutput.release`](SoraSwap/CodeC10ArgumentOutput.lean)
is an optional offline check for an output stream that contains the
guest return. Supply the names of the argument fields to protect. The
check gets the ticket from the single posted payment and reads the values
from the guest's initial memory. Unknown names, empty values and fields
that cannot be encoded stop the check. An empty list requests only the
existing credential and private text checks.

For a payment covered by [`argumentReceipts`](NativeC10ArgumentReceipt.lean),
Lean proves that each selected field matches its name and type in the
approved signature, its signed text and its actual pointer envelope.
The check examines every prefix of the combined output, including bytes
that cross read boundaries. It rejects an occurrence of the full binary
envelope or the field's nonempty text in plain, JSON-escaped, URL-quoted
or Base64 form under the supplied codecs. Both the original bytes and
their [decoded view](SoraSwap/OutputEscapes.lean) are checked.
The same output must pass the credential checks for the payment signer.

Applying this policy to a public field may reject an ordinary response,
especially for a short amount. The proof covers exact occurrences of the
selected representations. The signed transaction and the contract can
still expose the field. Other encodings, inference from public effects
and output outside the supplied stream remain outside the claim.

## Queued effects and gas quotes

[The queue observation theorem](SoraSwap/CodeC10HostPrivacy.lean) compares
two successful checked runs, even with different opening queues and
pricing functions. Their appended effects agree exactly when all three
of these ordered projections agree.

- The effective authority, contract frame and entrypoint grant of each effect.
- The committed ledger operations with their asset, accounts and quantity.
- The owning domains supplied by registrations.

The theorem permits arbitrary differences in secrets and reader
implementations consistent with the premises. It treats the listed fields
as public. With the same opening queue, policy provider, meter and pricing,
matching projections also imply the same modeled success or refusal,
returned queue and list of gas quotes. This relates two complete checked
input sequences. It does not hide a change to the selected operations,
timing, external sender logs, signing activity or error details.

[The mixed capture proof](SoraSwap/CodeC10HostCapture.lean) combines
publication and register bytes with indexed slices of the appended
effects and quotes. It reconstructs the trace from public projections
and checks that all reads succeeded and returned the selected bytes in
order. Invalid indexes, out-of-bounds slices or absent encodings fail
approval. One scanner continues across all pieces. Every prefix of an
approved capture satisfies [the signer and private-text exclusions](SoraSwap/CodeC10Slices.lean)
for used and explicitly covered idle signers and the supplied text list.
This includes recognized spellings that straddle two sources and prefixes
ending inside an escape.

[The prefix result](SoraSwap/CodeC10HostCuts.lean) covers each
intermediate submission. It derives agreement of retained rows, quotes
and argument streams up to every successful cut. Under the same public
conditions even the first refused position agrees. Once the modeled
batch refuses an instruction, extending the input cannot turn the batch
into a success. Retrying from another state is a separate execution.

The caller must identify every relevant signer, private text and channel,
supply faithful encoders and present the actual observer order. The model
does not establish that the running host installs this scanner, that all
possible representations are covered, or that the signing device keeps
keys secret. [The regression cases](../tests/test_c10_host_capture.py)
use synthetic bytes.

### Host and native receipts together

[NativeC10Privacy](NativeC10Privacy.lean) extends each observation with
the handler outcome. Translation may be unavailable. An error shows its
status and no committed events. A success exposes the full committed
native trace, including auxiliary events. Retained host packets and gas
quotes can be visible even when a handler rejects the transaction.

With the same public projections, host conditions, layout, domain
resolver and opening native store, two checked captures give identical
observations at every prefix. Each prefix here is simulated independently
from the opening state. The theorem gives no permission to commit a
partial transaction or hide a change in the public inputs.

The [public verifier](NativeC10Verification.lean) uses only the public
projections of the run. Its decision on any supplied observation is
independent of other changes to the run. A separate scan uses the
protected credential set and private text list. Its decision can depend
on those inputs. The `disclosed` theorem binds the approved bytes to the
same execution as the accepted receipt.

Anyone who receives the complete view can recover the ordered operations,
registration domains and authority stamps from its rows. The `binding`
theorem proves that one view cannot validate two different histories,
even if other verifier inputs change. With fixed verification inputs,
`same_iff` proves that two accepted views coincide exactly when the
three public projections agree. These fields are disclosed.

An observer can interleave byte slices of native events or status with
host packets, rows and quotes. Approval checks the captured bytes against
the specified slices, including successful reads and bounds, then requires
the credential and private-text exclusions at every byte prefix. The
[synthetic example](NativeC10PrivacyExample.lean) shows two safe reads
that reveal the protected string when joined. It also distinguishes a
rejected second mint from a missing domain. The example encoders are
specific to this observer. Any claim about another representation requires
its actual codecs, complete stream and covered sensitive values. These
proofs do not establish device key custody or protection of unobserved
logs, process memory, timing or network metadata.

### Authority and route observations

[Deployment verification](NativeC10Deployment.lean) also uses the
native caller, the encoded authority, the request's signer, address
and entrypoint fields, the approved root name and the writer names.
Its `independent` theorem requires equal projections of these fields.
[Single-request verification](NativeC10Invocation.lean) additionally
observes the number of invocation attempts and each ordered list of
nested contract names, selectors and instruction positions. With those
inputs, the public receipt projections, the verifier configuration and
the supplied world observations fixed, the decision is unchanged.
These theorems give no confidentiality guarantee for the listed fields.

For an accepted single request, [the receipt](NativeC10Single.lean)
gives the same approved request and key for every principal operation.
[NativeC10Disclosure.accepted](NativeC10Disclosure.lean) recovers an earlier
browser release and rules out a signing-key exposure event at every
prefix. It reproduces the accepted decision using the public account,
root identity and ordered writer names to reconstruct the signer fields.
This guarantee concerns the signer event model. It requires complete observation of the relevant
events and does not cover device compromise, external logs, the process
address space or timing. The site and grant inputs still require an
authentic source. See [the proof conditions](CODE_C10.md#deployed-authority-and-single-requests).

### Registry observations

[NativeC10Noninterference.privateInputs](NativeC10Noninterference.lean)
proves equality of the registered receipt decisions, including rejection.
Keep the public execution projection, network bytes, signer fields, attempt count,
invocation, site histories, receipt, opening store, context and verifier
configuration fixed. The two registry histories can differ elsewhere if
they agree on the [following observations](NativeC10Footprint.lean) for
the root and submitted trails at each reachable native prefix, including
the opening state.

- The transaction and world dataspace, addressed control record, active
  code, pending marker, reverse alias and presence of the bound subject.
- Forward aliases involving the address or the claimed alias name, and
  the result of the required grant check. Entire role directories can
  differ if those outcomes agree.
- For each resolved address, the baseline flag, profile, complete
  registered manifest and stored bytes for its dataspace and code.

The prefix relation follows successful dispatch and native steps. It
requires no equality at stores that cannot occur on that path. The
[accepted receipt](NativeC10Registered.lean) also carries the earlier
browser release and the prefix guarantee for the signing key. These
results concern the Boolean decision and modeled events. They provide no
secrecy guarantee for the queried records, timing, verifier diagnostics
or data omitted by the observer.

### Publisher history

[NativeC10ControllerPrivacy.decision](NativeC10ControllerPrivacy.lean)
and `completion` compare different Ed25519 publisher histories with
the same captured state function. For each resolved address and
registered code at each store and index, keep the profile, budget and
submitting account fixed. Only the following two answers need to agree.

- For an attestation with a tagged public key and a 64-byte signature,
  verification of that exact message under that public key.
- For a multisig account, whether the attested signer belongs to the
  historical member list for that account and code.

Other members and verification outcomes can differ. Both the Boolean
decision and the modeled completion stay equal, including failure.
This result concerns the outputs of the verifier. It assumes agreement
at every resolved slot of the capture function. The earlier registry
result separately permits changes to unobserved captured state with a
fixed policy. Neither result hides information already published, such
as a public verification key, a signature or a contract's state schema.
The [account examples](NativeC10ControllerExample.lean) use public
fixture bytes and a test verifier.

### Payment histories

The [contract payment decision](NativeC10PaymentPrivacy.lean) is equal
for runs with the same public journal, registration domains, host stamps,
network, target projection and invocation count when the fixed verifier
inputs and the publisher observations above agree. The target projection
of a successful receipt can be reconstructed from the invocation, caller
label, ABI root and writer methods.

The [signature check](NativeC10User.lean) additionally sees the caller's
public verification key, transaction digest, signed HTTP message and
encoded signatures. A send belonging to another account can be removed
from this projection. Key-pair verification and checks against the
private event history stay local. Their success excludes symbolic
knowledge of protected keys, passwords and signing capability at every
prefix, including a pooled observer. This relies on the modeled event
vocabulary and the completeness of local observations.

[The history check](NativeC10History.lean) scans the concatenated
publication, frame and combined [output streams](NativeC10Output.lean)
predicted from the public projections. It covers every byte prefix,
including interruptions inside an escape or across two calls. The
local scan uses credentials for active signers, explicitly included idle
signers and a supplied list of private texts. It excludes the covered
key spellings and nonempty raw, JSON-escaped, URL-quoted and Base64 text
values in the checked streams and escape-decoded readings.
[Examples](NativeC10OutputExample.lean) include fragments that pass
separately and fail when joined.

The scan covers the three modeled asset output streams. It does not
classify arbitrary unlisted data or cover other logs, private memory,
timing, clipboard contents or external signer behavior. Public operations,
amounts, account relationships and signatures remain observable.

### Lifecycle publication

[NativeC10HookPrivacy.certified](NativeC10HookPrivacy.lean) compares
two certified queues for the same public receipt under the registry
agreement above. Keep the hook outcome fixed. At the opening and final
stores, require agreement on the selected physical marker, the durable
authorization result and, for Kaizen, the added scalar plan and the
validation result of each required value. The final publication
decision must also agree.

The resulting event log, including whether a log was published, and the
selected marker are equal. Unrelated physical paths can change. Scalar
contents may also differ when their validation results agree. This
property concerns only those two outputs. It excludes the storage map
itself, execution time, external reads and any other observable channels.

## Reproduction

Run these commands from the repository root. They need Python with `tomllib`, Node, zsh, jq and the pinned Lean toolchain. The tests use synthetic inputs. They use temporary fixtures and do not sign live requests or load operator client files. When OpenSSL is installed, a local Ed25519 test checks signing, verification and rejection of a changed message with a public test seed.

```sh
python3 scripts/check_privacy.py
python3 scripts/check_signer_commitment.py ../iroha
python3 scripts/check_i105.py ../iroha
python3 -B scripts/check_contract_address.py ../iroha
python3 scripts/check_access_log.py
python3 scripts/check_call_budget.py
python3 scripts/check_mutation_consent.py
python3 scripts/check_credential_route.py
python3 scripts/check_native_authorization.py
python3 scripts/check_response_tokens.py
python3 scripts/check_event_stream.py
python3 scripts/check_file_identity.py
python3 scripts/check_client_output.py
python3 scripts/check_client_cleanup.py
python3 scripts/check_client_identity.py
python3 scripts/check_client_echo.py
python3 scripts/check_curl_credentials.py
python3 scripts/check_curl_delivery.py
python3 scripts/check_signer_diagnostics.py
python3 scripts/check_public_key_role.py
python3 scripts/check_diagnostic_text.py
python3 scripts/check_warning_paths.py
python3 scripts/check_signing_result.py
python3 scripts/check_allocation_read.py
python3 scripts/check_canonical_request.py
python3 scripts/check_body_codec.py
python3 scripts/check_nested_disclosure.py
python3 scripts/check_browser_preflight.py
python3 scripts/check_request_signing.py
python3 scripts/check_detached_signing.py
python3 -m unittest discover -s tests -p test_privacy.py
python3 -m unittest discover -s tests -p test_storage_history.py
python3 -m unittest discover -s tests -p test_trader_reload.py
python3 -m unittest discover -s tests -p test_key_continuity.py
python3 -m unittest discover -s tests -p test_call_budget.py
python3 -m unittest discover -s tests -p test_mutation_consent.py
python3 -m unittest discover -s tests -p test_credential_route.py
python3 -m unittest discover -s tests -p test_current_torii_contract.py
python3 -m unittest discover -s tests -p test_secure_client_config.py
python3 -m unittest discover -s tests -p test_client_cleanup.py
python3 -m unittest discover -s tests -p test_signing_result.py
python3 -m unittest discover -s tests -p test_signing_keys.py
python3 -m unittest discover -s tests -p 'test_signer_commitment*.py'
python3 -m unittest discover -s tests -p test_signature_encoding.py
python3 -m unittest discover -s tests -p test_request_signing.py
python3 -m unittest discover -s tests -p test_detached_signing.py
(cd formal && lake build SoraSwap.BrowserSignatures SoraSwap.Submission SoraSwap.SignerIsolation SoraSwap.ClientIdentity SoraSwap.Persistence SoraSwap.SigningBoundary SoraSwap.NativeAuthorization SoraSwap.ResponseTokens SoraSwap.ClientEcho SoraSwap.SignerDiagnostics SoraSwap.Authority SoraSwap.AllocationRead)
(cd formal && lake build SoraSwap.AccessLog SoraSwap.EventStream)
python3 -m unittest discover -s tests -p test_access_log.py
python3 -m unittest discover -s tests -p test_event_stream.py
python3 -m unittest discover -s tests -p test_client_identity.py
python3 -m unittest discover -s tests -p test_client_echo.py
python3 -m unittest discover -s tests -p test_curl_credentials.py
python3 -m unittest discover -s tests -p test_curl_delivery.py
python3 -m unittest discover -s tests -p test_signer_diagnostics.py
python3 -m unittest discover -s tests -p 'test_i105*.py'
python3 -m unittest discover -s tests -p test_public_key_role.py
python3 -m unittest discover -s tests -p test_diagnostic_text.py
python3 -m unittest discover -s tests -p test_warning_paths.py
python3 -m unittest discover -s tests -p test_signer_timeline.py
python3 -m unittest discover -s tests -p test_timed_history.py
python3 -m unittest discover -s tests -p test_multi_signer.py
python3 -m unittest discover -s tests -p test_joint_budget.py
python3 -m unittest discover -s tests -p test_signer_audit.py
python3 -m unittest discover -s tests -p test_spend_audit.py
python3 -m unittest discover -s tests -p test_effect_audit.py
python3 -m unittest discover -s tests -p test_allocation_read.py
python3 -m unittest discover -s tests -p test_native_authorization_proof.py
python3 -m unittest discover -s tests -p test_response_tokens.py
python3 -m unittest discover -s tests -p test_canonical_request.py
python3 -m unittest discover -s tests -p test_body_codec.py
python3 -m unittest discover -s tests -p test_nested_disclosure.py
python3 -m unittest discover -s tests -p test_browser_preflight.py
```

[check_privacy.py](../scripts/check_privacy.py) translates a restricted set of Python AST expressions, extracts normalized key lists, reads selected JavaScript projections and matches the Rust authority check, call verifier and reply encoder after whitespace removal. It also checks the Python draft decoding and the BLAKE2b digest construction with Iroha's low-bit marker. It compares the result with the checked-in Lean source. After reviewing a source change, use `python3 scripts/check_privacy.py --write` to regenerate that file, review its diff, then rerun the commands. The checker rejects unsupported shapes in the selected expressions. The extractor, input classifications and correspondence with the full programs remain part of the trust boundary.

## Claims and correspondence

| Boundary and source | Lean results | Scope |
| --- | --- | --- |
| `load_config`, `read_secret_token_file` and `read_signer_config_secure` in [secure_client_config.py](../scripts/secure_client_config.py) and [serve_contract_console.py](../scripts/serve_contract_console.py) | `production_file_guards` | Extracted production signer and config guards and unconditional token-file guard accept exactly permission mode 0600, one link and effective-user ownership. Other checks can also reject a file. |
| Console `SignerBinding.can_call`, `require_bound_request_signer` and `require_bound_payload_signer` | `bound_signer`, `entry_binding`, `payload_binding`, `http_binding` | Signing requires a configured signer, keypair presence, network and account. The requested environment must be nonempty and equal the signer environment. The caller and outbound account checks must agree with the bound account. |
| Console `url_origin`, `proxy_torii_request` | `basic_auth_origin` | With Basic auth, both extracted scheme checks require HTTPS and the upstream origin must equal the selected origin. The extractor also checks the no-redirect handler selection and return value. |
| [iroha_canonical_request_auth.py](../scripts/iroha_canonical_request_auth.py) | `message_injective` | For 32-byte network IDs, two equal canonical request messages have equal network bytes and equal encoded targets. The extractor checks the domain and byte concatenation. This makes no claim about collisions during target encoding or signing. |
| Local `sign_ed25519_message`, `_run_openssl_pkeyutl` and `_anonymous_regular_file` | `signing_argv`, `descriptor_guard`, `checked_prefix`, `cleanup`, `handoff` | The signing argument vector uses descriptor paths for the key and message. Each modeled write requires an anonymous, private file. The child receives only complete inputs in order. Every acquired file is scheduled for cleanup, including on partial setup failure. |
| Console `execute_detached_contract_call`, `validate_prepared_transaction`, `validate_contract_call_response`, `require_live_browser_call` | `reaches_signing`, `reaches_submission`, `admission_hash_binding` | Conditional on reaching the signing block, the extracted stage sequence requires a 32-byte message equal to the payload digest, successful response validation and matching code and ABI hashes when simulation results are present, local intent verification and two live clock samples before signing. Submission also requires signature verification, public-key decoding, assembly and a third live sample. The two admission and two receipt hashes must equal the expected hash when their guards pass. |
| Browser gas estimation, fee quotation and admission in the [console](../scripts/serve_contract_console.py) | `simulated`, `fees`, `signing`, `accepted` | For estimated browser calls, the fee gas limit, simulated target and digests, draft window and returned admission metadata agree at the checked stages. |
| Console `verify_local_call_intent` and Rust [call intent verifier](../tools/contract_deploy/src/call_intent.rs) | `intent_before_signature` | Assuming successful verification implies the projected Rust and Python checks, reaching signing requires at most 2 MiB of JSON, a nonempty payload of at most 16 MiB equal to the local build, agreement on the authority and resolved network, a successful key binding and fee check, equal artifact and reported code hashes, matching argument digests, and a locally derived signing message equal to the payload digest. |
| Console `signer_snapshot`, config `metadata`, canonical account headers and detached `submission_request` | `only_permitted_inputs`, `public_noninterference`, `wire_noninterference` | The extracted public projections are independent of credentials and signatures given fixed visible values and availability flags. The two wire projections additionally release their respective signatures. At fixed public inputs and signatures, changing private-key and Basic-auth values has no further effect on those projections. |
| [Trader](../ui/trader/app.js) `tradeScope` and `persistPendingTrades` | `pending_membership`, `pending_projection` | The tab-storage model selects unresolved receipts. The extracted scope uses environment, chain, Torii URL and authority. Receipts with a hash select only hash and label. Without a hash, only the action label and submission start time are selected. Both projections omit the signed request and proxy errors. |
| Both UIs, console request and response helpers, [common.sh](../scripts/common.sh) structured JSON redactor | `key_policy`, `request_accepted_iff`, `hide_credentials`, `sanitized_clean`, `sanitized_noninterference`, `proxy_summary_equal_length` | The four extracted sets agree on 13 normalized credential names. For arbitrarily nested trees the modeled request gate admits only null or empty text under those names. Display drops classified fields. Proxy and evidence redaction replace them with a constant. Replacing entire hidden subtrees cannot change the sanitized result. The proxy separately omits the contents of four signing string fields and discloses their lengths. |
| Config `assert_output_has_no_credentials` and console `reject_upstream_credential_echo` | `no_echo` | For any supplied token set and three encoding functions, a successful modeled check excludes every nonempty exact token and each of its single-pass encodings as a contiguous substring. The tests exercise JSON string escaping, URL quoting and Base64. |

## Browser credential routing

[CredentialRoute](SoraSwap/CredentialRoute.lean) covers the catalog selection shared by both UIs and the Basic Auth header sent through the ordinary HTTP proxy. If client loading discards a placeholder or local endpoint, a deployment URL alone cannot select a recipient for the credentials. Without Basic Auth, the usual deployment fallback is preserved. The detached signing gate also rejects this missing-origin case.

`sent` characterizes the modeled release in both directions. The selected URL must share the retained signer origin, both the root and request must use HTTPS, and the request origin must equal the selected origin. All other request guards must have succeeded. Changing the login and password preserves the destination decision for fixed parsed inputs. `reply` excludes the header sent and its nonempty protected encodings from accepted decoded bodies and Content-Type. The HTTPS requirement reflects the [transport considerations for HTTP Basic](https://www.rfc-editor.org/rfc/rfc7617.html#section-4).

[The checker](../scripts/check_credential_route.py) checks the catalog and handler selections, URL guards, query construction, handoff, redirect policy, header and reply filter against reviewed source fragments. [Offline tests](../tests/test_credential_route.py) run both Python handlers and compare their decisions with Lean using a recording opener. The proof assumes the handler supplies the pair it resolved, stable signer lookup, correct origin parsing and normalization, origin-preserving query encoding, faithful transport and decoding, and the reviewed translation. It does not prove host or TLS security, secrecy from the selected recipient, or the absence of credentials in unrelated public fields.

## JSON field names

Both UIs, the shared console and trader request gate, the proxy summary and the structured evidence redactor lowercase each field name, then retain only ASCII letters `a` through `z` and digits `0` through `9` for classification. Thus `private_key` and `PRIVATE界KEY` both match `privatekey`, while `private_key_id` remains distinct. Every name that matched Python's previous Unicode alphanumeric filter still matches because each policy name consists entirely of ASCII letters and digits. The classifier leaves original object keys and application identifiers untouched.

[The source checker](../scripts/check_privacy.py) matches the two browser normalization and recursive display functions, Python's request and summary functions, and the evidence helper's normalization expression. [Offline tests](../tests/test_privacy.py) compare their behavior on nested objects, including decorated credential names, distinct public identifiers, and lowercase mappings that produce ASCII letters. The filter operates after lowercasing. Correspondence across runtimes assumes compatible Unicode lowercase mappings for the input.

The shell client also rejects duplicate names at any depth. For rejected
duplicate or unexpected names, the [diagnostic proofs](DIAGNOSTIC_TEXT.md)
cover the fixed message and the absence of signing and dispatch. An unknown
name is omitted even when it would pass the credential-name classifier.

## Public authorization metadata

[NativeAuthorization.lean](SoraSwap/NativeAuthorization.lean) models [the evidence exception](../scripts/native_authorization.py) before normalization. The `exempt_iff` theorem requires the exact original key `authorization` and one of two object shapes.

* A named entrypoint of a manifest-shaped object contains that exact policy object. The manifest has string code hash, ABI hash and compiler fingerprint fields and lists of permissions and entrypoints. The policy has only `kind` and `value`. The kinds `Anyone` and `RuntimeLifecycle` take null. A `Permission` takes an ASCII identifier declared in that same manifest. `policies_iff` covers nested manifest snapshots.
* A record has only the Boolean `account_exists` and `manage_alias_permission`. The latter has only `name` equal to `CanManageAccountAlias` and an object-valued `payload`. The `alias_iff` theorem permits arbitrary payload fields.

`mask_ineligible` proves that other classified entries receive the constant marker. `classified_children` covers every descendant, including fields inside a public alias payload. The structural scanners continue into public objects as well. Under `inspect_children`, the phase guard permits the exact `[redacted]` marker under nonexempt credential names, while the console diagnostic scanner permits null or empty text. Their separate free-text checks can reject additional inputs. The browser request gate grants neither public exception.

[The source checker](../scripts/check_native_authorization.py) checks the reviewed Python helper bodies and their recursive evidence callers. [The tests](../tests/test_native_authorization_proof.py) compare synthetic records with the executable Lean model, including distinct objects with identical contents. This assumes immutable parsed JSON with unique dictionary keys and faithful object identities throughout one scan. A qualifying shape does not authenticate the manifest, verify its hashes, or establish that arbitrary public values are safe to publish.

## Console response filtering

[ResponseTokens](SoraSwap/ResponseTokens.lean) characterizes selection of Basic credentials, signature and nonce request headers, string descendants of classified request keys and direct strings at top-level signing keys. Each seed contributes its raw, JSON-escaped, URL-quoted and Base64 forms. `signing_iff` covers the four names in the extracted signing policy, including normalized variants. `signing_echo` rules out an exact body echo for each nonempty value. The preparation request can still receive a newly prepared transaction.

[Decoded replies](DECODED_REPLY.md) describes the raw body and Content-Type checks, the parse that keeps all object pairs including overwritten fields and the extra scan after one layer of escape decoding, even for incomplete diagnostics. [CredentialRoute.disclosure](SoraSwap/CredentialRoute.lean) applies these checks to the Basic header sent to the selected origin. [SubmissionReply.withheld](SoraSwap/SubmissionReply.lean) applies them to the encoded transaction payload, both signatures and nonce recovered from a modeled estimated browser submission. The `nonempty` theorem derives nonempty values for all four fields from the two signature checks, the detached payload size check and the [browser send guard](SoraSwap/BrowserSubmission.lean). The response gate excludes each original value and every nonempty selected form.

[The canonical request checker](../scripts/check_canonical_request.py) checks the Python nonce validation. [The browser call checker](../scripts/check_call_budget.py) pins the corresponding Lean predicate and its use in the send gate. `Delivery.nonce_ok` derives a length of 1 through 256 bytes and byte values from 33 through 126. [Differential tests](../tests/test_canonical_request.py) compare all single bytes and boundary lengths. This proves the format restriction. Generation, freshness and uniqueness are separate assumptions. The guard models send eligibility, leaving earlier signing and validation order outside its scope.

[The checker](../scripts/check_response_tokens.py) matches the token builder and both return paths. [Tests](../tests/test_response_tokens.py) compare Python and Lean with synthetic inputs and exercise both fields on normal responses and HTTP errors. Incomplete fanout diagnostics report the known header name and a fixed classification. Both UI handlers map OS, validation and HTTP protocol errors from the checked invocation to a fixed connection error.

This assumes accurate normalization of request keys, unique request header names with the selected spellings, faithful decoding and the stated codec functions. Partial copies, combinations of separate fields, arbitrary transformations, other response headers and errors outside the invocation remain outside this proof. A signing field name on a nested contract argument does not alone make that argument a selected token. An earlier preparation, the recipient's copy of the request and any public chain data have separate visibility.

## Trader event streams

Both event streams in [the trader proxy](../scripts/serve_trader_ui.py) use a nonredirecting opener. Basic authentication requires HTTPS and a match between the signer, deployment and requested origins. [EventStream.lean](SoraSwap/EventStream.lean) proves `single_destination` for the modeled request and `failure_constant` for upstream open failures. Browser clients receive a fixed error with no upstream body or exception details.

The `public_query` theorem restricts forwarded parameters to seven names. After normalization, none of these names belongs to the credential or large signing field classes. With the environment, route, signer and first values of allowed fields fixed, `query_independent` proves that changing dropped keys or later duplicate values leaves the outbound request unchanged. This assumes successful bounded parsing and faithful encoding. Before opening the stream, the proxy also checks the complete URL, including query values, in literal, percent-decoded and form-decoded bytes against every configured key and Basic pair. It checks the joined Basic input for signing material and the fixed `Accept` value against the same public field policy.

The proxy checks the original line and a copy after one pass of the [JSON escape decoder](SoraSwap/OutputEscapes.lean) before writing whenever any Basic pair is configured. It retains a separate suffix for each check, each at most the longest protected token. This covers matches across successive lines in either representation. Each line is bounded at 1 MiB, including any LF. An oversized line, failed read or match stops the stream. The final read may be unterminated. The proxy never continues after forwarding such a read.

[LineDecoding](SoraSwap/LineDecoding.lean) proves that physical LF is a decoder boundary, including for a malformed Unicode escape or an unmatched surrogate. Its `append` theorem lets `relay_clean` establish that scanning the decoded lines gives the same protection as decoding the whole output. An escaped newline is a decoded byte and leaves the physical line boundary unchanged. `relay_extensional` proves that duplicate removal and token ordering do not matter. For complete bounded reads with LF on every nonfinal read, `relay_iff` characterizes the two rolling Basic checks. Python also applies the [fragment guard](#readers-that-start-inside-escapes) to each physical line for Basic credentials, including when no private key is configured.

The Basic credential inputs are the password, login and password joined by a colon, their Base64 representation and the Basic header value. Checks include the raw, JSON-escaped, URL-quoted and Base64 forms of each nonempty seed. `release_both` covers the original and decoded streams. For an interrupted write, `release` excludes raw matches in any delivered prefix. `quoted_release` also excludes matches in the decoded content of any quoted field or complete sequence of encoded characters after an opening quote in that prefix. A write interrupted midway through an escape can affect decoding at the cut, so this last theorem uses the fully checked stream to establish the result.

[The binding check](../scripts/check_event_stream.py) covers both GET routes, request construction, the shared decoder, cleanup and the read and write loop. [The tests](../tests/test_event_stream.py) compare the Lean relay against both handlers with synthetic credentials and intercepted requests. The proof assumes faithful URL parsing, codecs, credential selection, transport and ordered reads and writes. At a fixed endpoint with the same clean upstream input for two credential pairs, `unchanged` gives equal browser-visible responses. Upstream behavior can depend on the credentials. Short credentials may match ordinary event data and close the stream. Partial matches, termination, timing, arbitrary decoding, browser reassembly of event fields, combining separate connections and errors before the upstream request remain outside this guarantee.

[SignerEvents](SoraSwap/SignerEvents.lean) treats the Basic checks as a
prior decision. When any signing key is configured the handler retains up to 256
bytes each of the raw stream, its one-pass decode and the Base64-normalized
forms of both. `sent` and `quoted` cover the delivered bytes and supported
quoted values. `lineBreak` covers decoding a prefix ending in LF and
`complete` covers the fully written stream, including a final line without LF.

A reader can start inside an escape on an earlier line. Even a long run
of escaped whitespace on later lines can disappear during Base64
normalization. [EventRestarts](SoraSwap/EventRestarts.lean) proves that
the usual decoded start and the starts just after each backslash suffice.
The longest seed pattern has 44 significant bytes. The proxy keeps up to
44 normalized bytes for each distinct alternate ending, tests it against
the next 44 significant bytes and drops endings already covered by the
main history. Python stops before writing a line if the candidate set
exceeds 1,024 entries.

[EventContinuation.observed](SoraSwap/EventContinuation.lean) excludes
Base64 messages containing the bound seed in the supported readings of
every contiguous fragment of a written prefix, even when a short write
cuts an escape. The model assumes each further line follows a physical
LF, successful checks on the offered bytes and an accurate prefix on
interruption. Python stops immediately on a short write. The theorem
concerns embedded seeds on one connection. The Python limit on the
number of continuations can cause additional refusals. [Synthetic
tests](../tests/test_credential_fragments.py) cover both routes, including
a restart followed by more escaped whitespace than fits in the history.

## Browser access logs

[AccessLog.lean](SoraSwap/AccessLog.lean) models the console and trader handlers' formatted access messages. `query_scan` proves the scanner visits each field in order, including duplicate names. `hidden_iff` characterizes which decoded keys and nested matches cause redaction. `noninterference` proves that replacing values under classified keys, even with values of different lengths, leaves the whole emitted line unchanged. It also covers changes between two detected nested secrets and changes to matched URI credentials. `history` extends the output guarantee to sequences with the same public view.

The theorem assumes a well-formed query, a prefix without query separators, a tail at a value boundary and fixed URI match boundaries. Regex match groups, URL parsing, UTF-8 error recovery and the host's log formatting are inputs. Client addresses, query names, paths and ordinary fields remain public. Unclassified values longer than 256 characters expose their length. The name-based proof does not cover arbitrary free text or malformed queries. The [final line check](#signing-keys-in-requests-replies-and-logs) also screens unclassified text for registered credentials. [The source check](../scripts/check_access_log.py) binds the modeled helpers and handlers to Python. [The tests](../tests/test_access_log.py) exercise their correspondence with synthetic requests.

## Health and signing error text

[Diagnostic text](DIAGNOSTIC_TEXT.md) checks the ordered substitutions and the selected fields for console health issues and shell errors. This includes Basic credentials matched in authorization and proxy authorization fields. The detached signing failure also applies redaction before the 512-character limit. The shell displays only four reviewed failure labels. The `rejected_code` theorem gives the same diagnostic for every other code as for a missing code. With equal filtered labels and fixed public metadata, `report_public` proves that aligned edits to masked values in the selected detail leave the report unchanged. The proof assumes the actual regex captures. Unmatched text, escaped JSON keys, other channels and raw result fields remain outside the guarantee.

[Warning paths](WARNING_PATHS.md) checks the local path matching and basename
rules used in signer warnings and diagnostic text. Two warnings with the
same visible text and selected filenames remain indistinguishable when
only the captured directories change. Filenames and unmatched text remain
visible. A fully matched bare home directly under `/Users` or `/home` has
the constant replacement `[local-path]/[user]`.

## Browser storage

[Persistence.lean](SoraSwap/Persistence.lean) checks the four [console](../ui/contract_console/app.js) local storage keys, the three [trader](../ui/trader/app.js) preferences and the pending-trades tab key. The extractor resolves direct writes to literal keys and state expressions and checks selected helper bodies. [Synthetic tests](../tests/test_privacy.py) run the actual JavaScript helpers with in-memory storage, a fixed clock and no network.

* For console calls with a verified or attempted hash, `preview_bounded` proves that each saved preview container includes at most eight visible object fields or four array entries through two levels. Deeper containers collapse to an object marker or an array length. The history also lists up to twelve visible top-level keys. With other data fixed, replacing entire subtrees under any of the thirteen classified names cannot change the preview or key list (`history_noninterference`). This assumes ordinary JSON, stable enumeration order, faithful key normalization and scalar rendering.
* The trader retains selected environment, public authority by environment and live mode. `preferences_noninterference` and `tab_noninterference` cover these writes and changes to unselected receipt fields at fixed scopes, labels, outcomes, hashes and applicable timestamps.
* `console_cleared` and `trader_cleared` cover the final state after successful, uninterrupted clears. The console first clears history and status, then writes all four empty collections. The trader removes the tab key and all three preferences. Failed writes can leave earlier data, and another tab can repopulate local storage.

[Storage histories](STORAGE.md) extend these results across saves, scope changes and clears in one tab. With faithful serialization and synchronized session data, the trader selects pending reminders by authority, environment, chain and Torii URL. All scopes share one storage key. A script that reads the key directly can see every scope.

The `StorageHistory.raw` theorem compares all modeled writes, removals and intermediate storage snapshots in two histories. With equal initial storage, selections and visible inputs, histories can independently change omitted receipt details and add or remove resolved receipts at every save. These changes leave the entire observed sequence unchanged. The proof requires a common deterministic encoder and covers successful, serialized operations.

### Partial saves and failed clears

[ConsoleStorage](SoraSwap/ConsoleStorage.lean) starts with the retained
records before serialization. A call awaiting a hash saves its public
identity. For a record with a hash, `raw` permits adding, deleting,
renaming or replacing classified fields at any depth as long as removing
all such fields leaves the same ordered public tree. It derives equality
of the key lists, previews and resulting writes across console saves and
trader actions. The call identities, hashes, public metadata including
authority, gas and bridge IDs, and the retained record order stay fixed.

[StorageFailures](SoraSwap/StorageFailures.lean) follows each attempted
write and removal. A failure leaves the slot unchanged and the UI can
continue with later operations. Under the same initial agreement,
`identical` proves equality of attempted operations, success flags,
intermediate stores and final contents. The common writer can decide
each outcome from the serialized operation and prior observations.
This assumes the same schedule of actions, faithful scalar rendering,
lowercasing and serialization, and no reload or concurrent writer.
Exception text and timing are outside the observation.

In the [examples](SoraSwap/StorageFailureExamples.lean), a failed
bookmark overwrite and a failed tab removal leave both values present.
The proof lookup reset still succeeds. A public route change is visible.
The [offline test](../tests/test_storage_history.py) compares all 17
attempts and occupied slots with the JavaScript helpers, with and without
the two failures. It also compares the raw JavaScript writes when hidden
fields and omitted receipt details change.

### Reminders after a reload

[TraderReload](SoraSwap/TraderReload.lean) starts a fresh session map from
the tab key at each visit. It models the trader's `loadPendingTrades`
checks. A hash must contain 64 lowercase hexadecimal digits with at least
one nonzero digit. Without a hash the start time must be a positive integer
at most 8,640,000,000,000,000 milliseconds. An invalid present hash cannot
fall back to the time. Unknown labels become `Trade`. Restored hashes get
an in-memory reminder flag. No restored record carries an outcome, request
or note, and a reminder provides no proof of submission or finality.

`projection` preserves the order and multiplicity of accepted reminders
within each scope. `repeated` proves that another save and load with the
same action labels preserves this view. `identical` extends the omitted-field
guarantee to a sequence of visits, including read failures, individual
write failures and partial clears. It compares every fresh session map
and the cumulative storage log. `recovered` derives the next successful
read from the last successful tab write or removal. A failed removal can
leave an old reminder available even if an earlier read failed.

The [kernel examples](SoraSwap/TraderReloadExamples.lean) and
[offline comparison](../tests/test_trader_reload.py) check mixed scopes,
duplicate hashes, invalid entries and a successful clear after a failed
one. The comparison runs the trader helpers with the actual action
catalog and in-memory storage. The model assumes faithful JSON decoding
to four-component scopes, string hashes and labels, and numbers rendered
in their JavaScript notation. Missing or null hashes use the no-hash path.
It assumes a fresh map on each visit, equal initial storage, matched
selections and actions, common read results and write policy, and no
concurrent writer. A failed read or parse yields no entries on that visit.
Malformed JSON structures, scheduling of callbacks, and automatic choice
of preferences and console inputs on reload are outside this result.

The console retains public call metadata, account and bridge identifiers, status diagnostics, proof lookup history and parts of nonclassified arguments. The model assumes public fields, including URLs, identifiers and error strings, contain no credentials. It does not sanitize preexisting browser data or establish confidentiality against other scripts with storage access. The source checker matches selected JavaScript forms and assumes their ordinary execution. It does not analyze indirect storage access or arbitrary callbacks.

## Signing routes

The [console](../scripts/serve_contract_console.py) and [trader](../scripts/serve_trader_ui.py) reject duplicate JSON fields at every depth. If present, environment and authority selectors must be nonempty strings without surrounding whitespace. An omitted authority selects the configured account. The [shell transport](../scripts/current_torii_contract.py) requires an explicit authority matching stdin, a configured Torii origin equal to the requested origin and the same signer checks. The signer binding is frozen. A second gate checks the actual outbound authority and environment before canonical HTTP signing. Detached calls check them on entry and again after local intent verification, before using the transaction signing key.

[check_privacy.py](../scripts/check_privacy.py) checks selected AST nodes for account derivation, override rejection, browser selectors, console views and calls, bridge inspection, trader views, batches and calls, and the CLI dispatch. It also checks the request and argument fragments in the two [shell wrappers](../scripts/common.sh). The model starts with parsed selectors, a selected signer and a fixed environment. It composes each caller gate with the key-use checks. The two detached authority samples may differ in the input model. Reaching signing implies that both equal the selected account.

The correspondence assumes ordinary execution of the checked branches, trusted imports and callbacks, stable values during serialization and signing, and a correct public-key-to-account derivation. Presence checks alone cannot establish that two keys form a pair. The environment label's mapping to a network, shell configuration discovery, caller authentication and user consent remain outside this result. The source matcher checks specific expressions and handoffs. It does not interpret arbitrary Python or shell control flow.

[IntentFields](SoraSwap/IntentFields.lean) links the verifier's nine or ten JSON fields to the estimated browser call made by the console or trader. The proof recovers the prefix given specific submitted values, two prepared hashes, the transaction bytes and the original object key orders in the payload and fee. The HTTP writer sorts keys recursively and loses those orders. The helper can observe them. The caller's environment, helper arguments and files are outside this projection.

[IntentCredentials](SoraSwap/IntentCredentials.lean) applies the browser's classified-name policy to the local handoff, including emitted frames for calls that later fail. The proof connects the helper's decoded payload and the signed HTTP payload on successful deliveries. It requires the [nested payload correspondence](NESTED_DISCLOSURE.md) and an ordered decoder for the local JSON prefix. User values under unclassified names and the contents of the quoted fee are outside this guarantee.

The [binary stdin proof](CALL_PAYLOAD.md#what-can-be-recovered) characterizes the full verifier input on two successful checked payments. The JSON prefix and the canonical transaction fields are visible. Keeping those observations fixed makes the frame independent of other credential and signing inputs. This guarantee excludes the configuration files and process memory.

The native `verify-call` helper reopens the selected client and resolves any `network_id_file` independently. Its JSON reply contains only `network_id` from the same configuration used to construct the transaction and `tx_hash_hex` from the builder. The caller rejects duplicate fields, an unexpected schema, a bare hash or a network different from the frozen signer before transaction signing. The source checker matches the Rust handoff and Python reply checks. Lean models the network comparison on decoded strings and assumes faithful serialization, parsing and execution of the checked helper. The `intent_before_signature`, `transaction_origin` and `detached_handoff` theorems bind this network to the selected signer. They permit different files resolving to the same signing identity.

The console discards the verifier's stderr. It checks the process status before decoding stdout as UTF-8. A nonzero exit always produces the same diagnostic, even when stdout contains a valid success reply. `verifier_streams` proves independence from stderr and, on failure, from stdout. `verifier_before_sign` requires a zero exit and successful reply validation for signing. These results assume the extracted process handoff and that the local verification flag is its success indicator. They concern the caller's reply, excluding the helper's other possible outputs and operating system logs.

## Shell submission failures

The [shell helper](../scripts/current_torii_contract.py) uses the same response checks as the two UIs. It replaces exception details with fixed diagnostics. Before submission it distinguishes typed timeouts, connection resets, refused connections and unavailable local addresses, including those wrapped in a URL error. A message containing the words "timed out" alone does not qualify. The selection depends on the exception type or error number. This preserves retry signals for those conditions without copying text supplied by the upstream.

[CredentialRoute](SoraSwap/CredentialRoute.lean) proves that changing the details of a classified exception preserves the public result. During submission `submit_handoff` gives the same outcome as the ordinary reply gate. `dispatch_iff` covers a readable response at that boundary, before final validation. `uncertain` proves that a transport failure or rejected reply at this stage preserves the local transaction hash, produces the fixed reconciliation message and sets exit status 75. The retry guard is false for that status under every retry budget and transient-error classification.

[The checker](../scripts/check_credential_route.py) pins the shell proxy invocation, detached submission error, command handler and retry decision in [common.sh](../scripts/common.sh). [Offline tests](../tests/test_current_torii_contract.py) exercise the helper with synthetic exceptions and run the zsh retry loop against a local stand-in. [Projection controls](../tests/test_credential_route.py) change the hash, exception selection, role of the retry marker and exit status. These checks assume the local verifier supplies the correct hash, ordinary Python exceptions and faithful propagation of the helper's exit status. Process termination, unrelated outer retry loops, manual resubmission, upstream execution and finality remain outside the theorem.

## Trader allocation reads

[AllocationRead](SoraSwap/AllocationRead.lean) and its [source checker](../scripts/check_allocation_read.py) cover the trader's allocation endpoint. The first read requires the configured signing account, the same environment and a unique matching sale factory. Discovery uses two fields. The second read requests the allocation and its sale. Both buyer checks must identify the signer's account and both records must identify the same sale. Every field returned comes from the second record, with the exact selector order. An absent seeding deadline is allowed only for a record whose success flag differs from `"1"`. The [tests](../tests/test_allocation_read.py) include malformed records and mismatched buyers.

The model trusts name validation, JSON quoting and decoding, upstream selector parsing, correct configuration and truthful state responses. It proves a restriction on what this route publishes. Anyone who can access the service and supply the bound public identity may still request that account's state. It establishes neither ownership of the browser session nor secrecy of public chain data. The ordinary Torii proxy invocation in each UI maps OS, validation and HTTP protocol exceptions from that invocation to one connection error independent of the URL, path and exception text. This does not cover other errors or upstream response bodies.

## Which pages can use the local signer

The console and trader servers hold the signing key and do not authenticate users. [BrowserBoundary](SoraSwap/BrowserBoundary.lean) covers the check both servers apply to every request before choosing a handler. `Host` must name the address of the accepted connection, or `localhost` on loopback, with the listening port. An `Origin` must be the `http` origin of that same host. `/api/call` also requires a loopback connection.

`page_iff` characterizes the POST requests a page can have dispatched: exactly those from a page served by this listener to the authority it was loaded from. `rebound` and `rebound_read` exclude a page whose own domain was made to resolve to this machine. The browser treats such a call as same-origin and sends no preflight, so the JSON content type alone does not stop it. `signed_page` composes this with [public mutation consent](#public-browser-mutations), and `remote` shows that a listener on another interface cannot use the key. `private_refusal` shows that a refusal is independent of the configured accounts and keys.

The model assumes browsers set `Host` from the URL and send the serialized page origin on every POST, that header parsing is faithful, and that `getsockname` reports the connection's local address. `direct` states the limit: a local process that is not a browser can choose both headers and is dispatched. The check does not protect against other software running on the same machine, a compromised browser or extension, or a port forwarder that connects from loopback.

[The checker](../scripts/check_browser_boundary.py) binds the shared decision, both request hooks and the refusal to this model. [The tests](../tests/test_browser_boundary.py) compare the Python and Lean decisions and send real socket requests to both servers.

## Public browser mutations

[MutationConsent](SoraSwap/MutationConsent.lean) connects the console and trader call routes to the transaction signing stages. The public labels `production` and `testnet` require the exact value `1` in their respective `SORASWAP_ALLOW_PRODUCTION_MUTATIONS` and `SORASWAP_ALLOW_TESTNET_MUTATIONS` variables. With a public label disabled throughout a sequence of requests, none of its attempts reaches the detached transaction signer, even with other labels interleaved. When the signer retains a validated Torii endpoint after loading, the selected endpoint must have the same parsed origin. The loader can discard a placeholder or reserved endpoint. In that case, the catalog can use the deployment URL alone. The estimated-gas case also satisfies the simulation and charge bounds below.

The service checks deployment diagnostics at startup. For an exact public label listed then, `public_signing` requires empty startup diagnostics if the permission decision is unchanged at request time. The proof treats the diagnostics as input and makes no claim about later evidence changes. Startup compares exact labels. Request policy uses the stripped, lowercased name. Local and custom labels permit mutations by default. Proper classification and configuration of environments, stable signer selection, correct parsing and normalization, and trustworthy callbacks are assumed. This gate concerns transaction signatures on the browser call route. It does not establish individual user consent or prohibit HTTP signatures for reads.

[The checker](../scripts/check_mutation_consent.py) matches the selected Python control flow, extracts the flag names and checks the Lean projection alongside the signer route checks. [The tests](../tests/test_mutation_consent.py) exercise both handlers with synthetic deployment directories, signer records and diagnostics. They intercept dispatch before any network or signing operation.

## Browser gas, quotes and admission

[CallBudget](SoraSwap/CallBudget.lean) strengthens the detached signing model for browser calls with gas estimation enabled and shell timing disabled. The first successful simulation at the cap sets the code and ABI hashes. The next budget rounds 120% of measured gas up, subject to a floor of 1,500,000 and ceiling of 50,000,000. Each out-of-gas retry grows the limit by 25%, rounded up and capped. Sixteen increases from the floor reach the cap. An accepted sequence therefore contains at most 18 replies, including the first simulation and a final success at the exact fee gas limit. All replies must agree on the contract, entrypoint and both hashes.

Reaching transaction signing requires an authority quote with at most two distinct charge kinds in protocol order. Each canonical amount has a positive mantissa below 2^511, at most 154 digits and at most 28 fractional places. The checks before native verification and signing must occur before the requested creation time plus 900,000 ms. Sending adds a third clock check. A successful admission response must preserve the prepared fields, including the quote, and both transaction hashes on both the receipt and response must agree with the local result. A bad admission response may arrive after submission.

[BrowserSubmission](SoraSwap/BrowserSubmission.lean) starts after address resolution. For a successful send, `submitted` derives the mutation permission, endpoint, estimate, quote, three clock checks and [both signing inputs](#linking-the-two-signatures-on-a-submitted-call) from one run. The wire fields preserve the authority, simulated address and method, optional arguments, creation time and TTL. The decoded fee equals the prepared quote. The generic proof assumes faithful native handoff and round trips for the submitted JSON and fee. The separate `admitted` equivalence uses a decoded response and the locally supplied hash. A release of a signature does not depend on receiving a response.

[The signed body codec](BODY_CODEC.md) proves the outer JSON round trip for the reviewed key set and framed payload and fee fragments. It supplies the decoding evidence for a successful estimated send. The recipient can recover the entire payload and fee strings, transaction bytes, verification key, timing, nonce and both signatures. [BrowserTransport](SoraSwap/BrowserTransport.lean) proves that two successful histories yield the same sequence of bodies and modeled headers exactly when their public fields and both signatures coincide at each position. The proof does not assume that the two histories start with equal public fields. The outer codec excludes classified credential names at the top level.

[The nested disclosure proof](NESTED_DISCLOSURE.md) follows the selected payload from either browser handler through object sorting, signing and decoding. Given faithful copying and supported nesting depth, `Protected.packet` proves that every classified member in the observed payload has value null or empty text. Both display filters remove those members. This depends on the reviewed normalization and classification. A secret in free text, an unclassified field or an upstream fee can still reach the recipient.

[Browser preflight](BROWSER_PREFLIGHT.md) shows what the receiver learns before signing a transaction. The first attempted simulation already carries the full intent, including the arguments. A timeout or a later refusal cannot retract that disclosure. The model covers up to 18 simulations and one preparation, with a separate check for authenticated HTTP requests.

[Local deployment selection](DEPLOYMENT_INTENT.md) covers the check immediately before the browser hands the client configuration path and selected artifact to the native verifier. Missing or ambiguous deployment matches prevent this invocation. With a stable catalog and faithful native hash check, the delivery proof connects the local file to the simulated contract. This does not authenticate the local filesystem or cover shell artifact overrides.

[BrowserDisclosure](SoraSwap/BrowserDisclosure.lean) reconstructs each successful submission and lists of submissions from the authority, address, entrypoint, optional arguments, creation time, TTL, final encoded quote, full transaction payload, public verification key, timestamp, nonce and two released signatures. With the same public inputs and JSON encoder, the modeled records agree exactly when their signature pairs agree. With a common decoder, this equivalence also holds for the ordered sequence of serialized bodies and headers. The initial fee encoding, private signing key, tool transcripts, simulation replies and configuration need not agree. This covers successful submissions only. It leaves the information content of signatures, public fields, choice of destination, failures and timing outside the claim.

[BrowserHistory](SoraSwap/BrowserHistory.lean) carries that evidence through the tagged journal. The host supplies a complete history for that key, the link from request to invocation and the mapping from address to module. Other signed calls remain possible, including old requests that could be replayed. The disabled-mutation bound on principal losses also assumes no key exposure, conflicting body digest or matching release outside the covered attempts. It includes untagged outgoing payments in the bound and excludes network fees.

[BrowserExample](SoraSwap/BrowserExample.lean) gives a synthetic successful run with nonempty arguments and a single charge. Both this example and [SignedExample](SoraSwap/SignedExample.lean) use the verified outer encoder and decoder. The nested fee codec covers the two example fees. The simulation retries from 1,500,000 gas to 1,875,000. A different response fee fails admission even when all four hashes agree. Removing the public mutation flag prevents this submission. [BrowserFunding](SoraSwap/BrowserFunding.lean) checks both a debit with this browser origin and an alternative explanation using a previously released request.

[The checker](../scripts/check_call_budget.py) extracts the budget arithmetic and checks the console and trader branches that assemble the estimated call, including payload omission, timing and the detached signer handoff. It also checks the corresponding Lean definitions. [The tests](../tests/test_call_budget.py) exercise the real control flow with synthetic replies, a fixed clock and a mock signer. The model starts after parsing, assumes canonical typed values, accurate clock samples and faithful callbacks, and treats business failures outside these checks as stopping the call. A quoted maximum is an upstream input. These results establish no independent spending cap in asset units, economic fairness, actual fees charged, execution success or protection from replay.

## Public key fields

[PublicKeyRole](SoraSwap/PublicKeyRole.lean) checks what may occupy the public key field before inspection, treasury output and authority conversion. The role check allows an absent field when the surrounding client mode permits it. A present field must be text without ASCII controls. It cannot equal a nonempty configured private string after trimming. The console checks its already trimmed signer inputs. Both paths reject a complete embedded Ed25519 seed tag (`802620` and 64 hex digits) or pair tag (`802640` and 128 hex digits), even if the configured private key is different or absent. The guard accepts either case in the hex payload for detection. It recognizes the seed portion of a configured pair separately, including when the configuration uses the `ed25519:` prefix.

For a recognized private key, `Safe.no_seed` excludes any substring of the public field that hex-decodes to that seed, including independently mixed case, missing tags and replacement tags. `Safe.separate` rules out even a syntactically valid Ed25519 public key decoding to the same bytes. `published` identifies the guarded text in the metadata projection, treasury line or console converter arguments. `shell_forward` carries the metadata or treasury result to the shell converter's final argument. Local authority lookup now requires the same complete client configuration as the inspection helper. [The private renderer](../scripts/secure_client_config.py) checks the chosen public field against both the original and the effective private key. `rendered_keys` covers materialization and treasury creation, including an override of just one field. `treasury_keys` and `treasury_forward` cover reading an existing treasury and forwarding its public field to the converter with both clients' checks in force.

For recognized Ed25519 keys, `Safe.seed_bytes` applies the [seed check](SoraSwap/SeedEcho.lean) to the UTF-8 bytes of each guarded field and to the result of one pass of the modeled JSON escape decoder. It excludes the raw seed, mixed-case hex, standard Base64 with or without padding, and the signer's DER private key in bytes or Base64. The checks are per field. They cannot rule out arbitrary encodings, repeated escaping, split values or unrelated secrets.

The [source gate](../scripts/check_public_key_role.py) checks the guard, imports, key selection and ordering, including the shell functions. [Offline tests](../tests/test_public_key_role.py) compare Lean and Python, run the standalone inspector and use a recording shell converter. The model assumes faithful TOML decoding, trimming, regex matching, JSON selection and argument passing, and successful independent checks. The field proof models the selected text before serialization. Acceptance can reveal a bit. At fixed public inputs, two accepted releases agree even when private inputs differ. This allows opaque public identifiers, does not establish key ownership or pair validity, and leaves other encodings, other public fields, unrelated secrets and direct calls without a configured private key outside the seed comparison.

### Rendered metadata and signer addresses

The inspector checks the **finished JSON string** before printing it. The
`metadata_no_seed` theorem uses the actual rendered line in the model and
allows an arbitrary JSON encoder. Even a key copied into the chain or URL
cannot appear as a contiguous hex encoding of the configured Ed25519 seed on
an accepted line. `metadata_seed_bytes` extends the same seed check to that entire line before and after one escape decoding pass. `metadata_agree` proves that two accepted lines with the
same public inputs are identical. Rejection can disclose that a check failed.

In curl mode, `first_line` covers the origin only. The following line can
carry Basic credentials. `binding_fields` covers the selected network and
the normalized URL retained in a configured browser signer, before any
address conversion. Dropping a reserved endpoint cannot replace it with
another URL. The [checks](../tests/test_public_key_role.py) exercise mixed
hex case, credentials in other fields and the standalone helper. The guard
does not detect arbitrary encodings, fragments, credentials split across
fields or secret information in requests by other programs.

## Configured signer diagnostics

[SignerDiagnostics](SoraSwap/SignerDiagnostics.lean) relates the authority and warnings shown in the console snapshot to the [loader and converter](../scripts/check_signer_diagnostics.py). The converter command carries the public key and network prefix. The child receives no standard input and its standard error is discarded. With metadata, placeholder and availability flags, endpoint classification and the disclosed outcome fixed, changing secrets, parser details, subprocess errors or failed stdout leaves the published result unchanged. For a real public key, an explicit override can succeed only when the public authority agrees. All unsuccessful process exits and converter exceptions share one warning.

The model covers rejected decoding and otherwise validated configured signers. The basename, flags and error class are public. For keys accepted by the Ed25519 request signer, [the authority check](#canonical-i105-authorities) also covers arbitrary output from a successful process. Other public key schemes still rely on the CLI for display and cannot use that signer. Inherited environment variables, separate URL and network validation, deployment warnings, timing and the converter implementation remain outside this proof.

## Testnet client selection

[ClientIdentity](SoraSwap/ClientIdentity.lean) models the Taira checks used for the three inspect formats, private key extraction and materialization. With the testnet environment and canonical identity arguments from [common.sh](../scripts/common.sh), `selected` characterizes the admissible chain, network, profile and discriminant and excludes either retired override. `successful` connects those checks to the selected credential sources. Materialization writes discriminant 369 and can take a separate keypair from standard input. The [source check](../scripts/check_client_identity.py) and [synthetic cases](../tests/test_client_identity.py) exercise this boundary.

The proof assumes trusted CLI arguments, parsing, normalization and serialization. It does not authenticate the endpoint, verify key ownership, or cover direct invocations that omit the testnet profile or replace its arguments.

## File identity and content

[FileIdentity.lean](SoraSwap/FileIdentity.lean) covers the client configuration, console signer and token reads checked by [check_file_identity.py](../scripts/check_file_identity.py). Successful reads have equal ten-field metadata at the non-following path lookup, opened descriptor and descriptor after reading. The last observation concerns the descriptor. The pathname could have changed. Configuration and signer reads are bounded to 1 MiB, token reads to 64 KiB.

The theorem `coherent_read` assumes sequential reads from a stable descriptor, faithful metadata, and monotonic change times that advance strictly on changes of content between observations. It proves that the returned bytes match those at the pre-open lookup. The theorem `same_stamp_is_insufficient` gives a model in which the metadata agrees and the bytes differ. Filesystem guarantees, path containment, inode reuse, ACLs, blocking and subsequent handling of read bytes require independent controls.

### One configuration across CLI export and browser signing

[KeyContinuity](SoraSwap/KeyContinuity.lean) connects two sequential
reads in either order. It applies the change-clock assumption above
through the gap between them and requires a common TOML projection for
`account.private_key`. If both reads pass and their starting change
times agree, `selected` recovers the same file bytes. The browser strips
the configured string before parsing the seed. The CLI's
`private-key-file` command writes the literal UTF-8 value followed by LF.

* `emitted` checks each short write, the final private path and the
  cleanup guard for unchanged metadata with the original device and
  inode suffix. `readback` also requires that the written bytes are
  present at publication and the change clock stays equal through a
  subsequent checked read.
* `delivered` identifies the seed parsed from that literal after trimming
  as the input to both the browser transaction and HTTP signing tools.
  `repeated` compares submissions across profiles under the same read
  conditions and equal exports. `excluded` rules out the file contents
  and private DER in both raw and unescaped output from a successful
  [CLI scan](#cli-credential-scan) using that configuration.
* `native` characterizes compatibility with [PrivateAdmission](SoraSwap/PrivateAdmission.lean).
  This parser accepts the export exactly for a nonzero seed with an
  already canonical uppercase field. A lowercase spelling can still sign
  in the browser. The [manifest signing proof](#manifest-signing-and-fee-limits)
  covers the separate SoraFS parser and its key handoff.

The [examples](SoraSwap/KeyContinuityExamples.lean) use a public test
vector and model two reads, two writes, a later configuration change,
and cleanup rejection. The [offline test](../tests/test_key_continuity.py)
uses synthetic TOML, the real file helpers, the browser loader and both
signing entry points. It intercepts account conversion and the OpenSSL
calls. The proof assumes the observed configuration fields and process
inputs are authentic. It makes no guarantee of secure erasure, uninterrupted
filesystem identity or successful unlink.

### Signing profiles and posted rows

[WriterKey.protectedOutput](SoraSwap/WriterKey.lean) applies the scan result
to the seed associated with a [posted instruction](WRITER_RECEIPTS.md#signing-profiles-that-share-a-secret).
It uses the releasing profile’s stable configuration, the private CLI
export, the same sampled key in the scan and a passing scan. Under those
conditions the browser parser selects the charged seed. The concatenated
outputs satisfy `TextSafe` for that seed. Neither the complete exported
record nor its private DER appears in the raw stream or the modeled
unescaped stream. This covers only the representations checked by the
scan. The [deposit fixture](SoraSwap/DlmmKeyExamples.lean) connects the
lowercase configuration to both signing operations using synthetic tool
outputs.

The [disclosure proof](SoraSwap/WriterDisclosure.lean) uses the same
receipt to describe what is sent. The observer of a successful call sees
the payload strings, transaction bytes, public key, fee, timing and
signatures. The proof excludes reserved credential names inside the
approved argument object. It does not redact argument values or protect
information already present in those public inputs.

### Public key agreement across configuration reads

The frozen signer and the native verifier can read different configuration files. [SignerCommitment](SoraSwap/SignerCommitment.lean) checks the consequence of the two paths selecting the same single-key account. The commitment includes a class header, curve and personalized 48-byte digest. For Ed25519 the digest input is `04 00 01 20` followed by the 32 verification-key bytes. `frame_injective` covers both the short and extended length encodings through 65,535 bytes.

For a successful detached submission, `wire_keys` binds the selected authority and network to the public fields and both verification calls. The native public key must have the same curve. Either its bytes agree with the frozen key or the proof supplies distinct framed inputs with equal digests. `need_separation` demonstrates why equality alone cannot be inferred for arbitrary hash functions. Given absence of a collision for these two inputs and the file history assumption above, `from_file` relates the first configuration read to the native key, the transaction public key and the HTTP header.

For the concrete digest, `wire_identity` proves that the JSON authority resolves to exactly the 50-byte identifier carried in `X-Iroha-Account`. The separately loaded key also derives this identifier. Neither conclusion requires digest injectivity. This general theorem takes the address resolver as an input. The [I105 specialization](#canonical-i105-authorities) supplies the parser and derives equality of the two account discriminants. Both paths still require a consistent algorithm-to-curve mapping, the same call and frozen signer at each stage and a common digest implementation.

[The checker](../scripts/check_signer_commitment.py) pins the reviewed Iroha key accessors, frame and digest parameters, account derivation, witness comparison, native verifier operands and canonical client header conversion. [Negative controls](../tests/test_signer_commitment.py) check source changes. [Public vectors](../tests/test_signer_commitment_vectors.py) compare the Iroha Ed25519 example and length boundaries, including the concrete digest in Lean and Python. These comparisons sample implementations. They cannot certify every input, the deployed binary or acceptance by Torii. Different private file contents can lead to the same public key. These theorems establish no private-file equality, binary provenance, cryptographic hardness or protection against a compromised host.

### Canonical I105 authorities

The [console check](../scripts/iroha_i105.py) derives the expected I105 text using the 50-byte account ID that the request signer writes as lowercase hex. For a recognized Ed25519 public key, the last nonempty stripped line must equal that text, including the chain prefix, exact symbols and checksum. A mismatch has the same public warning as a failed process. No operator override can turn it into a successful binding. This check is on the configured loader path. A caller that constructs a signer directly is outside this guarantee.

| Lean proof | Result |
| --- | --- |
| [Grouped conversion](SoraSwap/I105Groups.lean) and [I105 rendering](SoraSwap/I105Horner.lean) | Every 50-byte string survives conversion to digits and back. The first two bytes and twelve big-endian words feed a Horner calculation in base 105⁴. The carry fits 32 bits, the intermediate fits 64 bits, and each input prefix uses at most 15 of 16 group slots. The final body fits 60 of 64 digit slots. |
| [Radix arithmetic](SoraSwap/I105Radix.lean) and [symbols](SoraSwap/I105Symbols.lean) | The little-endian decoder updates preserve the integer. The 105-character alphabet is injective and the Bech32m calculation with HRP `snx` produces six five-bit digits. |
| [Canonical account](SoraSwap/I105.lean) | For any 16-bit discriminant and structurally valid single-key, multisignature or protocol ID, parsing its rendering recovers it. Equal text forces equal discriminants and identical IDs. A 59-digit body cannot be the suffix of a valid 60-digit body. This rules out ambiguous numeric prefixes independently of checksum collisions. |
| [Payload decoder](SoraSwap/I105Payload.lean) and [prefix search](SoraSwap/I105Readings.lean) | Reconstruct the bytes, preserving leading zero digits, and test the header and checksum. Check named prefixes or the one to five decimal digits after `n`. Only one successful reading is allowed. The result agrees with the canonical parser for every string. For a valid address all candidates have at most 70 payload characters, within Iroha's 16,384-character limit. |
| [Configured authority](SoraSwap/Authority.lean) | `loaded` identifies every accepted Ed25519 authority and override. `rejected` hides an arbitrary mismatched last line. `binding_iff` characterizes the native check even before a submission. Given the loader result and the modeled native verification of the separately loaded public key, `from_loader` proves that a successful delivery uses one account discriminant, one 50-byte ID, and matching authority and request headers. Different keys for that ID imply an explicit digest collision. |

Only the most significant output group loses padding. Each leading zero
byte contributes one zero digit, including for the all-zero input.
`exact_body` proves that the grouped writer agrees with the mathematical
digits for every valid account. `authority` specializes this to the
verification key and recovers its exact identifier from the address.
The [Rust comparison](../tests/test_i105.py) compiles the extracted
writer and compares it to integer division on 303 inputs, including all
51 possible leading-zero counts and the neighbors of powers of 105.
These cases exercise the correspondence between source and model.

The source check follows both the named chain prefix lookup and
the numeric readings. Iroha reserves decoding memory before parsing
a recognized address. Failure to allocate during a numeric reading
stops the parser. It cannot discard that reading and select a different
account. The Lean address results assume sufficient memory for the
conversion. The [source tests](../tests/test_i105.py) separately check
the allocation error branch and the expected chain discriminant.

The [protected payment example](ASSET_COVERAGE.md#owner-only-payments) exercises the configured loader result, native verification and asset replay on one synthetic request.

The account discriminant is distinct from the network ID in a signed request. Agreement does not independently authenticate an endpoint, the chain configuration or the owner of a public key. The Taira discriminant is 369 and its sentinel is `test`. Structural validity permits any nonzero single-key curve byte. Cryptographic validation of the corresponding key remains external.

[Source checks](../scripts/check_i105.py) cover the Lean projections, Python check, Iroha CLI, address implementation and native verifier. [Mutation tests](../tests/test_i105.py), [public account vectors](../tests/test_i105_vectors.py) and [signer tests](../tests/test_i105_authority.py) exercise these links without contacting a network. The Rust link relies on reviewed source correspondence. The models assume faithful key parsing and file lookup, the effective CLI and native discriminants, correct primitive implementations and adequate resources. They omit allocation failure, JSON resource accounting, error precedence and the extra long conversion used only to distinguish errors.

## Signer child processes

[SignerProcess](SoraSwap/SignerProcess.lean) covers six Python launch sites in the
console and request signer. [The source checker](../scripts/check_signer_process.py)
extracts the subprocess policy and compares the selected arguments and
data channels with the Lean model. After executable and path selection,
`independent` and `history` show that changing inherited parent channels
does not change the child observations for the same explicit inputs.
All six launches pass an empty environment, close unrelated descriptors
and discard standard error.

| Process | Explicit inputs |
| --- | --- |
| Git worktree, index and ignore probes | Repository path, command and relative filename where applicable |
| Iroha account conversion | Conversion command and public account data |
| Native `verify-call` | Command including client path, framed local request and exact transaction bytes on standard input |
| OpenSSL signing and verification | Command naming anonymous file descriptors and the ordered input files below |

Only `verify-call` receives standard input from a pipe. The other programs
receive a null input. The production signer file check requires a positive
worktree reply, a successful empty literal index lookup and a successful
ignore probe. The parent resolves Git and OpenSSL before launching them.
Inherited Git repository and index overrides do not reach the probes.

For two completed signing and verification pairs, `submitted` relates the
four explicit file lists to the prepared transaction digest and the
canonical HTTP request. For each signature the signer receives the private
key and message. The verifier receives the public key, message and
signature. The observation in `traces` contains command arguments,
channels, descriptor numbers and file lengths. With the same executable
and user ID, the possible staging observations coincide for arbitrary
valid seeds and parent channels exactly when message lengths agree.
This observation excludes the explicit file contents and program outputs.

[Offline tests](../tests/test_signer_process.py) exercise a real child
process, an unrelated inheritable descriptor, a second Git index, literal
path handling and mutations of the launch policy. The proof assumes faithful
Python, OS and executable behavior. Executable discovery, the parent's
environment, Git configuration, path integrity and files a child can open
separately remain trusted. In particular the native helper can read the
client configuration containing the private key. The isolation proof
does not establish a filesystem sandbox, memory erasure or side-channel
resistance.

## OpenSSL inputs

[SigningFiles.lean](SoraSwap/SigningFiles.lean) checks the extracted file guard and models partial writes, descriptor handoff and stack cleanup. The signer registers each temporary file with `ExitStack` before writing. Before each write and before rewinding, the descriptor must exceed 2, be non-inheritable in the parent and refer to a regular file with zero links, mode 0600, effective-user ownership and the expected size. A [synthetic child test](../tests/test_privacy.py) checks that the exact bytes arrive through `/dev/fd` after short writes. Other tests cover linked files, changed permissions, truncation, a failed second open and a subprocess timeout.

The proof assumes distinct stable descriptors, faithful POSIX metadata, write counts and seek behavior, and successful context registration and closure. It does not establish secure erasure, protection against other processes with equivalent privileges, or the behavior of OpenSSL itself.

[SigningBoundary.lean](SoraSwap/SigningBoundary.lean) compares the possible observations during staging for any two 32-byte Ed25519 seeds. Observations include the command arguments, descriptor numbers, sampled metadata, write sizes, completion or interruption of each input and cleanup order. Under content-independent OS choices, the sets of possible observations coincide exactly when the messages have equal length (`traces_iff_length`). The proof reconstructs every short-write sequence with replacement bytes and exhibits a successful trace for every input pair. All checked detached transactions have the same possible staging observations (`detached_equivalence`). For canonical HTTP requests a completed trace reveals the length of the encoded target (`request_equivalence`). These results concern possible outcomes. They exclude timing, probabilities, file contents, child behavior and signatures.

For a successful detached handoff, `detached_handoff` connects the signer read to the two ordered descriptor buffers. Under the file history assumption above, the first contains the 48-byte DER encoding of the seed decoded from the pre-open configuration. The second contains the 32-byte digest of both the prepared and locally constructed payloads. The derived account agrees with both authority checks and the native verifier’s selected account. The model trusts the configuration decoder and frozen signer handoff. It models the DER prefix by hand. The extractor checks the input order and command. The native verifier separately opens the configuration path, so the proof does not establish that it read the same file. OpenSSL pair verification occurs after this handoff.

## CLI credential scan

[ClientEcho](SoraSwap/ClientEcho.lean) proves which tokens the CLI selects. These are the configured nonempty private key, each supplied file token, the Basic password, the joined login and password, the Base64 encoding of that pair and its Basic header. The login alone is outside this set. The scanner also selects the trimmed configured key when it has a recognized Ed25519 shape. [InlineKey](SoraSwap/InlineKey.lean) extracts the seed token from each recognized input, including supplied tokens. It keeps the first 64 payload digits exactly as written, removes any `ed25519:` prefix and uses the seed tag `802620`. The original strings stay in the scan. This conservative rule includes mixed-case hex, zero seeds and mismatched public halves. `padded_signer` proves both selections and the exclusion of the recovered seed from accepted raw and decoded output. The helper expands each token to its original UTF-8 bytes, JSON escaping, URL quoting and Base64 form. It searches both the original stream and a copy with one layer of JSON escapes decoded. The helper reads at most 10,485,761 bytes and rejects anything over 10,485,760 bytes. Successful validation leaves the original output unchanged.

[SeedEcho](SoraSwap/SeedEcho.lean) applies the [signer parser](SoraSwap/SigningKeys.lean) to each selected token. A private multihash with tag `802620` and 64 hex digits also protects the underlying 32 bytes, even when the output omits the tag. `signing_seed` and `quoted_seed` exclude these bytes and the signer's private DER envelope in binary and standard Base64, including the unpadded seed. `normalize` and `Safe.hex` exclude any spelling of the seed with independently cased hex digits. The model uses the same DER envelope and Base64 encoder as the signing proofs. The additional embedded-seed check below extends these exclusions to larger Base64 messages.

`ClientEcho.passed_iff` characterizes the underlying token and standalone seed checks. Every staged read must succeed, the combined input must fit the limit and both searches must miss every nonempty covered variant. `curl_scan` also gives the raw exclusion for each individual file. The helper checks the staged file’s device and inode, ownership, link count, mode and size. A read error or a change in the sampled identity stops release.

The live `assert-output-clean` command also checks [every contiguous
fragment](#readers-that-start-inside-escapes) of its input. Starting or
stopping inside an escape can reveal a credential that a scan of the
whole input missed. Supply the matching client configuration and each separate
token file via `--secret-file`. A `private_key_file` reference alone does
not enroll its contents. The scan covers the bytes supplied to the helper.
Later redaction, formatting and combining unrelated outputs need separate checks.

### Signing seeds in larger Base64 fields

The CLI and public field checks also cover the complete 32-byte seed
inside a larger Base64 value. For example, encoding a whole record that
starts with a version byte changes the Base64 spelling of its seed.
The guard compares against the known seed of a recognized credential.
It does not look for unknown keys.

[SeedBlocks.embedded](SoraSwap/SeedBlocks.lean) proves that at least one
of three 30-byte slices of the seed occupies ten complete groups of
three bytes. Python uses their 40-character encodings to skip streams
that cannot contain the seed. A match triggers a second check.
[SeedFraming.embedded](SoraSwap/SeedFraming.lean) proves that one of the
following patterns must occur for **any** enclosing bytes, including
a seed at the very end of a padded value.

| Bytes preceding the seed modulo three | Leading choices | Trailing choices | Characters compared |
|---|---:|---:|---:|
| 0 | 1 | 4 | 43 |
| 1 | 4 | 1 | 43 |
| 2 | 16 | 16 | 44 |

Only the neighboring bits can vary in the edge characters. There are
264 patterns in total. The comparison covers all seed bits. The
[normalization proof](SoraSwap/SeedCompact.lean) includes standard and
URL-safe encodings, omitted trailing padding and inserted ASCII space,
tab, LF, vertical tab, form feed or CR. An arbitrary byte stream may
contain surrounding noise. A complete pattern anywhere in its normalized
bytes is enough to suppress output, even outside a syntactically valid
Base64 field. This conservative check can therefore reject an unrelated
string containing a protected pattern.

[SeedScreen.passed](SoraSwap/SeedScreen.lean) adds the check to
`ClientEcho.Projection.passed` using the same credential list, read
result and byte sequence. An accepted scan excludes every covered
enclosing message in literal bytes, a fresh one-layer JSON decode and
supported quoted values. The [cut proof](SoraSwap/SeedCut.lean) allows a
reader to stop inside an escape. An unfinished escape begins with a
backslash that survives normalization, and its length is below the
minimum match length.

[SeedFields](SoraSwap/SeedFields.lean) strengthens the public key role
check for original and replacement signers, treasury fields, converter
arguments, rendered metadata and the curl origin.
[SeedApproval.binding](SoraSwap/SeedApproval.lean) includes the console
network and optional endpoint. For curl, `SeedApproval.exactDispatch`
characterizes the checks through the prefix stage, including the sent
directive, captures, fanout, destination counts and ordered views.
`prefixes` proves equivalence with a fresh strengthened scan at **every**
byte prefix. [SeedDispatch.signers](SoraSwap/SeedDispatch.lean) carries
this exclusion to the delivered bytes for active and enrolled idle
signers under the existing history and enrollment conditions.

[FragmentFields.metadata](SoraSwap/FragmentFields.lean) strengthens the check
when the private key contains a recognized Ed25519 seed or pair. Both the
public field and its once-decoded bytes pass the fragment guard for the
normalized seed. This includes metadata that quotes escape sequences.
The `prior` theorem recovers the original public key role guarantees.
The `password` theorem also covers nonempty Basic passwords in supported
readings of fragments of either layer of a checked JSON field. Each scan
uses the same 10 MiB limit. [Field comparisons](../tests/test_signer_wire_fragments.py)
exercise both decisions on synthetic inputs.

[SeedReceipts.responses](C10SeedReceipts.lean) is a separate offline
rule for the C10 asset writer. It keeps the numeric operands, approval,
settlement, key and response from the same accepted receipt. Applying
the check at each possible starting offset protects each contiguous
response fragment, even if a reader starts partway through an escape.
The live CLI uses the fragment guard on its designated output views.
Payment history and credential enrollment remain separate audit inputs.

Run the [regression tests](../tests/test_seed_envelopes.py) with
`python3 -B -m unittest discover -s tests -p 'test_seed_envelopes.py'`.
They compare the Lean pattern set with independent bit offsets, cover
every edge choice and check changed or missing significant characters,
synthetic enrolled files and leaks spanning delivery jobs.
The Python source checker compares the reviewed scanner syntax and the
proof gate pins the Lean definitions and statements. Correspondence
relies on the Python and Lean byte operations and standard Base64
encoding. This rule does not cover arbitrary reordering, further layers
of encoding, partial seed disclosure, timing or physical key custody.

### Signing keys in requests, replies and logs

[SignerWire](SoraSwap/SignerWire.lean) uses the private token of the selected
binding. The guard has no secret to check when the binding or key is absent.
A successful signature supplies a parsed key, which rules out this bypass.
`enrolled` derives the scanned token from the trimmed inline value.
`protects` covers every prefix of an accepted field and each supported
reading of that prefix. It excludes the raw seed, private DER, mixed-case
hex, tagged and inline spellings, and Base64 messages containing the seed.
The last case includes all three byte alignments, the URL-safe alphabet,
missing padding and ASCII whitespace.

The console and trader use the same [HTTP proxy](../scripts/serve_contract_console.py).
Both browser servers repeat the check for [all configured profiles](#server-profiles).
They screen signing keys and [Basic credentials](#cli-credential-scan)
independently. A standalone caller can supply Basic authentication without a signer.
Loading a signer configuration still requires a keypair.

* Before forwarding, the proxy checks the URL with its query in literal,
  percent-decoded and form-decoded bytes, the `Accept` value and the
  serialized body. It checks the joined login and password for signing
  material. Basic authentication intentionally sends its header to the
  selected HTTPS origin.
* On success and HTTP error, it checks the response text and optional
  `Content-Type` separately. The text is encoded as UTF-8 after the reader
  replaces malformed input. These checks supplement the [response token
  checks](#console-response-filtering) for the specific request.
* Before returning a result, `build_proxy_result` checks the browser JSON
  spelling of the environment, mode, Torii URL, path, query and redacted
  request. This includes query keys that had no value to forward.

The [fragment check](#readers-that-start-inside-escapes) applies to each
protected field, with a 10 MiB limit per scan. For request bodies, reply
bodies and visible request echoes the proxy also checks the bytes
exposed by one pass of JSON escape decoding. This catches
escape sequences quoted by the outer JSON serializer. Even ordinary
public text can trigger suppression if it contains a short password.
[Request tests](../tests/test_basic_requests.py), [reply tests](../tests/test_basic_fragments.py)
and [signer tests](../tests/test_signer_wire.py) exercise these paths.

Canonical POSTs also check the bound payload immediately before signing.
`canonical` relates the exact immutable body to the authenticated request
and the bytes sent. For a detached call, `linked` connects the entry
payload, the payload after local intent verification and the assembled
submission to the same parsed signing key and both signature transcripts.
`disclosures` compares successful submissions with the same visible
parameters. Their outputs agree exactly when both released signatures
agree. Acceptance itself may depend on the key.

`incoming` covers the selected signer's response text and optional content type.
These per-field results assume faithful serialization, URL handling,
credential selection and signer observations. They do not cover combining
separate fields, arbitrary redecoding, unobserved inputs, browser storage,
server logs at Torii or timing.

[SignerAccess](SoraSwap/SignerAccess.lean) adds a check after the
[access-log redactor](#browser-access-logs). Both servers screen the
complete line, including the address, path and message, against **every**
configured binding, including idle and Basic-only profiles. A match,
encoding failure or oversized record suppresses the entire line.
`masked` and `history` lift the prior public-view equality through this
decision for a fixed registry. `withheld` proves that percent escapes
containing a complete binary seed suppress the line even when an invalid
escape comes just before it. Form decoding handles plus as space. This is
a per-record guarantee before stderr encoding. It assumes a complete
registry and allows ordinary public request information to remain visible.

### Server profiles

An operator might configure a signing account for one environment and
serve a read without authentication in another. Both browser servers
screen that read against the first account's credentials. Only the
selected binding supplies the authority, signing key and optional Basic
authentication for a request. A request-local copy carries immutable
tuples of other keys and login pairs for scanning. Keep these objects
private. The browser receives the explicit public signer snapshot.

[ProfileGuard](SoraSwap/ProfileGuard.lean) proves that the check covers
each member of the registry. Looking up a different environment, adding
a duplicate, or selecting no signer leaves the public field policy
unchanged for the same explicit authentication input. Adding a protected
profile can reject more requests. Each accepted field excludes the
specified key and credential spellings in every contiguous fragment
under the [supported readings](#readers-that-start-inside-escapes).
For JSON the same checks apply after one pass of escape decoding.
The private joined login and password go through the signing key checks.
An authorized Basic header intentionally carries that selected pair.
The proof assumes the operator permits that disclosure to the selected
HTTPS origin, including any values shared with another account.

[ProfileLogin](SoraSwap/ProfileLogin.lean) follows the
[console login checks](../scripts/check_profile_login.py). Registered
logins and passwords must be nonempty and exclude ASCII controls and
DEL. Only the password may contain a colon. For such pairs, equality
of joined UTF-8 bytes or of the reconstructed Basic header implies
equality of the original pair. This does not establish which endpoint
received a header. The audit has the private joined input and derives
the header. It assumes the client actually uses that header.
[Regression tests](../tests/test_profile_exposure.py) compare the Lean
checks to the console loader and the header to Python's Base64 encoder
using synthetic inputs.

[ProfileProxy](SoraSwap/ProfileProxy.lean) separates authorization from
screening. On an unbound route the modeled proxy has no Basic header.
[ProfileReply](SoraSwap/ProfileReply.lean) combines the login forms with
the current request's tokens, including its nonce and signature. It
preserves the checks on nested and duplicate JSON keys, MIME fields and
the values extracted for display. The final JSON writer separately
checks the exact encoded document, including catalogs, redacted queries,
signer metadata and local errors. It returns an empty 502 if the scan
fails. This can occur after submission, including when serialization
expands a reply beyond the scan limit. HTTP parser errors discard the
supplied message and detail and send no response body.

[ProfileEvents](SoraSwap/ProfileEvents.lean) proves that a single set of
stream windows suffices for all profiles. It covers accepted lines and
short writes, even when a protected sequence spans several reads. The
proof uses the actual order of the input, physical line boundaries and
write counts. The host's restart limit and other early stops may reject
additional lines. The credential policy and registry must stay fixed
over the stream.

[ProfileRecords](SoraSwap/ProfileRecords.lean) applies the fragment
checks to each formatted access record and the dynamic startup messages
printed after configuration. The literal, percent-decoded and form-decoded
views include the terminating newline. A match suppresses the whole record.
[Startup tests](../tests/test_profile_startup.py) cover both servers,
including refusal to start with stale deployment evidence. Suppressing
an issue description leaves the refusal in place.

[Route checks](../scripts/check_profile_routes.py) follow the resolved
binding through reads, batch views and bridge inspections. They complement
the [binding](../scripts/check_privacy.py), [authentication](../scripts/check_credential_route.py),
[reply](../scripts/check_response_tokens.py) and [stream](../scripts/check_event_stream.py)
checks. The [handler tests](../tests/test_profile_credentials.py) use
synthetic tokens and in-memory transports. [Lean comparisons](../tests/test_profile_lean.py)
exercise successful and rejected fields, including an idle user's seed.
These checks cover reviewed source shapes and examples. The proofs assume
faithful Python execution, codecs, registry contents and observations.
They exclude arbitrary unlisted data, reconstruction across unrelated
fields, static files, preconfiguration errors, timing, process memory and
storage. Standalone helper calls get only the credentials passed to them.
The [settlement audit](PRINCIPAL_LIMITS.md#server-profiles-and-settlements)
links this policy to operation receipts.

### Asset journals and the selected key

[SignerJournal](SoraSwap/SignerJournal.lean) checks the additional
credential predicates for each detached send in the supplied signing
history. `sameSend` proves equivalence to the guarded detached submission
for that exact send. `protectedSend` identifies the scanned seed with
the signing context and the tagged body with the serialized fields of the
attested submission. Other authentication events remain in the history.

[The bundle generator](../scripts/check_asset_access.py) instantiates
`screenedOperations` from `signedOperations`. For every mapped execution
with faithful tags, complete signing observations and a passing scan,
Lean reconciles the balances and locates each committed operation at its
exact position, including repeated operations. A loss beyond all
untagged outgoing payments requires a tagged debit. For tagged operations
the alternatives are an exposed signer in the observer model, a collision
between the observed body digests, or a matching screened send with its
original authority, payload, contract, entrypoint and both signing
transcripts. With the first two cases excluded, `rejected` proves that a
Base64 message disclosing the signing seed in a supported reading of a
tagged body forces the audit to fail.

This conclusion requires correct request attribution, address resolution
and a faithful ledger trace. A tag alone grants no permission to spend.
The bundle theorem quantifies over histories. It does not attest that a
live operator supplied a complete history or ran the audit. Untagged
transfers still count toward the balance equations.

#### Readers that start inside escapes

[FragmentGuard.fragments](SoraSwap/FragmentGuard.lean) proves that the
modeled guard accepts exactly when a fresh credential scan accepts every
contiguous byte range. For example, decoding `\\u0041` once leaves the
literal text `\u0041`. Starting at the second backslash yields `A`.
[EscapeRestarts](SoraSwap/EscapeRestarts.lean) reduces the possible starts
to the beginning and the byte after each backslash. The prefix check
covers every stop, including one inside a surrogate pair.

The live [scanner](../scripts/secure_client_config.py) uses this rule
when `protect_prefixes=True`. After checking the whole input, it can skip
the reverse pass if there is no backslash or no protected word fits.
[ReverseSweep](SoraSwap/ReverseSweep.lean) works right to left, reusing
results for later bytes. It keeps enough decoded bytes for a match
crossing the boundary, 44 compact Base64 bytes and possible matches
ending inside escapes. Separate continuations account for quoted
backslashes and paired surrogates.

The bundle generator also instantiates `fragmentOperations` from
[FragmentJournal.verified](SoraSwap/FragmentJournal.lean). It preserves
the balance and attribution results above when the initial payload,
verified payload, signed body and destination fields of each recorded
call pass the fragment guard. Given an intact key and no modeled digest collision,
`committed` ties a tagged operation at its exact journal position to the
request and excludes the covered signing material from supported readings
of any fragment of that body. Supplying a faithful history remains an
assumption.

[CheckedDebits.verified](SoraSwap/CheckedDebits.lean) offers a separate
per-account check for a chosen asset. It compares the network, method,
path, ordered query pairs, body, timestamp and nonce of a tagged request
against an actual send in the supplied history. A matching send must
pass all field checks. The theorem accounts for every committed positive
net debit with its exact journal position and original caller. No
assumption about collisions or prior key exposure is needed to exhibit
that send. Uniqueness and user consent require separate evidence.
An unrelated rejected event does not invalidate a match. The
`complete` theorem shows that under a successful full history audit,
an intact key and absence of the modeled collisions, the check passes
exactly when untagged outflow is zero.

The Lean kernel checks the proofs about the model. Source checks pin
[Python syntax](../scripts/check_client_echo.py) and [Lean definitions](../scripts/check_asset_continuity.py).
[Interval tests](../tests/test_signer_wire_intervals.py)
and [synthetic release tests](../tests/test_credential_fragments.py)
compare against fresh scans of all substrings of selected inputs.
Correspondence still assumes faithful byte operations, codecs, caching
and input selection. A fragment can reveal part of a secret without
containing a complete protected spelling. Timing, arbitrary transformations
and physical key custody remain outside the result.

To check the correspondence locally, run the following from the repository root.

```sh
(cd formal && lake build SoraSwap && lake env lean -DwarningAsError=true Audit.lean)
python3 -B scripts/check_asset_access.py
python3 -B scripts/check_asset_continuity.py
python3 -B -m unittest discover -s tests -p 'test_signer_wire*.py'
python3 -B -m unittest discover -s tests -p 'test_signer_events.py'
python3 -B -m unittest discover -s tests -p 'test_access_signers*.py'
```

### Enrolled keys across writers

[WalletScreen.guarded](C10WalletScreen.lean) applies the embedded seed
check to the same population and rows as the
[wallet authorization proof](CODE_C10.md#enrolling-wallets-from-a-writer-history).
It checks the joined receipt bytes, publication stream, frame stream,
combined stream and the concatenation specified by the caller. A join
can select the receipt bytes as well as channels. The global credential
policy and **each** row policy inspect each complete result. Existing
password, text and signer checks remain required.

For example, a profile listed only as idle in the last row can have a
seed split across the first two rows. The last row's policy still checks
the complete response. [WalletScreen.withheld](C10WalletScreen.lean)
proves refusal if a checked fragment exposes a Base64 message containing
that seed under a modeled reading. [WalletExamples.split](C10WalletExamples.lean)
uses a synthetic writer and arbitrary surrounding binary data and split point.
The theorem covers the chosen order, including repeated channels. Other
orders require their own check. The directory and seed checks stay
private. Only account selection from fixed indices and verification
keys is independent of changes to secret fields.

### Wallet statement observations

[WalletDisclosure.derived](C10WalletDisclosure.lean) reconstructs the
opening, ordered outgoing events, gross debit, gross credit and closing
amount for one native key and one
[interval](CODE_C10.md#charges-between-any-two-events). It uses the
layout, the ordered principal operations between the two positions,
the opening amount and the total auxiliary credits for that key.
The reconstruction takes no credentials or batch tags.

For two accepted statements, [independent](C10WalletDisclosure.lean)
proves equality of these observations when those inputs agree. The
batch boundaries and tags may differ. This property is conditional on
both executions passing the checks. It does not hide the amounts,
transactions or identities appearing in those operations, nor does it
cover rejection behavior, timing or information in other fields.

### Browser receipts and original sends

[WireList.verify](SoraSwap/WireList.lean) uses public verification keys,
hash functions, the chain discriminant, the network and the posted
request tags. [WireProjection](SoraSwap/WireProjection.lean) proves the
result is unchanged when the population's private seeds, JSON builders
or field readers change with those inputs fixed. The checker also ignores
the batch's operation list. The [linked execution proof](CODE_C10.md#signed-operations-and-browser-receipts)
supplies the relationship between signed requests and ledger effects.
Access to the verifier inputs can itself reveal transaction data.

[WireCheck](SoraSwap/WireCheck.lean) checks the signing network, request
route, body fields, the native authority, key and account headers,
timestamp, nonce and signatures on both signing messages.
[WireMatch](SoraSwap/WireMatch.lean) proves two accepted readings agree on
the identified fields. It makes no assumption that a valid HTTP signature
is unique. [WireTrace](C10WireTrace.lean) separately checks that the
exact capture including that signature occurs in a recorded browser send
under the tagged profile. Receipt order follows the posted batches.
The send log may include additional browser sends or use another order.

[WirePrivacy](C10WirePrivacy.lean) concatenates the body, network,
account, destination address, entrypoint, payload, account header,
public key header, HTTP signature, timestamp and nonce for each capture,
using UTF-8 for strings. It appends the specified sequence of wallet
outputs. [WireTaira.secured](C10WireTaira.lean) checks this stream in
receipt order and again in the order of **all** recorded browser sends.
The global policy and each row's policy cover whole streams, individual
fields and fragments crossing their boundaries. An enrolled seed inside
a longer message in a covered encoding prevents a successful check.

These guarantees depend on accurate records, the supplied credential
and sensitive text sets, enrolled profiles and the modeled encodings
and readings. The concatenations describe specified observations. They
omit HTTP framing, other transport metadata and arbitrary interleavings.
An accepted receipt can still reveal account and activity information.
The Lean checks alone do not enforce an output policy in a browser or
protect secrets in memory.

### Observations before payment

[AttemptGate.release](C10AttemptGate.lean) checks the full event log of
the supplied attempts. It refuses output if the log records any key or
password exposure or a used profile's verification key differs from the
one derived from its secret. [AttemptSecurity.hidden](C10AttemptSecurity.lean)
proves that after acceptance neither modeled observer can learn an item
containing a protected credential at any event cutoff. This result
depends on the observer rules and the accuracy of the event log.

[AttemptScreen.guarded](C10AttemptScreen.lean) needs only acceptance
by the offline gate. It covers the joined send and receipt streams and
the requested wallet outputs. It applies the global policy to active and
explicitly enrolled idle profiles. It also checks each row under that
row’s own population and policy. The [execution link for committed calls](CODE_C10.md#failed-attempts-and-retries)
lets [AttemptSecurity.interval](C10AttemptSecurity.lean) identify the
same population across rows, including profiles idle only in a row.

[AttemptNoPayment](C10AttemptNoPayment.lean) proves that even without
the execution link, acceptance requires an empty receipt list exactly
when there are no posted batches. In this case the ledger stays at its
opening state and the operation journal is empty. Keeping only the
observations preserves the gate result. The disclosure checks still cover
all browser sends. For any range of steps, a global active or enrolled
idle profile’s seed revealed in a covered reading and encoding of the
send or receipt bytes prevents release.

The [denied call fixture](C10AttemptFixture.lean) rejects an extra receipt
or a recorded key or password exposure. The [browser send fixture](C10AttemptSend.lean)
chooses the public method name as a synthetic password. The denied call
passes both receipt checks with empty lists. The send audit detects
the password in the method field and the gate refuses output.

These offline checks assume the supplied events include actual exposures.
They cannot detect an unrecorded copy of a secret or establish how a
device stores or erases keys.

### Output across histories

The [serial payment check](CODE_C10.md#payments-across-histories) keeps
the ledger and used transaction list private. Each new list entry is a
44-character public key encoding and the 32-byte marked signing digest.
[TransactionReceipt](SoraSwap/TransactionReceipt.lean) proves these
sizes given a well-sized opening list. [TransactionBatch.independent](SoraSwap/TransactionBatch.lean)
shows that changing private seeds, JSON builders and field readers with
the same public verification inputs cannot change the reservation decision.
The list still reveals activity, links repeated keys and allows comparison
with known payloads. Protect its confidentiality and integrity.

[SerialRelease.exactOutput](C10SerialRelease.lean) proves that the released
bytes are exactly the ordered concatenation of the individual wallet
outputs. The verifier computes them privately, collects all event logs,
idle profiles, sensitive texts, packets and row policies, and checks the
combined input before returning any bytes. The caller specifies the
order for observing the combined wallet and packet channels. The byte
policy checks the joined browser sends and joined receipts separately.

[SerialSecurity.password](C10SerialSecurity.lean) proves that a nonempty
password split across any boundary between two wallet outputs prevents
release. [The fragment example](C10SerialFragments.lean) shows why both
checks matter. The two one-byte fragments pass separately. In order
they spell the synthetic password and fail the credential screen.
Reversing the order passes both component screens.

The global policy covers all used and explicitly enrolled idle profiles,
including a signer active only in a different part of the run. With
consecutive linked evidence, this protection extends to profiles idle
only in a row. Symbolic observer protection applies at each event cutoff.
The byte checks cover the modeled readings, encodings and concatenations.
Separately published runs sharing a checkpoint inherit the replay check.
Detecting a secret split between runs requires screening the joined bytes
before publication. Already disclosed bytes cannot be recalled.

### Private block evidence

[CarrierGate](C10CarrierGate.lean) adds a private height and a lookup
from external transaction IDs to their original block heights. The
[ID recovered from a signed call](SoraSwap/CarrierIdentity.lean) is a
marked 32-byte hash. Matching IDs can link observations of a transaction.
An ID does not hide its public payload. Keep the source list, payloads,
captures, signer timeline and both checkpoint records private. The
proof assumes trusted storage and authenticated input classification.

[CarrierDisclosure.visible](C10CarrierDisclosure.lean) proves that an
installation can return bytes only at the final delivery phase from
the current checkpoint. Its output is exactly the concatenated wallet
rows. With the same pages, two successful checks return equal bytes
even if the private block evidence differs. This statement allows an
observer to distinguish success from refusal. A stale result, an abort
before publication or a lost acknowledgment returns no wallet bytes.

The joined browser and receipt screens and symbolic observer checks
apply to every delivered result. With consecutive native evidence,
the protection for each in-scope user's seed also applies to every
slice of those bytes. A covered seed disclosure prevents installation.
This covers the readings and channels in the existing disclosure policy.
It gives no guarantee about timing, process memory, unobserved clients,
device compromise, or secrets split across separately released blocks.

### Checking several blocks before release

If two consecutive blocks yield `A` and `B` and the configured password
is `AB`, checking each fragment separately can miss the disclosure.
[The fragment example](C10SerialFragments.lean) evaluates those byte
checks with synthetic credentials. A shared replay index by itself
does nothing to protect this boundary.

[CarrierArchive.release](C10CarrierArchive.lean) computes every block
privately and checks all the pages together before returning any bytes.
The caller supplies one policy and the full observation order for this
release. The proof equates the combined payment journal with the journal
obtained by advancing each block. For each block the exact output is
located between the concatenated outputs of its predecessors and
successors. [A two-block example](C10CarrierArchiveFixture.lean) passes
with two omitted attempts and refuses a repeated parent.

[CarrierArchiveScreen](C10CarrierArchiveScreen.lean) rules out release
when a nonempty password straddles any block boundary. It also rules out
a split disclosure of an active or enrolled user's seed through the
specified readings and encodings. The fragments may span several blocks
on either side. [CarrierMarks](C10CarrierMarks.lean) connects every
included capture to an earlier browser send in the combined history,
including failed attempts. Every checked field of that capture therefore
receives the combined screen, even for a user active only in another
block. These guarantees require withholding the individual outputs
until the entire check succeeds. They do not cover earlier independent
releases or an observation order omitted from the check.

### Curl authentication and capture

[CurlCredentials](SoraSwap/CurlCredentials.lean) starts with the decoded
TOML value. `anonymous` and `table_iff` characterize both accepted cases.
An absent Basic table selects anonymous access. A present table must have
exactly `web_login` and `password`, both nonempty strings without ASCII
control characters or DEL. A colon is permitted only in the password.
The configured scheme must be HTTPS for Basic access.

`protected_line` shows that a validated Basic table produces a nonempty
curl directive even without a public environment label. `prelaunch`
proves that the approved, staged options contain one target, parsed as
HTTPS without userinfo, with the same rendered authority as the client
origin. The proof holds before curl runs, regardless of its later exit
status. Both origin calculations bracket IPv6 hosts and omit the default
port. The client strips trailing host dots while the request keeps them.
Equality concerns those rendered strings. The proof assumes faithful TOML
and URL parsing, including lowercase scheme and hostname, and the stated
shell and curl option semantics. DNS, TLS and actual network delivery are
outside this check.

[CurlBinding](SoraSwap/CurlBinding.lean) links the first config inspection to the later output check. The protected curl path saves the authorization directive. A separate pipe carries that exact line and a newline to the scanner on file descriptor 3. Anonymous requests use a lone newline. The scanner recomputes the directive from the same parsed config that supplies the tokens. It reads one byte past the expected length and requires an exact match before the shell releases stdout, stderr or output files, even on a nonzero curl exit. A failed read or changed directive suppresses release.

`checked_descriptor` proves that the bounded read detects any additional bytes. `published_checked` derives equality of the inspected and scanned Basic credentials, including absence. The proof uses UTF-8 recovery, Base64 decoding and the validated ban on colons in logins. Passwords may contain colons. `basic_checked` excludes the original password, joined credentials, Base64 payload and Basic header value from accepted raw, decoded, per-file and supported quoted output. This assumes faithful delivery of the saved directive, a blocking pipe, a trusted wrapper and an accurate capture of each staged file. It establishes equality only for Basic authentication. The private key and any other token inputs still come from the scan's own snapshot.

[OutputEscapes](SoraSwap/OutputEscapes.lean) models the additional search on arbitrary binary output. `quoted_scan` excludes a covered token anywhere in a quoted field made of literal bytes, short escapes, Unicode escapes for individual scalars and valid surrogate pairs. The opening quote can follow an unmatched backslash. The aggregate search catches fields and escapes spanning reads. Checking each file separately also catches a leading escape that the previous file’s final backslash would change. `single_scalar` and `pair_scalar` verify the code point passed to UTF-8 encoding. `decode_size` shows that even truncated and malformed escapes cannot increase the byte count.

[CurlPlan](SoraSwap/CurlPlan.lean) parses protected arguments in order. An option value cannot count as the required URL. `protected_request` proves that one target matches the configured origin, that all other options belong to the reviewed set, and that ordinary file destinations become the capture paths in order. The client receives a fixed prefix disabling default configuration and globbing, followed by approved options and one URL after the option terminator. The wrapper locally disables xtrace and automatic export, and explicitly keeps both the inspection result and directive unexported. `children` proves that fixed public inputs, descriptor paths and Basic presence give the same modeled argument list and child environment when credentials change. The two pipe payloads remain private. The independent [argument tests](../tests/test_curl_plan.py) compare zsh decisions and emitted arguments to the Lean parser using a local recorder. This assumes faithful origin parsing, option semantics, descriptor routing, process environment and transport. Requests without a config and unprotected local requests are outside this model.

[CurlRelease](SoraSwap/CurlRelease.lean) models the capture checks in `release-curl-output`. It requires the original directive, all complete reads within 10 MiB, a successful aggregate scan in stdout, stderr, headers and body order, and a separate scan of each part. A successful curl must also pass the fanout check on the captured headers. A failed curl still requires the credential checks. The `published` theorem ties every authorized output to these exact captures. It excludes covered tokens and signing seed forms from each raw, decoded and supported quoted reading. The release order is the requested output bodies, stdout and stderr. Headers only participate in validation.

The `delivered` theorem combines the inspected credentials, target, staged files and ordered release. It assumes the capture reads the named files and observes their bytes at that time. The helper writes the same immutable bytes it checked. It never reopens a stage for delivery. A rejected capture yields no response payload. Output writes can still fail after a previous destination has received data. This does not establish atomic file delivery, safety of arbitrary later concatenations or protection against malicious host processes.

[CurlDelivery](SoraSwap/CurlDelivery.lean) follows those bytes through the
writer. Each entry records a file truncation attempt or a stream write and
the chunks actually emitted. `no_config` requires a regular file owned by
the effective user, one link and a device or inode different from the
sampled client configuration before any truncation attempt. A failed open
or check stops delivery before that attempt. `execution` and `successful`
show that successful writes reproduce the authorized bodies in order,
then stdout and stderr. A failure can leave earlier destinations complete
and the current one partially written. Even a failed close prevents later
writes.

`protected_output`, `protected_password` and `protected_signer` extend the
scanner exclusions to bytes already emitted at an individual destination,
including a prefix ending on a short write. They cover literal bytes and
supported quoted values, including values split across writes. The writer
proof alone stops there. The dispatcher below also handles a fresh decode
of a prefix ending inside an escape.
`same_observations` fixes the release bit, captured output bytes and
delivery choices. Changing credentials or headers then preserves the
complete attempted writes and write status. For an observer of names,
sampled file identities, chunk lengths and write status, `lengths_suffice`
only needs the release bit and authorized payload lengths with the same
delivery choices.

The [source check](../scripts/check_curl_delivery.py) pins the reviewed
Python writers and Lean projections. [Synthetic tests](../tests/test_curl_delivery.py)
compare Python and Lean write traces using simulated descriptors. The
proof trusts the sampled metadata and descriptor binding, stable effective
user and the OS rule that a successful write consumes its reported prefix.
It does not establish permissions on preexisting destinations, later file
contents, distinct underlying objects for different descriptors, timing
or secrecy of the release decision itself.

### Joining writes for one observer

[CurlJoined](SoraSwap/CurlJoined.lean) groups the bytes actually written
during one protected invocation. An observer may record stdout followed
by stderr, or all writes to one consecutive block of requested file
destinations. This includes recording every body and recording repeated
writes to one filename when its occurrences are consecutive. The observer
keeps the writer's order, with no interleaved data from elsewhere.

`prefix_of_trace` shows that even after a partial write or failed close,
the observer received a prefix of the selected jobs. `cumulative` proves
that this sequence is a contiguous part of the aggregate scan. The
exclusions cover literal substrings and supported quoted values across
both write and destination boundaries. `protected_password` covers the
password from the validated Basic request. With the history, account and
extra enrollment checks, `checked` covers the enrolled text, signing seeds
and key spellings of the active and enrolled idle signers.

[CurlDispatch](SoraSwap/CurlDispatch.lean) adds a second check before
the first destination is opened. It checks each output, all response bodies
followed by stdout and stderr without headers, stdout followed by stderr,
and the bodies for each requested filename in request order. The proofs
`delivery_order`, `streams` and `requested` identify the exact concatenations.
The same checks apply on curl failure.

[FragmentDispatch.exactDispatch](SoraSwap/FragmentDispatch.lean) combines
the directive, capture and fanout checks with the [fragment guard](#readers-that-start-inside-escapes)
on each output and each of these ordered combinations. This covers
nonconsecutive writes to the same requested filename. `rejected` gives
an empty delivery trace on refusal. `emitted` protects every contiguous
fragment of an observed output or selected group, including after a short
write. Headers participate in the capture checks and stay out of delivery.

A short write can change what a reader decodes. For example, in the bytes
`\u0061\n` the final escape becomes a newline. A reader stopping one byte
earlier sees `a` followed by a literal backslash. [OutputCuts](SoraSwap/OutputCuts.lean)
proves that this difference can arise only inside a recognized escape.
The longest such escape is a pair of Unicode surrogate escapes. Any
incomplete portion is at most 11 bytes long. The Python scanner tests
whether a suffix of the preceding decoded bytes and a proper prefix of
the escape together form a protected word. It checks these splits for
UTF-8 text and raw seeds. Hex and Base64 spellings have no backslashes.

[CurlPrefixes.guard_iff](SoraSwap/CurlPrefixes.lean) proves that the ordinary
scan with these extra checks passes exactly when a fresh ordinary scan
passes at every byte prefix, including the full output. This avoids
decoding a whole response once for every possible cut. In the dispatcher,
`prefix_scan` applies this result to what the writer actually emitted.
`checked_prefix` excludes the covered credentials, enrolled text and signer
spellings from fragments of the literal prefix, its single decode and
supported quoted values. [Synthetic tests](../tests/test_curl_prefixes.py)
compare Lean, the Python scan and a scan of each prefix, including a raw
seed, malformed escapes and every cut inside a surrogate pair. They also
check rejection before the first write.

The [capture examples](SoraSwap/CurlJoinedExamples.lean) illustrate why
both orders matter. The [dispatch examples](SoraSwap/CurlDispatchExamples.lean)
and [offline comparisons](../tests/test_curl_joined.py) show that bytes
matching a synthetic password across separated writes to a repeated name
or across a body and stdout now suppress the entire delivery. Harmless
repeated writes still pass. The `checked` theorem applies the enrolled text
and signer exclusions to these observers, even if a later write fails.

[CurlTranscript](SoraSwap/CurlTranscript.lean) models the return codes of
`release_curl_output`. Status 1 suppresses output, 3 means the first
scan passed but fanout was incomplete on a successful curl invocation,
4 records a failed write or destination operation and 0 records successful
delivery. The fanout check precedes the dispatcher. `readback` covers
the prefixes written even if the final status is 4. The status
reveals whether publication was allowed. Holding that three-way decision,
the approved bytes and writer choices fixed makes the full observations
identical. For an observer who sees only status, paths, file stamps and
chunk lengths, the approved lengths suffice. These statements compose
over finite sequences in which each next call depends on previous
observations. They assume equal public choices for equal histories and
make no secrecy claim about a change in the decision.

These observers record actual writes during one invocation. The proof
assumes exact filename equality, stable destinations and faithful scanner
inputs. It does not cover combining differently spelled aliases for one
file, arbitrary subsets of paths, reordered writes, cross-invocation
concatenations or contents after truncation.

The scan can conservatively suppress literal escape sequences outside JSON. It leaves unpaired surrogate escapes intact. Recursive decoding, arbitrary transformations and later rendering remain outside the guarantee. [The checker](../scripts/check_client_echo.py) compares the Python and shell routines and Lean definitions with reviewed projections. [Synthetic tests](../tests/test_client_echo.py) compare both decoders and exercise mixed spellings, binary prefixes and read failures. Correspondence still assumes standard Python byte matching and codecs, faithful zsh descriptor passing, encodable credentials, complete reads on success and writers that deliver only the supplied bytes. The tests include changes to every stage after validation, short writes and failures at each read.

## SoraCloud binding token

[PublisherToken](SoraSwap/PublisherToken.lean) follows the optional API token from the [publisher](../scripts/publish_trader_api_bundle.sh) to the file-backed `iroha soracloud service config-set` route in the matching Iroha checkout. The production wrapper computes its script path inside zsh. The publisher receives the variable, disables tracing and automatic export, clears inherited export attributes and removes the source variable before launching any helpers. Token presence and staging success are observable. The child receives `--api-token-file` and a generated path. An empty token omits this option. A failed writer or an empty path stops a requested handoff.

`inherited`, `scrub` and `child_noninterference` compare child argument lists and inherited environments for fixed public inputs and paths. `handoff` composes private file publication, short writes, the CLI header parser and eligibility for cleanup. The staged contents are one nonempty visible ASCII value followed by one LF, with a total limit of 65,536 bytes. `header_iff` proves the exact acceptance condition and recovered bytes. `no_header_injection` excludes CR, LF and NUL even on arbitrary accepted file contents. Read failure or conflicting options cannot select the unauthenticated path.

The Rust helper borrows bytes from `iroha_fs::read_private`. On the file route a failed submission reports one fixed message. If a dispatched transaction has no confirmed outcome, the message also gives its hash, because that transaction may still commit. The helper then replaces any copy of the token left in the error text. The model does not cover this Rust error text. The configured draft request uses the token for `x-api-token` with redirects and retries disabled. The later transaction submission receives no token argument. `checked_reply` proves the shell scan excludes the same value from captured stdout, a separating LF and stderr together, both before and after one escape decoding. The proof ends before subsequent redaction and rendering.

[The projection checker](../scripts/check_publisher_token.py) pins the reviewed zsh, Rust and Lean fragments. The [shell tests](../tests/test_publisher_token.py) use temporary credentials and a stand-in executable. The [model tests](../tests/test_publisher_projection.py) check all 256 byte values and mutations of the selected snippets. Run `make verify-lean` for these checks and `cargo test --locked -p iroha_cli_lib --lib soracloud::tests::config_set` in Iroha for the offline Rust tests.

This assumes trusted startup files, shell builtins and executables, stable private file identity and contents, faithful reads, no copies in other public inputs, and a correctly configured endpoint. The entry environment of the publisher itself, HTTP library buffers, transport confidentiality, physical erasure and cleanup after a crash remain outside the guarantee.

## CLI disclosures and private files

[ClientOutput.lean](SoraSwap/ClientOutput.lean) and [check_client_output.py](../scripts/check_client_output.py) classify twelve client CLI paths, counting the three inspection formats and both treasury branches separately. The separate response release command is covered by CurlRelease above. With public values, allocated paths and intentional disclosures fixed, changing the configured key, override key or raw input cannot affect modeled standard output. The curl mode releases a Basic header and auth-toml releases login and password when auth is configured. Those outputs are secret.

The private-key-file and materialize paths and treasury creation intentionally write keys into files. The write-secret path accepts arbitrary bytes. The writer checks the descriptor and published path before each write and after `fsync`. The `checked_path` theorem establishes that the sampled path names the opened device and inode, is a regular file owned by the effective user with mode 0600 and one link, and has the expected size.

The `exact_writes` theorem assumes each successful OS write consumes the reported positive prefix of the supplied bytes. For any sequence of short writes completing the loop, the emitted chunks concatenate to the original bytes. At each pre-write check the sampled size equals the number of bytes already emitted and the path satisfies the same privacy conditions. [Offline tests](../tests/test_secure_client_config.py) cover mode changes, an extra link, a short write followed by a permission change, valid retries and truncation at sync. These are sampled checks. Changes between a check and an OS write, after the path is returned or across a later rename remain outside the proof. Error output, exit status, metadata side channels and copies already present in public fields are also outside the claim.

### Key files throughout staging and cleanup

[FileCustody](SoraSwap/FileCustody.lean) models a single regular file from
fresh allocation. The new object has no previous handles and the writer
has the only descriptor. The model starts at mode `0600`. This assumes
the creation mechanism prevents other users from acquiring handles
before the initial permission check. An open requires a link and a data
permission in the applicable owner, group or other class. For a
conservative check the model grants both read and write capability when
either data permission suffices. The proof considers both group choices.

`every_cut` proves that another unprivileged user cannot obtain a data
handle, read a byte or append any bytes at any point in a protected
history. Arbitrary link count changes, foreign attempts to change mode,
and foreign descriptor operations are included. `disclosure` gives the
necessary exception in this model. An observed foreign read from a
private initial state requires an earlier owner action that opened group
or other data permissions, or copied a descriptor across user identities.
One descriptor slot identifies a live handle within the modeled user’s
scope. Distinct simultaneous handles need distinct slot identities.

[PrivateStage](SoraSwap/PrivateStage.lean) projects the CLI writer’s
completed actions out of this interleaving. With matching write checks
and a successful close, the file content is exactly the emitted bytes.
The writer leaves no open descriptor in the modeled file. Other users’
attempts cannot change this conclusion. A failure during the loop can
leave a prefix, including the entire input if the final sync or check
failed. Whether the file still has a name is a separate question.

[PrivateSamples](SoraSwap/PrivateSamples.lean) provides an optional
executable Lean check on a private, in-memory witness. It starts
after successful creation and permission setup. Its initial stamp must
describe an empty regular file owned by the writer with mode `0600` and
one link. This is a stronger input check than the implementation's
initial `fstat`. The checker replays publication by link and unlink,
then the actions before, between and after the descriptor and path
samples for every write and the final sync. `exact` proves acceptance
if and only if the record satisfies `Verified`. At both sample points
the open writer has one link and the bytes from all preceding writes.
The other user's attempts can still occur in any of the gaps.

[Examples](SoraSwap/PrivateSampleExamples.lean) replay the two-write
export. An extra link at either sample contradicts the reported count
even if the count returns to one before close. After the last path
sample a link can disappear or a second link can appear. If that last
gap is empty the file closes with exactly one link. The proof assumes
truthful object identities, timestamps, complete actions and OS results.
It does not capture system calls. Its input includes private material
and must stay out of logs and public evidence.

[StagePrivacy](SoraSwap/StagePrivacy.lean) constructs a second admissible
sequence of writes for an equal-length replacement. It preserves the
descriptor and path samples, short-write sizes, foreign attempts and
observable replies. For a completed export the final length is public.
The same modeled view is possible for another literal exactly when the
encoded lengths agree. Canonical Ed25519 key exports with their final LF
are all 71 bytes. This comparison fixes allocation and OS choices. It
covers the staging observations, including interrupted writes. It says
nothing about unrelated public data, timings or how a host chooses its
schedule.

[PrivateCleanup](SoraSwap/PrivateCleanup.lean) covers the two cleanup
orders. A published file can be reopened for removal after its writer
closes. On a write failure the CLI tries removal while the writer is
still open. With one remaining link and a successful unlink and close,
the object has no handles or links. Later operations in the model cannot
reach it. If removal is refused, a closed owner-only file can remain.
Unlink does not erase the modeled bytes. The removal result assumes
that the sampled identity refers to this object through unlink. The
[examples](SoraSwap/CleanupExamples.lean) include both outcomes and a
case where relaxing mode on the empty file lets a handle outlive the
restored mode and the final unlink.

[CleanupPrivacy](SoraSwap/CleanupPrivacy.lean) includes the failure
handler's separate open and close, followed by the writer close. Under
the one-link assumption and distinct descriptors, a replacement can
produce the same view exactly when the cleanup outcome agrees and
the replacement is long enough to supply the bytes already written.
The proof constructs a matching history with the same samples and
foreign actions. It allows any stopping point, including a failure
after the last byte. Cleanup success is an input. The checks assume
faithful samples of the tracked object. The failure comparison
takes the partial writes and their samples as inputs. The separate
`PrivateSamples` replay checks sample positions on completed exports.

The [source guard](../scripts/check_client_output.py) compares the
writer, its error expressions, cleanup order, final close and selected
direct Python bindings. [Drift tests](../tests/test_privacy.py) change
those operations. [Filesystem tests](../tests/test_secure_client_config.py)
exercise partial writes, failed sync and refused cleanup with synthetic
bytes. These checks assume trusted Python and OS operations. Privileged
access, ACL grants outside the mode checks, same-user processes,
unrecorded transfers, inode reuse, memory and block erasure, backups,
and failed closes are outside the guarantee.

### Manifest signing and fee limits

The [trader API publisher](../scripts/publish_trader_api_bundle.sh) exports
a key, submits a pin registration and checks both captured streams before
waiting for visibility. **Scan and cleanup failures can stop the wait
after a POST has already been attempted.** These checks cannot undo a
request. An accepted quote can set new fee limits. A publisher that
requires its own maximum would need a separate check before signing.

The [publisher cleanup proofs](PUBLISHER_CLEANUP.md) cover failed reads,
repeated file checks, cleanup after an early abort and the final report.
The model distinguishes an acknowledged absence from a confirmed unlink
and checks diagnostics even when the command fails.

#### Which key gets used

[ManifestArgs](SoraSwap/ManifestArgs.lean) proves that parsing the nine
quoted flags at the first equals sign recovers their exact values,
including spaces and additional equals signs. The key option names a
file. The wrapper requires a nonempty absolute path that agrees with
canonical resolution. The scanner gets exactly that path once. This
uses faithful zsh argument boundaries, string conversion and path
resolution. Paths and other flags are public inputs. They must not
contain independent copies of secrets.

[ManifestCustody](SoraSwap/ManifestCustody.lean) follows publication, a
complete owner read by SoraFS, a second one by the scanner, and cleanup.
With the same one-link object throughout the visits, both reads return
the staged bytes, even if the descriptor number is reused. The proof
excludes access by another unprivileged user at every cut. The same
modeled file observations are possible for another equal-length field,
holding the schedule and cleanup outcome fixed. A successful unlink and
close leave no links or handles. A refused unlink can leave a private
file. A missing path can also yield shell success. Confirming unlink
requires independent OS evidence. The [file assumptions](#key-files-throughout-staging-and-cleanup)
apply throughout. In particular, Rust uses a pathname read and supplies
no independent proof that this is the inode observed earlier.

[ManifestKey](SoraSwap/ManifestKey.lean) models UTF-8, Rust whitespace
trimming and the Ed25519 branch of the Iroha string parser. It proves
the exact accepted spellings, including the optional algorithm prefix
and a consistent public half. For a field the browser can parse, the
publisher accepts exactly when the seed is nonzero and the Rust-trimmed
field is the canonical spelling. Both then select the same seed. The
extra LF written by the exporter does not affect this decision. Python
also strips U+001C through U+001F. The browser's mixed-case syntax does
not imply acceptance by the publisher.

[ManifestScan](SoraSwap/ManifestScan.lean) proves that whenever both
file readers succeed, the scanner selects the actual signing seed. This
also covers a marked key or a seed with an attached public half. The
argument needs no agreement with the account in the later configuration
read. A passing scan protects the concatenation of captured stdout, LF
and captured stderr. [ManifestReceipt](SoraSwap/ManifestReceipt.lean)
uses the [fragment check](SoraSwap/FragmentGuard.lean) enabled by
`protect_prefixes=True`. Every contiguous part of that stream excludes
the modeled seed spellings in raw bytes, after escape decoding and
inside supported quoted values. This includes the checked Base64
frames. The result concerns those pre-redaction bytes.
It makes no claim about other files, the contents of memory, or a fresh
concatenation of independently transformed streams.

#### What the publisher signs

[ManifestSigning](SoraSwap/ManifestSigning.lean) follows the publisher's
single registration with no alias or successor. The draft binds the
network, authority, encoded manifest and remaining builder fields. A
successful draft signature requires the derived public key to bind the
single-key authority. The quote request names that witness and carries
the draft payload. The same seed signs the canonical network-bound HTTP
message and the transaction with the approved fee intent. Request
message equality fixes the network, POST path, timestamp, nonce and
body digest. This comparison assumes clean parsed paths and leaves the
body hash uninterpreted. HTTPS or explicit loopback HTTP is required
for the quote. The URL origin is outside the signed request message.

[ManifestFees](SoraSwap/ManifestFees.lean) proves exactly what the draft
validator accepts for this authority-paid request. The quote must keep
the same account as debit source, omit sponsorship, revision, capacities
and a gas bound, and include a nonzero next height. The component list
must equal the signed limits in kind, asset, maximum and order. Each
kind occurs at most once. Maxima are positive and an empty list is
permitted. For charges within these maxima, the sum per asset is bounded
by its quoted total, including two components paid in one asset.
`arbitrary_limit` proves that the empty draft imposes no independent
ceiling. This is a structural check. It assumes faithful IDs and exact
quantities in a common unit per asset, and does not prove quote freshness,
network pricing, actual debits or enforcement by a node.

The [execution fee proofs](TRANSACTION_FEES.md) connect the signed
limits and diagnostic exclusions to the projected successful fee
trace. Registration also transfers a storage payment to the configured
treasury. The two signed limits do not cap that payment.

For a [rejected transaction](REJECTION_FEES.md), the output can include
the original reason or the error from the fee attempt. A full row
exposes that message. [RejectionPrivacy](SoraSwap/RejectionPrivacy.lean)
proves equality of the modeled reports when both full rows exceed
budget, the fallback lengths match and only the messages and full
length change. Receipt contents, source, controller and execution
observations stay fixed. This says nothing about private information
already present in those fields or in separate logs. The publisher’s
credential scan still applies only to its own captured output.

[Sponsored rejection outputs](SoraSwap/SponsorDisclosure.lean) are
independent of other programs’ balances and other beneficiaries’
individual counters when the selected vault, relevant counters,
diagnostics, ledger and authorization observations agree. Shared
program totals remain observable through their effect on acceptance.
The [proof guide](SPONSOR_FEES.md) lists what the receipt publishes
and why neither current signing path enables program billing.

[Vault observations](SoraSwap/SponsorVisibility.lean) include the
outcome, resulting program claim and both transfer endpoint balances.
With the [stated inputs](SPONSOR_VAULTS.md#observation-and-limits)
fixed, changing other balances, spending counters and unused allocation
usage leaves this projection unchanged.

[Queue verdicts](FEE_QUEUE.md#privacy-and-verification) are unchanged
by unrelated live holds when the requested resources, limits,
candidate membership and host insertion outcomes agree. A shared
window can still reveal demand through a refusal. The proof excludes
timing, detailed errors and access to the queue process.
The [interleaving proof](QUEUE_PUBLICATION.md#privacy-and-scope)
preserves the sequence of admission verdicts across changes in waits
and hidden publication steps under the same projected fee actions.

The [combined custody check](SoraSwap/QueueFunding.lean) also uses the
free balance of each requested authority slot. Given the same charge
map, limits, candidate membership and projected holds, the verdict
is unchanged if those free balances agree. Different programs can
contribute to the same total. A change to a shared balance may affect
the verdict. This proof concerns only the Boolean result.

For the [owner's fee statement](FEE_QUEUE.md#one-allowance-per-signed-transaction),
the sum of authorized limits is the same across two histories if the
direct IDs are permutations and each ID has the same limit for the
selected owner and asset. The signing witnesses, other users' limits
and sponsored rows may differ. This is a result about that one sum.
It does not hide the IDs or the individual limits in a public record.
The publisher's output guarantee still requires the successful scan
and applies to the specified output of each attempt.

The [fee comparison](../tests/test_manifest_fees.py) compiles the reviewed
Rust validator methods with small exact identifier and quantity types.
It compares their decisions with [Lean](ManifestFeeVectors.lean) for
45,030 cases. These cross 158 limit lists with every component list and
exercise the 127 nonempty combinations of seven changes to payer, gas,
height, account, debit source class, revision and capacities. Exactly
25 cases pass. They include the empty list, eight positive singletons
and sixteen ordered pairs. The harness exercises validation after
decoding and supplies synthetic data types for the host dependencies.

[ManifestReceipt](SoraSwap/ManifestReceipt.lean) connects this result to
[asset journal evidence](WRITER_RECEIPTS.md#file-evidence-for-a-journal-entry).
Given a matching export, the two read observations, registration attempt
and successful wait gate, the proof identifies the charged credential's
seed at all three signing calls. [ManifestArgs.confirmed](SoraSwap/ManifestArgs.lean)
supplies the same implication from the parsed invocation. Publishing
is optional. No assertion that a trader must be a publisher is required.
The model uses supplied signing, derivation, hashing and serialization
functions. It assumes authentic captured inputs, parsed URLs and
responses, and successful calls at the stated boundaries. It does not
certify installed binaries, transport, remote acceptance or finality.

[Examples](SoraSwap/ManifestCases.lean) include a two-write export,
descriptor reuse, two fees in XOR, altered quotes and a padded field
accepted by the signer but refused by the scanner. The
[source guard](../scripts/check_manifest_signing.py) checks reviewed
zsh, Python and Rust sections alongside the existing
[key parser guard](../scripts/check_signer_commitment.py).
[Offline shell tests](../tests/test_manifest_signing.py) replace SoraFS
and Torii with recorders. The [reader comparison](../scripts/check_manifest_key_vectors.py)
checks 56 fixed fields against [Lean](ManifestKeyVectors.lean) and the
Python helpers. Its optional Rust probe exercises the supplied Iroha
library on the same public fixtures. These comparisons detect drift in
the reviewed implementations. They do not establish full source or
machine-code equivalence.

### Signing and verification descriptors

[SigningCustody](SoraSwap/SigningCustody.lean) records the bytes and
origin of each temporary file in an explicit descriptor table.
The proof follows the anonymous signing inputs through acquisition,
the child’s selected descriptor list and cleanup. Interrupting staging
prevents child launch. When all acquired descriptors are distinct
and initially free, successful unwinding restores the entire table on
both paths. A verifier can reuse the same numbers. Each of its inputs
then refers to a newly staged public key, message or signature. This
distinguishes file origins even if payloads happen to be equal.

[Signing examples](SoraSwap/SigningCustodyExamples.lean) include a failure
after 24 of the 48 private DER bytes, reuse on retry and a completed
signing and verification pair. The argument assumes faithful staging
logs, a stable parent table, fresh allocation, the modeled child filter
and successful close operations. It does not constrain files a child
opens independently.

[KeyCustody](SoraSwap/KeyCustody.lean) links these two descriptor phases
to both signatures on a browser delivery. `wire` covers signed commits
with no transfer, including price publications. When the CLI exports
the matching key, the proof also ties the protected file to the selected
seed, canonical native parsing condition and a passing credential scan.
[Signed asset receipts](WRITER_RECEIPTS.md#file-evidence-for-a-journal-entry)
use the browser release at the corresponding event position.

## Signature release and failure messages

[SigningKeys.lean](SoraSwap/SigningKeys.lean) proves that the local signer accepts exactly the private prefix `802620` or the case-insensitive public prefix `ed0120` for the requested role, followed by 64 ASCII hex digits. The two roles are disjoint. Both uppercase and lowercase encodings round-trip to the same 32 bytes. The `decoded_release_iff` theorem ties the two decoded keys to the signing and verification inputs. [Offline tests](../tests/test_signing_keys.py) compare Lean with both Python call sites using synthetic strings and intercepted subprocesses.

[SigningResult.lean](SoraSwap/SigningResult.lean) models the results of the local signing and verification subprocesses. Its `released_iff` theorem requires successful signing, exactly 64 signature bytes and successful verification of those same bytes against the original message and configured public key.

[SignatureEncoding.lean](SoraSwap/SignatureEncoding.lean) proves round trips, injectivity and exact padding for standard Base64 on arbitrary bytes. Applying that codec to the key and subprocess proofs, `released_shape` guarantees 88 characters ending in exactly two `=` signs. The length and re-encoding checks reject alternate spellings. By `decoder_independent`, decoders that agree on canonical encodings of 64-byte signatures produce the same verification result even if they handle other inputs differently. [Offline tests](../tests/test_signature_encoding.py) compare Lean with Python and the actual signer helpers, including all 64 final sextet choices.

The combined proof assumes faithful Python regex and byte conversion primitives, correspondence of Python's Base64 encoder and canonical decoding with the Lean codec, accurate subprocess observations and a trusted verifier for cryptographic authenticity. Key ownership and selection of the correct configuration remain external.

The `sign_scrub`, `verify_scrub` and `failure_allowed` theorems limit public errors to fixed diagnostics for the two production signing contexts. Changing child error output, failure details or the contents of rejected signing output cannot change the modeled result. [The Python binding](../scripts/check_signing_result.py) and [tests](../tests/test_signing_result.py) include errors during credential staging and cleanup. This covers the public error message. Direct inspection of exception objects, timing, process memory and unrelated host exceptions remain outside the claim.

## Network and account headers

[RequestSigning.lean](SoraSwap/RequestSigning.lean) models the canonical `hash:` network literal, its 64 uppercase hex digits and its four-digit CRC16 checksum. The `network_iff` and `message_iff` theorems bind each accepted literal to a unique 32-byte network and the normalized request fields. Even when checksums collide, the signed message includes all 32 network bytes. Distinct bodies can still have the same digest.

The `build_iff` and `verified_headers` theorems link the five outgoing authentication fields to the actual inputs in the signing model. [AccountHeader](SoraSwap/AccountHeader.lean) computes the account commitment with BLAKE2b using 48 output bytes and personalization `iroha:acct:id:v1`. The account header is `0x` followed by the lowercase hex encoding of `04 01` and the digest, for 102 characters in total. The separate public-key header encodes the 32 verification-key bytes in Base64. The signature header encodes exactly the 64 bytes the signer returned and the verifier accepted for the same message. The HTTP builder separately rejects an all-zero signature under Iroha’s V1 rule, even if the verifier reports success. The `payloads` theorem proves the nonzero condition and the 44- and 88-character Base64 lengths for the public key and signature respectively.

By `identity_or_collision`, equal account headers for successful calls mean equal public-key headers or two distinct framed inputs with the same personalized digest. The converse also holds. The `identity_iff` corollary assumes the absence of a collision on those two inputs. Browser disclosure reconstructs the public key directly from its validated spelling, without inverting a hash.

[BrowserIdentity](SoraSwap/BrowserIdentity.lean) proves `RequestSigning.literal` for every successful modeled signer. The canonical account value meets the Iroha V1 client checks for the prefix, nonempty even-length lowercase hex payload, ASCII and byte bound. Its UTF-8 length is exactly 102 bytes. For successful browser submissions, `BrowserIdentity.delivered` derives the detached call premises from the preparation and signing gates. Given the modeled CLI conversion and native key lookup, the selected account resolves to that exact commitment. [The browser example](SoraSwap/BrowserExample.lean) exercises the theorem with a synthetic fee quote and signer.

[The checker](../scripts/check_request_signing.py) binds the conversion helpers to the existing signing and canonical request checks. [Offline tests](../tests/test_request_signing.py) compare synthetic messages, process inputs and header values with Python. The model starts after method, URL, timestamp and nonce validation and ends before transport. It assumes the normalized inputs, body digest, Python conversions and subprocess observations are faithful. The [I105 binding](#canonical-i105-authorities) further checks the JSON authority against the Ed25519 header and native verification result.

## Cleanup of staged credentials

[ClientCleanup.lean](SoraSwap/ClientCleanup.lean) models the removal of a staged file or a directory of staged files by [secure_client_config.py](../scripts/secure_client_config.py). The device and inode encoded at the end of each name must match the opened object. Files must be regular, mode `0600`, owned by the effective user and have one link. The directory must be mode `0700` and owned by the effective user. The `published_file` theorem connects the file check to the creation proof.

For directory cleanup, `preflight_failure` proves that a single invalid initial entry prevents every unlink. Each listed name is checked again before removal. The `unlink_authorized` and `first_recheck_failure` theorems cover ordered partial cleanup if a later check fails. The final directory removal requires every entry to pass and the directory's device, inode, owner, group, type and mode to agree with their initial values.

[The source checker](../scripts/check_client_cleanup.py) and [offline tests](../tests/test_client_cleanup.py) cover the reviewed guards and call order. The model assumes accurate filesystem samples, a stable effective user and a directory listing with unique names. It allows a system call to fail after an authorized prefix. A matching suffix alone does not establish who created the object. Inode reuse, replacement after a check and secure erasure remain outside the proof.

## Symbolic signature and key security

[Protocol.lean](SoraSwap/Protocol.lean) models one selected signing key and independent histories of HTTP requests and transaction signing attempts. Each entry records reaching the corresponding signing stage. Transaction entries also assume that successful local verification implies the extracted native checks. HTTP requests need no accompanying transaction. An observer can read the four projected dictionaries, use arbitrary public bytes, pair and split observations, retain messages, replay signatures and sign any message if the key becomes known. The `closure` and `secrecy` theorems prove that these rules never disclose a key or password. Signatures are ideal opaque values indexed by message. Public values are separate from secret values by construction. The observer starts without the key or password and cannot access private outputs such as the Basic-auth header sent to the trusted upstream.

[SignerIsolation](SoraSwap/SignerIsolation.lean) extends that model to observers who combine releases across signers. The observer can use an arbitrary set of exposed private keys to generate signatures, see an independent set of exposed passwords, combine messages, recover both components of a pair and read signed messages. The `key_iff` and `password_iff` results characterize exactly which secret atoms are obtainable. The `signature_iff` result proves that a signature is obtainable precisely when the key is exposed or that key signed the same message in its request or transaction history. The converse uses the actual two signature fields from the wire projection. The `independent` theorem fixes only the selected key’s exposure and history. Other signers and all password exposures can vary arbitrarily.

[SignerTimeline](SIGNER_TIMELINE.md) considers all prefixes of one ordered log of browser requests, detached releases and credential exposures. Under the same ideal signature model, a later disclosure cannot change the first event that made an earlier signature obtainable. The result requires a complete log with one identity per distinct credential. It allows replay and retains the alternative of a hash collision for a signed HTTP body.

[TimedHistory](TIMED_HISTORY.md) uses a separate event cutoff for each invocation in the asset journal. Under accurate tags and signature availability at that cutoff, a committed debit can only use an earlier release or exposure as its explanation. The same request may be retried. Failed attempts contribute no committed rows. The signer and the account debited by the contract can differ.

[SignerAudit](SIGNER_AUDIT.md) computes the routing and timing condition from a finite mixed history. Its single Boolean result reveals whether every tagged call met that condition. Optional per-key results disclose the number of tagged attempts and their verdicts. Unrelated events cannot change a key’s verdicts. This is a Lean model of an audit, with no logging or collection of production data.

[SpendAudit](SPEND_AUDIT.md) adds explicit request limits, excludes exposed credentials and requires every positive debit of the chosen account and asset to have a selected tag. Its replay omits signing secrets, password events and detached exchanges. The decision is unchanged for any two histories with the same retained inputs and policies. Request bodies, signatures, grant functions and ledger data remain sensitive.

[EffectAudit](EFFECT_AUDIT.md) uses the same restricted inputs to verify the exact sequence of principal instructions across all assets and accounts in a modeled history. It checks a separate permit per successful nonempty batch and rejects repeated use of the same signing message under the same credential.

[MultiSigner](MULTI_SIGNER.md) applies the spending theorem to each credential in a shared journal. A fixed directory binds each credential to an account and request resolver. Calls attributed to other credentials still change the balances used by later calls. Their outflows count toward the untagged allowance for the selected credential.

[JointBudget](JOINT_BUDGET.md) counts the successful charges of a set of distinct credentials once each. The excess test includes all credits, so later refunds cannot mask earlier debits. An exception identifies a selected credential and retains the signing and replay alternatives above.

[SignedBudget](SIGNED_BUDGET.md) aggregates successful outgoing transfers and burns by invocation. For a supplied limit function, excess loss requires reuse of a signing message, an oversized batch or an earlier key exposure, body collision or other signing route. Interpreting the request amount and enforcing replay protection remain external obligations.

The results above treat each index as a distinct credential. A reused key needs a single history across accounts and environments. The [shared observer](SIGNER_TIMELINE.md#profiles-sharing-a-signing-key) also covers profiles recorded under different indices. A release or exposure at one profile affects every profile with the same secret. Passwords retain their own indices.

Both models assume ideal signatures, separate key and password atoms, correctly attributed histories and no initial leaks beyond the modeled exposures. They cannot rule out guessing passwords, key extraction, misuse of an exposed password to solicit a new signature, or replay. An observer who knows the key can sign arbitrary messages outside the recorded history. The multi-user submission result retains the body digest collision alternative.

`separate_domains` proves that the canonical HTTP signing message always exceeds 32 bytes given a 32-byte network ID. `request_origin` binds a request signature to a recorded network and encoded target with a matching signer environment and outbound authority. `transaction_origin` proves that an observed signature on a 32-byte transaction digest must originate in a modeled transaction that reached the signing stage and passed the projected intent checks. The initial and final request accounts, bound signer account and account selected by native verification must agree. If the observed payload differs from the locally constructed payload, the two have the same digest. The theorem exposes this collision alternative explicitly. It allows replay and assumes the same digest function on both sides. It cannot establish Ed25519 unforgeability, digest collision resistance or absence of unrelated signing paths.

[CanonicalRequest.lean](SoraSwap/CanonicalRequest.lean) proves that equal signing messages bind the same 32-byte network, uppercased method, parsed path, sorted decoded query pairs including duplicates, body digest, millisecond timestamp and nonce. `observed_request` lifts this result to ideal signatures. Given faithful network decoding and JSON serialization of the checked authority, the observed network comes from the selected signer and its body contains that authority, unless the body differs on a digest collision. The proof assumes a path free of line feeds and a printable ASCII nonce. It trusts URL parsing, query decoding and sorting, and the SHA-256 implementation. Origin and fragment are unsigned. Distinct raw queries can normalize identically. The [source checker](../scripts/check_canonical_request.py) compares the target expression with Lean and checks the console handoff. The [offline tests](../tests/test_canonical_request.py) compare Python and Lean bytes and intercept the four signed console routes.

[BrowserSignatures](SoraSwap/BrowserSignatures.lean) composes the mutation gate with the multi-signer model. It gives the observer the signature of every attempted transaction that reaches the key, even on a later failure. For a message of length 32, the possible sources are key exposure, transactions outside the browser session, or a request reaching that signer. Varying disabled attempts and read traffic leaves these signatures unchanged when the target key exposure, other transaction history and enabled attempts are fixed. For a new signature with an unexposed key, `origin` ties one permitted attempt to the native account, network, code, arguments, endpoint selection and payload digest. Equal digests of distinct payloads remain a separate case.

The proof assumes faithful native verification on attempts reaching the key, ideal signatures and a complete history per secret including every route sharing it. It allows replays and pre-existing signatures. It does not turn a process flag into evidence of a user's intent.

## Pooled signing observations

[BrowserKnowledge](SoraSwap/BrowserKnowledge.lean) derives both signed messages for a successful estimated submission using the public fields and signatures from [BrowserDisclosure](SoraSwap/BrowserDisclosure.lean), the network bytes and the encoding and digest functions. Other signing routes supply the messages they signed. Transactions signed before an HTTP failure have their own list. All these inputs must cover the relevant signing history, including older releases.

The `pooled` theorem characterizes every term the observer can derive, including nested pairs from different users. The observer knows ordinary bytes, exposed credentials, signatures made with exposed keys and signatures for released messages. The `independent` theorem compares populations with the same relevant exposure flags and public signing records. Unrelated users' histories and exposures can change. The `mixed` example in [BrowserFunding](SoraSwap/BrowserFunding.lean) combines a different user's exposed key with the two released funding signatures. Neither the funding key nor an unexposed password can be derived, even when paired with those observations.

The generated `browserKnowledge` theorem connects this model to every mapped asset history. A tagged committed debit under an unexposed key requires a matching HTTP signing message. Transaction signatures alone cannot supply it. If no matching message exists for any relevant tagged debit, the account's principal loss is bounded by its untagged outgoing payments. A matching message can also be explained by a prior release or a digest collision. The theorem assumes faithful tags and routing. It treats secrets as separate symbolic values and allows the observer to know all ordinary byte strings. It gives no secrecy guarantee for a secret copied into an ordinary field or an implementation that reveals key material through its signatures.

## Linking the two signatures on a submitted call

[DetachedSigning.lean](SoraSwap/DetachedSigning.lean) follows one prepared call through local signing, assembly and HTTP authentication. The `prepare_iff` theorem requires canonical padded Base64 for a nonempty transaction payload of at most 16 MiB and the exact 32-byte signing message. Iroha sets the last low bit of the BLAKE2b digest to one. By `mark_iff`, equal marked digests can result from equal raw hashes or from a difference in just that bit. The [binary verifier handoff](CALL_PAYLOAD.md#before-signing) checks every byte independently. For a single successful exchange, `Protocol.Exchange.payload_eq` proves equality of the prepared and local transactions. The collision alternative in `transaction_origin` concerns an independently presented payload for an observed signature.

The `linked` theorem proves that both successful signing and verification pairs use the same decoded private and public keys. The transaction signature covers the marked digest. The HTTP signature covers a distinct message containing the digest of the serialized submission. The submitted public key in hex and the public key in Base64 encode the same verification key. The account header commits to those bytes. The submitted payload, fee and signature come from the same preparation and signing result.

The `reconstruct` theorem rebuilds every successful modeled wire record, including its serialized body, using the original request fields, prepared payload, approved fee, public key, timestamp, nonce and the two signatures. The reconstruction never reads the private key or subprocess transcripts. By `wire_iff`, for fixed publication inputs and serializer, two successes have equal wire records exactly when their signature pairs agree. The private inputs and tool results may vary. This assumes the original fields are safe to publish and a fixed serializer depends only on its fields. It says nothing about information encoded in the signatures, whether a call succeeds, timing, local memory or output channels outside this record.

[SignedCalls.lean](SoraSwap/SignedCalls.lean) constructs the ideal observer's history from these runs, other requests including preparations, and transaction signatures whose submission may have stopped before HTTP signing. For every valid framed request, `known_iff` characterizes availability of its ideal signature by exposure of that key or an equal signed message in its own HTTP history. The `released` theorem proves availability of both signatures for each recorded submission. Other users' transcripts and credential exposures may vary.

For an unexposed key and a call carrying a top-level transaction signature, `origin` exhibits either a collision between distinct HTTP bodies or a single matching run. Its `Sent.Evidence` includes the authority, network, fee field, verified signing inputs and key pair, timing checks and exact equality of the local and prepared transaction bytes. The proof derives the submitted fields and both tool transcripts from the successful signing projection. It assumes a complete per-key history, faithful handoff of configured keys, authority, prepared payload and network, valid nonce characters, the approved quote as input, and successful field decoding of the sent JSON. Other traffic on the call path must lack a top-level transaction signature. The theorem allows replay. It does not establish cryptographic unforgeability, Torii admission, or that the signature bytes hide secrets.

[WireDisclosure.lean](SoraSwap/WireDisclosure.lean) makes the converse precise for any sequence of modeled attempts with one fixed serializer. By `trace_iff`, two sequences of results agree exactly when they have the same failure positions and every success has the same retained original fields, prepared payload, fee, normalized public key, timestamp, nonce and signature pair. Four overwritten top-level fields drop out of the original inputs. Nested values remain visible. The observation includes the field map, body and headers on success and a single absence marker on failure. It assumes the observer knows the sequence of attempts. It excludes preparation traffic, rejection messages and timing.

The `scrub` theorem erases both subprocesses’ diagnostics, verification output and unusable signing output without changing that result, even on failure. It retains the tool status and any successful 64-byte signing candidate. Neither theorem rules out disclosure through those signatures, the success pattern or arbitrary values supplied as public fields.

[The checker](../scripts/check_detached_signing.py) connects the decode helpers to the existing assembly, signer and transport checks. [Offline tests](../tests/test_detached_signing.py) intercept the native verifier, signing processes and HTTP opener, including failures at either signature layer. The proof takes the approved request and quote as inputs and assumes faithful serialization, hash calculations, codecs and subprocess observations. It leaves separate authorization, timing and admission checks to their respective models. Cryptographic authenticity requires a trustworthy verifier.

Preparation and submission both use `POST /v1/contracts/call`. Only a submission carries the detached signature in a top-level `signature_b64` field. [Submission.lean](SoraSwap/Submission.lean) evaluates the extracted dictionary in Python assignment order. The `overwrite` and `unchanged` theorems show that the prepared transaction, quoted fee, public key and detached signature replace any earlier values at their four keys. All other fields, including the original authority and nested payload, survive unchanged.

The `submission_origin` theorem considers a single signer and a history that may include other routes, preparations, submissions and extra transaction signatures. Given a known ideal HTTP signature for a call body carrying the top-level signature field, either a different recorded body has the same SHA-256 digest or one actual submission accounts for the entire normalized request. In the latter case the HTTP network matches the native builder’s network, both authorities equal the selected account, the transaction signature covers the locally computed digest, and the signing and submission clock samples precede expiry. The transmitted transaction bytes equal the local payload.

The model assumes faithful JSON and Base64 decoding, the fixed signer's signature and public-key projections, the native verifier's correspondence to its model and the ordinary preparation field restrictions. It treats the quoted fee as an input. It permits replay and establishes neither user consent nor admission. The [offline test](../tests/test_canonical_request.py) compares the shell field set with Lean, exercises both browser call handlers and checks the actual serialized preparation and submission against their HTTP signing inputs. It uses synthetic responses, a fixed clock and substitutes for signing, the native verifier and network access.

## Signed asset argument names

[AssetDisclosure](SoraSwap/AssetDisclosure.lean) classifies the exact
[argument strings](ASSET_ARGUMENTS.md) of a valid asset ticket.
The kernel checks that the declared names are lowercase ASCII, remain
distinct within each signature after classification and avoid every
credential-field name in the projected policy. At inspection depth two
or greater the parsed tree contains exactly those classified fields and
their string values. An omitted payload is possible exactly for the
parameterless signatures. [NativeBinding](NativeBinding.lean) applies
this to the actual modeled wire payload for a linked settlement.

This property excludes extra keys and nested objects. It provides no
secrecy for text entered under a permitted name. The receiving service
can read these values. The argument checker has no access to private
keys and depends on the surrounding signer and delivery proofs.

## Principal wallet statements

[SourceStatement.disclosure](SoraSwap/SourceStatement.lean) characterizes
the information in a successful statement for one wallet and asset.
It reveals gross debits, gross credits and the closing balance. The opening
balance follows by arithmetic. Other details can be inferred from context,
such as knowing there was just one payment. A statement includes no request
or counterparty fields.

[Per-request replay](SOURCE_REPLAY.md#wallet-statements-and-key-protection)
preserves the result with a reduced directory and reduced observations.
The selected request and shared resolvers stay private inputs. The shared
signer proof covers key exposure and arbitrary signatures in the event
model. These are separate guarantees from confidentiality of amounts,
access control on a statement service or protection of verifier memory.

## Native receipt privacy

[NativeSignedCheck.independent](NativeSignedCheck.lean) covers the Boolean result of the offline [complete receipt audit](ASSET_COVERAGE.md#complete-handler-traces). Two histories can have different hidden signer state. They must agree on the [private replay inputs](SoraSwap/SignerAudit.lean), public verification keys, HTTP hash functions and request decoders. The replay inputs include released requests, key-exposure markers and complete tagged invocations with their admission functions. The directory, application state, permit table, account encoding, chain, protection policy, layout and handler segments are fixed.

The opening native ledgers may differ. [NativeEffectPrivacy.Agree](NativeEffectPrivacy.lean) specifies the fields that must coincide.

| Required agreement | Events that read it |
| --- | --- |
| Stored balance entry, including absent versus stored zero | Keys touched by a movement, relocation, mint or burn |
| Account presence | Recipients of transfers and mints |
| Numeric specification | Source definition for transfers and burns, destination definition for mints, and any definition registered or retired |
| Supply | Definitions minted or burned |
| Auxiliary debit ceiling | Touched balance keys only |

Changing everything else in those ledgers leaves the decision unchanged. Replay also preserves the exact rejection class or agrees on the listed fields at completion. Gross auxiliary charges and credits agree for every key. The proof handles unsuccessful replays and the current balance used by relocations. It concerns the decision and these modeled quantities. A supplied receipt can itself reveal recipients, amounts, fees and account creation. The proof makes no confidentiality claim about publishing it, processing time, storage access patterns or the implementation of cryptography.

[NativeDirect.independent](NativeDirect.lean) carries the same result through the [direct execution policy](ASSET_COVERAGE.md#direct-execution-by-the-owner) with the per-handler actor list fixed. The actor list is an additional observation. Even identical ledger events and final balances can come from different authorized actors.

[NativePolicy.independent](NativePolicy.lean) extends the decision to the two registration words for each committed definition. With the actor-tagged segments, those words and the observations above fixed, the result is unchanged even when hidden signing state, unobserved balances and other call fields differ. The checker receives the two words separately from any registry record. The theorem concerns the offline decision. A handler can still examine authorization, ownership and other private state when deciding whether to execute. The proof does not authorize publishing the original calls, credential material, or transaction receipts.

### A smaller offline receipt

The generated [`nativeDisclosure`](NativeDisclosure.lean) theorem checks the same strict signed decision using a finite receipt. The checker takes the verification keys, hash and request decoding functions, directory, permit policy, chain, encoding, protected accounts and asset layout as configuration. Its interface has no field for signing secrets, the full signer population, the opening application ledger, or the native world. The verifier configuration and the local projection must be trusted.

| Receipt field | What the local projection retains |
| --- | --- |
| [Signer notices](NativeInput.lean) | Released requests, browser origin flags, key-exposure markers and tagged entrypoints with their committed operations. A failed invocation still counts for signer timing. Its operation list becomes empty. Admission functions are never copied. |
| [Handler postings](NativeDisclosure.lean) | The ordered segments and the actor of each positive protected transfer or burn. Other actor fields are empty. The events themselves can still identify parties. |
| [Opening readings](NativeReadSet.lean) | One key-value pair per required balance, specification, supply or recipient-presence lookup, in first-use order. The bound is four pairs per event across the full trace. A rejected replay may stop earlier. |
| Registration result | One bit for the scale and mint grant check. This hides the raw registry records and distinguishes a changed grant even when the closing ledger agrees. |

`equivalent` proves equality with the full decision for **every** faithfully projected input, including refusals. `independent` allows simultaneous changes to the unobserved signing state, attempted operations, actors and ledger fields when the retained observations agree. Canonical snapshot reconstruction rejects missing, duplicate, reordered or unrelated entries. It cannot detect a structurally valid but unauthenticated source value. In particular, the checker relies on the local projection for the admission results and the registration bit.

In the [reserve-payment example](NativeDisclosureExample.lean), the snapshot contains the payer's stored balance, the vault's absent balance, the definition's specification and the vault's existence. It contains no supply lookup. Lean checks acceptance on discriminant 369 and rejection of an omitted balance list, a duplicated list and an extra supply entry. The reduced receipt still contains sensitive requests, authorization evidence and activity. It should stay local. The result does not establish safe publication, secure erasure or resistance to side channels.

[Physical event attribution](NativePhysical.lean) uses this decision to recover the browser release, the credential and the precise permitted instruction for each retained event in the full trace. Under the signer model the corresponding key is unavailable at every prefix. The theorem assumes a complete record of releases and key exposures for each credential, faithful verification keys and trustworthy hash and request interpretation. It cannot detect an unrecorded disclosure.

### Checking source paths with the same receipt

[NativePath.projection](NativePath.lean) proves that the public entry and
the ordered kinds of posted instructions are already available in the
existing notices. The path check adds no fields to the reduced receipt.
[The host check](SoraSwap/AssetPathAudit.lean) verifies plan membership
of attempted operations on rollback and checks whether a genuinely
successful empty invocation permits the empty path. Its inputs and result
stay local. The combined theorem requires that check to pass.

For a fixed entry, replacing a rolled-back invocation with a successful
empty one preserves the path observations of the entire remaining history
from the same initial state. The [vault example](SoraSwap/AssetPathComplete.lean)
gives identical observations with different local decisions. Consequently
the reduced observations alone cannot establish the local check. This
equality concerns the path projection. Other receipt data, including
requests and tags, can identify the caller and reveal activity.

The [method and count proof](PATH_COUNTS.md#what-counts-disclose)
shows why retaining just the method and number of posted instructions
can still identify the entire operation sequence. Two bridge methods
additionally need the distinction between a transfer and a mint
or burn. An empty view proves a failed run when the method requires a
nonempty path and the private audit passed. For the 64 methods with
both empty and nonempty paths, the [outcome proof](PATH_COUNTS.md#which-batches-succeeded)
constructs every combination of success and failure at empty views
with the same posted journal and intermediate states, given at least
one account index. It permits changes to private requests and admission
policies.

A [private spending check](SITE_RECOVERY.md#spending-limits-and-private-inputs)
can ignore unrelated requests and unreachable indexed reads. Answers
across all limits disclose exactly the optional maximum for the selected
asset and wallet. A zero limit distinguishes zero exposure from a
request with no successful prediction. The signed statement response
does not include this check. [Offline replay](SITE_RECOVERY.md#wallet-statements-and-key-protection)
also accounts for what observers can learn from a withheld statement.

[Cumulative wallet reports](BRANCH_RECOVERY.md#wallet-statements-and-privacy)
reveal the gross debits and credits between successive reports. Lean
proves this for any partition of a certified history including the
opening cut. Equal opening and closing balances still permit disclosure
of both amounts.

### Private choices for native payment recovery

For fixed requests and retained inputs, the
[choice list](NATIVE_BRANCH_RECOVERY.md#what-stays-private) identifies
the full ordered payment batches. The reader can mask unrelated account
and storage rows on each request. It still needs the relevant reads,
and the choices themselves must be protected as payment data.

### Compact ledger replay

[NativeCompact](NativeCompact.lean) separates private authorization from
the ledger and public path checks. The host checks signer timing, key
exposures, permits, ownership, actor identity, registrations and the
binding between posted instructions and physical rows. It also checks
the failed and empty invocations. `decision` proves that producing a
record succeeds exactly when the local test and the full path and
receipt checks all pass.

The output is a modeled Lean value. This work adds no network endpoint
or persistent logging. A refusal yields `none`. An acceptance contains
the opening read set and one group of physical ledger segments for
each nonempty posted call, identified by its public contract entry.
There are no request bodies, signatures, signer tags, exposed-key
notices, separate actor fields, permit tables or failed-operation lists
in this type. The record still contains asset and account identifiers,
amounts, public call boundaries, order and sensitive ledger readings.
It is unsuitable for unrestricted publication.

[The disclosure theorem](NativeCompactResult.lean) characterizes equality
of outputs in both directions. The verdicts must match. On acceptance,
the physical segments, calls with their ordered physical instructions
and opening readings must all agree. Two refusals are indistinguishable
in this output. [The grouping proof](NativeSlice.lean) treats identical
postings at different offsets separately. Identical physical rows can
describe different group boundaries.

[NativeFocus](NativeFocus.lean) selects the indices mentioned by invocation
tags, including unsuccessful or empty attempts. For a fixed complete
history, filtering out releases and exposure notices for other indices
preserves the original compact decision, even on refusal. Run the optional
[shared-key check](#shared-key-preflight-and-debit-limits) before filtering.
Future calls may need discarded records. In the [reserve example](NativeCompactExample.lean),
an arbitrary request from a second key leaves the result unchanged.
An exposure of the actual signing key prevents the record from being
produced. These are proofs under the existing symbolic signer model.

[NativeIntentFocus](NativeIntentFocus.lean) also filters an independent
approval book. Its `membership` theorem retains precisely the approvals
matching a key and complete request for a nonempty posted call. Its
`exact_matches` theorem preserves duplicate records and their order,
so filtering cannot turn an ambiguous lookup into authorization. Two
completed receipts with identical reduced observations and retained
approvals give the same compact output, including rejection, for fixed
verifier settings. The [DLMM check](NativeSwapIntent.lean) also has
this property for a fixed snapshot provider. It reviews only the kept
approvals. The reduced verifier inputs still contain private requests.
Neither local filtering nor ledger reconstruction makes them safe to
publish or proves confidentiality against timing or memory observations.

### Signer settings for a completed history

[NativeDirectory](NativeDirectory.lean) builds a private replay input
from the reduced receipt, selected approval records and one settings
row per distinct key index on an invocation. The `exact` theorem proves
the key set, uniqueness and when a verification key is present.

| History for a key index | Settings retained |
| --- | --- |
| Only releases or exposures, with no tagged invocation | None |
| Tagged attempts, all failed or with no posted payments | Directory profile including address resolution, HTTP hash function and request decoder |
| At least one tagged, nonempty posted batch | The same settings and the public verification key |

[NativeKeyScope](NativeKeyScope.lean) proves the dependency of the
compact producer on these settings. [AssetScope](SoraSwap/AssetScope.lean)
proves the directory dependency for typed approval checks and state
transitions. This includes the failure paths for malformed and ambiguous
approvals. Every retained approval belongs to a key on a posted call.

For a complete history, `nativeDirectory` proves that replay using only
these signer inputs yields the identical refusal or compact record as
the full [interval decision](EFFECT_AUDIT.md#state-continuity). Any
values can fill missing settings in the total Lean functions. The
`independent` theorem allows changes to settings, observations and
approvals that preserve all three reduced inputs. It holds for a fixed
product interval, approval policy inputs and host decision.

The rows in `NativeDirectory` contain functions. A bound on the number
of rows therefore says little about the data captured by those functions.
[NativeFinite](NativeFinite.lean) goes further when every signer uses the
reviewed [body decoder](BODY_CODEC.md). It stores four tables of values
with no signer callbacks. The `exact` theorem gives the entries and
proves each table has no duplicate keys.

| Table | Which entries are retained |
| --- | --- |
| Accounts | The account name at each index on a tagged invocation |
| Body hashes | The result for each index and body pair on a retained release or tagged invocation |
| Contract resolutions | The lookup result for each index and address pair from tagged bodies and selected approvals, including failed lookups |
| Verification keys | The public verification key at each index with a nonempty posted payment |

The `settings_iff` theorem characterizes equality of those tables by
agreement on exactly the listed inputs. The `packet_iff` theorem also
accounts for the reduced receipt and selected approval list. Given a
packet made by `reduce`, `reproject` proves that rebuilding and reducing
again returns the same packet for any missing-entry defaults. These
results describe the chosen representation. They do not authenticate
an independently supplied packet.

The generated `nativeFinite` theorem gives the same refusal or compact
record with any defaults for missing entries. The `independent` theorem
allows even the hash function and resolver for an active key to differ
away from those inputs. It requires equality of the reduced packets.
The tables describe sufficient inputs. An early refusal can read fewer
entries. A hash input includes the request body, and the signer settings
do not bound the size of that body or the result of any lookup.

### Paths, prices and prior payments

`NativeFinite.local_replay` also replaces the function that supplies
write paths. It stores one list of sites for each distinct ticket in
the retained approvals. `paths_exact` proves that every row is necessary
for that table definition and no other ticket receives a row.
An audit can stop before reading every row.

The [interval](EFFECT_AUDIT.md#state-continuity) determines which
of the two DLMM and n3x price sources the verifier can discard. The
active product still needs its own inputs, including the RWA market's
reported net asset value for a redemption.

| Interval | Price information kept by `limited` |
| --- | --- |
| Farm, referral, operators, escrow, intent, cover, vault, portfolio margin, RWA redemption, auction or local bridge | Neither standalone price source |
| TWAMM hook, options factory, perpetuals, sale factory or liquidity executor | Neither standalone price source |
| DLMM swaps or liquidity with swaps | The pool's swap snapshot function |
| n3x | Both sources, since the interval permits some outside calls |

The liquidity interval keeps the swap function because a deposit and
withdrawal may straddle a trade. TWAMM derives the price from its own
pool state. The verifier still needs the active product inputs, including
order and position ownership, applicable price evidence, allocation
records, bin parameters, closed auction books and bridge routes. These
inputs remain private.

The `local_independent` theorem permits simultaneous changes to
discarded events and approvals, signer values outside the four tables,
unselected ticket paths and omitted price sources. For equal reduced
histories, selected approvals, table readings, retained paths and reduced
windows, both runs give the same refusal or the same complete record.
This assumes the reviewed decoder, common host settings, chain, layout,
asset and account resolution, and protection policy. Verification-key
rows must contain actual public material. The theorem cannot classify
arbitrary bytes or rule out secrets in a request body.

If the interval passes, each retained approval matches a committed batch
by signer and request. Its unique lookup fixes the method. `prices`
uses that fact to show that replacing the omitted price functions cannot
affect an applicable quote. Failure of the interval check already decides
the outcome. The resulting equality covers refusals and successful
records, including malformed or ambiguous approval books.

For farms, `NativeContinuity.clean_farm` also allows removal of the
opening snapshot's payment list and its per-call grants. The history
theorem still requires independent evidence of the true opening state.
This reduction leaves farm positions, obligations and current balances
in the private inputs. Other inputs such as ticket heights, event facts
and host admission decisions still need trustworthy sources.

The [signed reserve example](NativeDirectoryExample.lean) uses a
single paying key. The finite replay uses the selected paths and accepts
arbitrary replacements for both price sources. It returns the same result
as the full audit. In this per-index check a release at a different
index leaves the verdict and record unchanged. The fixture assigns both
indices the same verification key. The [shared-key check](#shared-key-preflight-and-debit-limits)
below also checks releases and exposures at that second index. A separate
projection example adds a tagged empty call. It checks that the second
profile appears without its verification key. The example makes no
claim about replay of that extended history.

Both results assume an honest local projection of a fixed complete
history. Future invocations may require previously unused information.
Both packets still hold private requests, order details and account
data. Keep them local. The proofs do not establish secure erasure, key
storage or confidentiality of arbitrary values entered in a payload.

| Evidence | What the checker establishes |
| --- | --- |
| [Standalone inspection](NativeInspection.lean) | The opening snapshot is canonical for the supplied trace. Every ledger with those readings admits replay with zero auxiliary debits. Each principal group is nonempty and follows a permitted public path. |
| [Linked production](NativeCompactResult.lean) | Given faithful inputs, the private decisions, scale and budget conditions and a matching handler chain, the record covers every linked row. The local opening ledger and record recover the closing ledger. Each relevant physical event has a signed origin and a possible write site. |

Standalone inspection rejects empty groups and duplicate balance readings.
A wholly empty trace and empty snapshot are internally consistent.
Consequently this check cannot authenticate completeness, rule out every
auxiliary credit or replace the host's authorization check. Neither result
establishes cryptographic security of a wire format, safe storage, secure
erasure or absence of timing and other side channels.

### Shared-key preflight and debit limits

[NativeShared](NativeShared.lean) adds an optional check of the full
trusted notice history. A profile with no payments can expose a paying
profile's key or release a conflicting request, even after payment.
The check compares public verification keys and signed messages across
profiles. It needs correct public keys even for those extra notices.
Connecting the check to the [shared observer](SIGNER_TIMELINE.md#profiles-sharing-a-signing-key)
requires equal signing secrets to have equal verification keys.

`reduce` returns no packet on preflight failure. On success it returns
the existing private [finite packet](NativeFinite.lean). With the reviewed
body decoder, `local_replay` recovers the same refusal or compact record
as the full audit. Equality of ordinary finite packets alone cannot
establish the preflight result. The packet can omit evidence needed
to repeat that check and cannot authenticate the original capture.

`constrained` also checks each supplied limit against the selected
approvals. For one public key, asset and account, each successfully
compiled approval with a positive debit must fit its listed request
allowance. [SharedBudget](SoraSwap/SharedBudget.lean) bounds the gross
committed transfers out and burns at every prefix across all profiles
with that key. The cap sums each distinct listed request once. Credits
never replenish it. Other keys' debits and auxiliary fees fall outside
this bound. An empty policy list adds no limits. `enforce_eq` proves
the same decision using the preflight result, packet and supplied limits.

Under the [interval audit](EFFECT_AUDIT.md#state-continuity) assumptions,
`verified` links every nonempty committed call to its permitted operations
and earliest matching browser delivery across profiles. It covers every
occurrence of a [relevant event](NativePhysicalTrace.lean) in the full
handler trace, including positive moves, mints and burns, definitions,
retirements and relocations. It identifies the approved operation and the
controller for each protected debit. Completeness still depends on the
trusted history and matching handler chain.

For a [protected balance](EFFECT_AUDIT.md#payments-across-signer-profiles),
`NativeSharedWallet.review` compares its owner with the verification keys
already present in the packet. The wallet check needs no additional
signer records. It still depends on the earlier full-history preflight.
No secret-key comparison is performed by either checker.

### Resuming a private audit

[NativeSeriesCursor](NativeSeriesCursor.lean) lets a local verifier
resume the [multi-interval audit](EFFECT_AUDIT.md#consecutive-audit-intervals)
with a cursor. `advance` consumes one packet, the cursor and the fixed
audit settings. Success returns the next cursor and one output record.
The previous packets, approval books, route tables and product snapshots
are unnecessary for the next decision. Keep the original output records
if later reconstruction is required.

The cursor retains the following sensitive evidence.

* The public verification key for each observed signing-key exposure.
* For a release, its public key and signed bytes. Browser releases also
  retain the exact request. This lets the checker compare different
  requests even when their signed bytes coincide.
* For each posted payment, its verification key, request and signed bytes.
  Identical observations can be collapsed. Payment multiplicity matters.
* Each distinct request listed for the wallet allowance.

An untagged posting causes refusal. The [summary](SoraSwap/SharedStream.lean)
also stores its checked decision. The summary omits invocation bodies
and operations, profile numbers and the full request for a non-browser
release. Requests retained elsewhere can still reveal the same fields.
The cursor can grow with the history. It contains private data even
when the compact output omits that data.

`run_eq` proves equality with the full decision and all ordered outputs.
`resumed` identifies exactly which outputs follow a successful prefix.
Two accepted histories with equal cursors give the same decision for
any common continuation under the same settings. A refusal persists
through every extension. **Success is provisional** because subsequent
observations can invalidate earlier payments. These results assume a
faithful cursor produced from the complete history. They provide no
storage integrity, erasure or rollback protection for an external
serialization.

### What the numeric cursor reveals

[NativeLabels.State](NativeLabels.lean) is an alternative local cursor.
It contains numeric labels for observations, payments and distinct
allowance requests, the shared check bit and one reserved amount.
The client still needs the **current private packet** for local checks.
A separate [issuer](NativeLabelIssuer.lean) stores the comparison
values from the history. These include public verification keys, signed
bytes and complete requests. The dictionary can grow without bound.

The [dictionary](SoraSwap/PrivateLabels.lean) assigns the next number on
first use of each tagged value. A verification key, a signed message
and a request have different tags. The numbers are stable across
intervals. Equal numbers identify exactly equal enrolled values.
For instance, three lookups of the form `A, B, A` from an empty book
give `0, 1, 0` for any distinct values A and B. Seeing a known input
can therefore identify other occurrences of that input.

The issuer returns one number per lookup. `local_step` proves that
only numbers for the current packet are needed. `wrong_length` rejects
a missing or extra number. `client_eq` requires the actual issuer
response. Length alone cannot establish its authenticity. For an
arbitrary labeling function, `NativeLabels.mismatch` shows that a
disagreement with the full checker implies two distinct observed
values received the same number. The dictionary proves the required
distinctness constructively.

| Observation | What Lean proves about equality between two histories |
| --- | --- |
| [Saved cursor](NativeLabelPrivacy.lean) | `view_iff` requires exactly the same event structure, retained label sequence and reserved amount. Event structure includes exposure versus release, browser flags, missing payment tags and the shared decision bit. |
| [All successful replies and the final result](NativeLabelTrace.lean) | `success_iff` requires equal ordered output records, per-packet lookup counts, event structure, reserved amount and equality pattern over all lookups followed by retained positions. |
| [Replies and result after refusal](NativeLabelTrace.lean) | `refused_iff` requires equal packet sizes in numbers of lookups and the same equality pattern through the first refused packet. No final cursor or records are returned. Earlier replies and the failing packet's reply remain visible. |

The [pattern](SoraSwap/PrivateLabels.lean) records length and whether
each pair of positions holds equal values. It includes repetitions
across packet boundaries. Looking only at concatenated replies hides
the boundaries. Observing individual replies reveals even empty
packets. [LabelShape](SoraSwap/LabelShape.lean) proves the connection
between the event structure and the visible numbers.
`NativeLabelPrivacy.renamed` proves that a consistent injective
renaming of both input and retained positions preserves replies and
the cursor when event structure, packet sizes and the amount agree.

These statements describe the indicated data only. They exclude the
issuer's inputs, packet contents, intermediate client memory, timing,
other queries and storage. Compact records can reveal financial data.
The proofs assume a faithful private dictionary, matching cursor and
unchanged series settings when resuming. They do not establish
transport security, protected storage, rollback resistance, deletion,
anonymity or a production implementation. Keep the labels private too.

## Certified wallet statements

[EventPrivacy.authorized](SoraSwap/EventPrivacy.lean) checks a grant for
one asset and wallet before releasing its total debit and total credit.
It requires the combined [event review](CODE_C10.md#certified-asset-events).
With authentic native evidence and the approved journal, these two
amounts equal the gross amounts from the ordered operations. For every
touched asset they also reconcile the decoded opening and closing
balances. A denied grant yields no statement.

The proof keeps the full signer history private. The credential check
covers modeled key and password knowledge at every prefix and the
derivation binding of every used credential. The review bit is unchanged
under private signer-history changes that preserve the projected audit
inputs, hash and field functions and both credential predicates.
For two successful reviews, the same grant decision and local gross
amounts produce the same statement, regardless of counterparties,
event positions and other wallets.

This is an offline release policy. The trusted reader must authenticate
the requester, select the grant and verify the native evidence before
using the result. The model does not protect the raw event stream from
its reader. Original bytes, signed payloads, logs, refusal patterns,
timing and inferences from repeated authorized queries remain sensitive.

## Private quantity reviews

[QuantityPrivacy.authorized](SoraSwap/QuantityPrivacy.lean) adds the
[transaction quantity check](CODE_C10.md#transaction-quantity-evidence)
to the wallet statement. An authorized result gives the exact gross debit
and credit for one wallet and asset. The proof includes the modeled key
and password protection at every history prefix and the binding between
each used secret, its derived public key and the two signed messages.
The native verifier separately checks transaction authorization, including
the complete bundle for multisig.

[QuantityAuthority.hidden](SoraSwap/QuantityAuthority.lean) covers the
pooled observer of all profiles. Even a nested pair containing a modeled
key or password is unavailable at every observed prefix. This depends on
a complete exposure history. A public contract subject used to check an
effect digest has no associated user signing key.

`privateView` allows the release decision and, on success, the two amounts
to be observable. Two reviews that agree on these values return the same
answer even if their private data differ. Either a denied grant or failed
review returns no statement. `independent` gives sufficient conditions
for a change to the private signer history to preserve the decision and
the returned value.

Keep the original tapes, scoped identities, lifecycle values, signed
requests, proofs and plans inside the trusted reader. The reader must
verify the native evidence, select approvals independently and enforce
the requester's grant before releasing any answer. The symbolic model
does not classify arbitrary bytes as secrets or prove security of the
reader's storage, logs, timing, transport or host. Public ledger data,
refusal patterns and repeated queries can reveal additional information.

## One-use wallet statements

[PurposeReader](SoraSwap/PurposeReader.lean) binds one ticket to the
network, chain, parent root, block height and header, schema, result,
wallet slot and physical asset and wallet bytes. The signed message
includes the account, scope, public read key, audience, channel, nonce
and validity interval. [PurposeRelease.bound](SoraSwap/PurposeRelease.lean)
proves equality of the entire ticket and its snapshot from equal
message bytes under hash binding for the compared snapshot frames.

The server must supply the authoritative mapping from chain to network,
time, expected audience and channel, current wallet controller,
scope, public read key enrollment,
challenge book and authentic evidence for the [contract review](CODE_C10.md#ordinary-authorization).
The read key may differ from a transaction signer. The caller supplies
a nonce and signature. Require exactly one matching challenge, an unused
nonce, the expected context, a valid public key and a verified signature.
Issue time is inclusive and expiry is exclusive.

[PurposeRelease.serve](SoraSwap/PurposeRelease.lean) consumes a valid
grant before checking enrollment and evidence. A failed signature
consumes nothing. A revoked controller or key, failed review or failed
projection returns no statement. Enrollment equality alone only blocks
a ticket while the records differ. The atomic version models serialized
reservation. Production storage would need to persist the spent set
across workers, retries, restarts and snapshots.

[PurposeRevocation](SoraSwap/PurposeRevocation.lean) models explicit
invalidation of outstanding tickets by account, public read key or
physical wallet. Before rotation or reassignment, apply it to every
outstanding book with the original registry and serialize the change
with reads. It preserves spent nonces and adds exactly those matching
the target. Even an unused ticket stays blocked when the original
key or owner is restored, provided later updates preserve the spent set.
Issue unique nonces across books because all tickets sharing a retired
nonce are blocked. A request outside the target nonce set keeps the
same reply. No invalidation can retract a response already released.

Only the optional gross debit and credit leave the service. Correctness
requires approved entrypoints, mapped calls, a backed opening ledger,
authentic native evidence and an independently trusted host directory.
On success the ledger equation holds even for an idle wallet. Physical opening and
closing balances are reconciled for touched assets. The modeled secret
and credential guarantees still apply at every history prefix.
[PurposePrivacy](SoraSwap/PurposePrivacy.lean) proves equal returned values
for equal decisions and authorized totals, invariance under private
history changes preserving the public inputs and security predicates,
and replay exclusion after arbitrary intervening modeled reservations.

This is a Lean service model. It provides no deployed endpoint, database
durability, timing protection, transport security, inference prevention
or confidentiality for public chain data. Keep books, proofs, keys,
nonce state and diagnostics inside the trusted service. The [public
fixture](SoraSwap/PurposeTickets.lean) contains no private key.

## Aggregate statements from a flat log

[NativeBranchAccess](NativeBranchAccess.lean) joins
[flat event recovery](NATIVE_BRANCH_RECOVERY.md#using-a-flat-native-log)
with the existing [signed ticket](NativeStatementTicket.lean). Only
the server chooses the interval, eligible plans, challenges and
authentication context. The requester supplies a nonce and signature.
The ticket binds the network, chain, opening identifier, audience,
channel, validity interval, nonce, account, asset definition, scope,
public key and snapshot. The trusted server must associate the opening
identifier and snapshot with this exact immutable audit. The theorem
does not derive these handles from a live node.

The same ticket format can describe different services. Use distinct
signed audiences for aggregate and detailed statements, as required by
`Readers.apart`. The two messages then have distinct encodings.
`wrongReader` rules out a request with the detailed audience at the
aggregate gate. [The test vector](NativeBranchAccessExample.lean) also
checks the original detailed signature under the changed audience.
Message separation is a framing result. Signature unforgeability and
control of an enrolled key remain trust assumptions.

A grant consumes the nonce even if the wallet cannot be selected.
Serialize and preserve spent nonces across requests, restarts, book
changes and key rotation. Keep the plans, grants, events, requests,
ranks and intermediate answers private. With fixed challenges, requests
and starting nonce state, `transcript` compares two checked histories.
The reply lists agree exactly when each approved ticket either fails
selection in both histories or selects wallets with equal gross debits,
gross credits and opening balances. The two populations, native layouts
and plan lists may differ. A refusal returns no amounts. The proof
concerns the returned values and excludes timing, storage, logs and
transport.

Success discloses gross debits, gross credits and the closing balance.
Adding debits to the closing balance and subtracting credits gives the
opening balance. Multiple intervals can reveal individual payments.
The [prefix calculation](NativeBranchStatement.lean) is an internal
audit tool. The aggregate ticket grants no choice of prefix.

## Statements for route accounts

A checked ordinary history with a nonzero gross debit or credit implies
that the corresponding account was outside the modeled SCCP route list.
Zero activity leaves membership undecided. Even an idle statement
reveals a balance.

[NativeEscrowAccess](NativeEscrowAccess.lean) supplies an optional
restriction for the [aggregate reader](#aggregate-statements-from-a-flat-log).
It uses the list from the opening numeric world of the same checked
execution. It withholds every statement for a listed account, including
an idle one. An approved attempt still consumes its nonce. The
`nativeEscrowAccess` theorem proves that a result requires the existing
signed authorization, the unique eligible plan and a target outside
that list. Any otherwise valid statement with nonzero gross activity
passes the added restriction.

For fixed authorization inputs, starting nonce state and route list,
`privateReads` proves identical replies whenever the two private readers
agree on approved targets outside the list. The result permits the
caller to observe refusal. A caller who independently knows a ticket
would otherwise succeed may infer membership. This proof does not
hide route metadata, timing or operational logs.

[NativeEscrowVisibility](NativeEscrowVisibility.lean) allows the client
to choose the next signed request from the earlier replies. It uses a
common server for the audience, channel and clock. For any finite
request budget, when only route membership varies, two transcripts
match exactly when the lists agree on every approved target with an
available answer on the first run. Unavailable answers and unapproved
requests reveal no membership through this interface. With two
different checked histories, the corresponding test compares either
no result or the same gross amounts and opening balance at each
approved query. The signed fixture stops on an initial refusal and
retries after a successful read, which consumes the nonce.

[The reserve fixture](NativeEscrowExample.lean) checks the original
successful call and actual policy errors when either endpoint is
listed. The signed reader test separately verifies that the amount
is withheld and the nonce is spent. The restriction is a Lean policy
model. No live wallet service was changed.

## Owner-only native statements

[GrantOwner](C10GrantOwner.lean) restricts the [one-use statement](#one-use-wallet-statements)
to a protected global wallet. Its physical account must be the direct
owner derived from the enrolled Ed25519 public key. The chain, current
directory, signed reader and registry must agree. The server checks
that every accepted signer at this account has the same public key.
This comparison requires no global injectivity assumption on key hashes.
It excludes delegated readers and scoped wallets.

[GrantServer.authorized](C10GrantServer.lean) combines the signed
challenge and current ownership with the [native grant evidence](CODE_C10.md#native-contract-grants).
For a successful response it proves the gross totals, the balance
equation and physical reconciliation for touched assets. The credential
binding and modeled exposure checks hold across the accepted history.
[GrantPrivacy.released](C10GrantPrivacy.lean) covers arbitrary atomic
nonce stores. Every original effect charging this wallet, including a
self-transfer, has the same public verification key as the reader, a
separately signed transaction and an exact permission on the executing
subject. [GrantDebit.privateKey](C10GrantDebit.lean) links the transaction
key to the modeled secret and excludes protected credentials from the
modeled observations at every prefix of that execution.

The [lifecycle check](CODE_C10.md#registration-history) requires a
registered global definition at the end of the cut even if the wallet
is idle. [LifeReader.statement](C10LifeReader.lean) proves that every
effect touching the selected wallet carries that same physical
definition and live incarnation. This covers credits as well as debits.
A preexisting token persists throughout. A newly created token has
one earlier authorized registration before each use. The service
keeps the header, trace and registration evidence private.
`LifeReader.hiddenClock` proves that changing only the lifecycle
capture while preserving its review decision leaves both the atomic
reply and reservation state unchanged.

The requested nonce must be unused. Once claimed, it remains spent
even if a subsequent policy check fails. A successful reply excludes
a second use in every later store retaining spent entries. Rotation
requires explicit revocation of all affected outstanding tickets and
a current directory. The service must serialize reservations and retain
them across restarts. A restored, stale store can lose these guarantees.

Only rejection or the two totals are observable in this model.
[GrantPrivacy](C10GrantPrivacy.lean) proves equality of replies for
equal decisions and authorized totals, and invariance under secret
history changes that preserve public inputs and the security checks.
The server must protect the evidence, book, nonce store and diagnostics.
The proof does not cover implementation side channels, browser or
device compromise, storage encryption, key generation, inference from
authorized totals or public chain data. This service is a reference
model with no deployed endpoint.

## Private export replies

The [export gate](CODE_C10.md#private-reader-export) uses a dedicated
reader verification key. [ExportServer](C10ExportServer.lean) excludes
every key in the challenge book and every verification key tagged in
the audited batches from that role. It rejects a failed transport,
pin, path or finite event binding check before using a wallet nonce.
Once a wallet challenge is claimed, failed screening still consumes it.
The no-replay result requires atomic reservation and retention of every
spent nonce across requests, readers and restarts.

The [selection check](SoraSwap/ReceiptShape.lean) uses the original
transaction payload for duplicate detection. A different primary
signature cannot give that payload a second position in a single
export. [ReceiptWallet.repeated](C10ReceiptWallet.lean) proves the
service returns a denial with the entire nonce store unchanged in
this case. Across separate exports the nonce and freshness requirements
still apply. In a released statement each debit refers to a unique
transaction position by payload and execution identity. One transaction
can authorize several debit legs.

The [writer check](CODE_C10.md#native-writer-correspondence) rejects
unrepresentable messages before wallet selection. Structural recovery alone requires no
trust in a signature. Identifying
the real historical input additionally requires an authentic reader
issuance and its observations. [EmissionWallet.debits](C10EmissionWallet.lean)
links each charge to the corresponding payload and signature, the
enrolled public key derived from the modeled secret, and the transaction's
native grant. The shared observer cannot see protected credentials at
any modeled prefix of that signing history. Repartitioning the same
ordered cells between pages preserves the response and nonce state
when the service inputs and witness lists are fixed.

[ExportReader](C10ExportReader.lean) proves that the reply is exactly
a denial or the authorized credit and debit totals. Two trusted
executions with the same release decision and visible totals return
the same reply. A separate theorem permits changing the private
signing history while keeping the public projection, key directory
and security predicates fixed. The caller's previous evidence, clock
and host directory cannot affect the installed result.

[ExportWallet](C10ExportWallet.lean) links each debit to the same
enrolled verification key, a signed call and its exact delegation.
Both credits and debits use the wallet's live incarnation. The theorem
assumes authenticated acquisition, native execution, page witnesses,
owner enrollment and protection of trusted state. The export carries
other users' records in plaintext. Its signature gives no confidentiality.
Keep it out of client replies, public artifacts and logs. Secure transport,
storage, nonce durability, physical key protection, timing, memory use
and the deployed implementation remain outside the model.

## Selected keyed rows

[KeyedRows.privateView](SoraSwap/KeyedRows.lean) compares the projected
results of two accepted reads. Fix the caller's authorization predicate
and ordered list of 1–32 positions. Each key is at most 4,096 bytes and
each table identifier at most 256 bytes. The checker requires exactly
those positions, in order, with their authenticated values or evidence
of absence. For correctly ordered and routed worlds with valid proof
bindings, changes outside those positions cannot change the returned
list of positions and optional originals. [KeyedPosting](SoraSwap/KeyedPosting.lean)
specializes this to the reserve and consumption flag.

The caller must independently authorize the selector and the release of
each original. The theorem covers successful projections only. Selected
values, request membership, rejection, proof shape, neighboring keys,
counts, roots, logs and timing can disclose information. Keep full
tables, witnesses, block captures and transaction bytes inside the
trusted reader.

[KeyedJournal.independent](SoraSwap/KeyedJournal.lean) proves that the
ordering decision is unchanged when the projected audit inputs and
field decoders agree. The checker uses request bodies and transaction
records. The separate credential check still needs the full signer
history and a trusted derivation function. These checks do not establish
host memory erasure, device isolation or secrecy against arbitrary code
on the signer. See the [block assumptions](CODE_C10.md#certified-keyed-state).

## Bridge retirement deliveries

[BridgeIsolation](SoraSwap/BridgeIsolation.lean) compares two executions
of the same [retirement](CODE_C10.md#bridge-retirement-path). They share
the host, gas, registers, arguments and public memory. The fresh stack and
the reserved result area may contain different prior bytes. Lean proves
that the supplied comparison inputs hold in one execution exactly when
they hold in the other. The same holds for the four service reply checks.
For a completed retirement passing the review, the
two executions agree on every prefix observation, the complete service
history, the released store and the empty principal journal. This covers
stale bytes under the frame read rules. It assumes the same host and says
nothing about timing or readable data outside those regions.

[Storage privacy](SoraSwap/BridgeStoragePrivacy.lean) extends this to
the [private retirement review](CODE_C10.md#bridge-storage-and-replay).
Two databases may differ arbitrarily outside the selected physical
paths. Each must have a valid, complete witness for those paths at its
own root. Their sparse openings agree exactly when the values and
absences on the selected paths agree. With those values fixed, varying
both unrelated records and stale private memory preserves rejection or
the identical proposed patch. This result fixes the invocation's host
and observations apart from fresh memory. It does not hide root hashes,
proof structure, access patterns, timing or the selected records.
Keep the openings, port snapshots and raw journals private. They are
outside the disclosure screen below.

[BridgeDisclosure](SoraSwap/BridgeDisclosure.lean) checks an ordered
history containing the selected browser send. It inserts the bytes from
the guest result store immediately after that request body in the stream
of request bodies. The check also applies the per-field and private Basic
rules from [SettlementPrivacy](SoraSwap/SettlementPrivacy.lean).
Acceptance gives the two attested messages, the credential timeline
property, and the key and confidential-string exclusions for every
supported reading of a contiguous fragment. The `across` theorem allows
a fragment to begin in the selected body and end partway into the result.

The [write check](SoraSwap/BridgeWritePrivacy.lean) adds the two records
that [the keyed C10 proof](C10KeyedState.lean) links to the final contract
image. It requires independent evidence of the ordered journal and no
later overwrite of either path. It checks three additional byte streams.

* Insert the reserve path and value, then the consumed path and marker,
  between the selected guest result and subsequent request bodies.
* Join the selected request body directly to the reserve value and marker.
* Join that body directly to the marker.

With both disclosure checks accepted, every supported reading of a
contiguous fragment in those streams excludes the modeled key forms
for signing and listed idle profiles and the selected confidential
strings. This covers both final values individually, their concatenation,
and a request suffix followed by either value's prefix. The
`splitRejected` test shows why each adjacency matters. Two individually
safe bytes form a protected password when an intervening field is
dropped. Authenticated records can contain public transaction data.
The theorem does not conceal amounts, paths, access patterns or roots.

For [postings after a native retirement](BRIDGE_REGISTRY.md#returning-to-signed-operations),
`BridgeResumeCustody.atRow` relates the same approval to both the
applied operation and the first browser delivery in the reviewed
history. File custody and the public and private field screens apply
to that delivery, including when an identical request is sent again.

These are offline projections. Their order and bytes must match
the channel being assessed. The result store contains table bytes and
does not expand pointers to their contents. This check requires complete
event, credential and protected-string inputs and the modeled signing and
codec assumptions. Other logs, responses, channels, encodings and
reassembly of noncontiguous fragments need separate coverage. Keep all
captures, profiles and internal traces private.

## Checking all credentials

The payment policy alone covers keys used by posted calls.
[CredentialGuard](SoraSwap/CredentialGuard.lean) checks the complete
timeline, including idle profiles and password exposures. With the
`allUsers` policy, it accepts exactly when both conditions hold at
**every** event cutoff in the ideal observer model.

* No signing key is known, even by combining evidence from other
  profiles using the same secret. The observer cannot sign arbitrary
  messages. Individual released signatures can still be known.
* No password is known. Password IDs occupy a separate namespace and
  must represent the same credential consistently across the history.

The proof covers credentials anywhere inside nested pairs of observed
terms. It also locates the first exposure and the exact cutoff after
which this guarantee fails. It places no secrecy restriction on public
data terms. The all-user equivalence needs no key-directory assumption.
For a selective policy, `closed_iff` requires the policy to include
each exposed alias of a selected key. [Examples](SoraSwap/CredentialExamples.lean)
cover a nonpaying profile, a shared credential, an idle key, a password
and unrelated unused entries in a directory.

### Cross-profile checks for asset payments

[PrincipalPrivacy](SoraSwap/PrincipalPrivacy.lean) checks a complete
local history. The selection must include a parsed key for every signer
who sends or signs, each listed idle profile and each additional
confidential string as a nonempty token. A missing item fails the
check. The pair check uses the supplied derivation function. The
all-user observer check covers both password and key exposure events.

For every modeled signed call submission, the proof checks every contiguous
part of each initial payload, original JSON, signed body, URL view and
Accept value against **all** selected users, even if a different user signs
later. It excludes the covered seed spellings, private records and
supported embedded Base64 disclosures in the modeled readings. For
extra confidential strings, it excludes nonempty literal, JSON-escaped,
URL-quoted and Base64 forms under the supplied codecs.
[PrincipalSettlement](SoraSwap/PrincipalSettlement.lean) applies this
result to the exact captured body of each committed payment.

[OptionsPrivacy](SoraSwap/OptionsPrivacy.lean) links that body to the
same approval used by the [options book](SoraSwap/OptionsPosted.lean).
It checks the key and request against the ordered payment and its
position in the capture list. A prior browser delivery makes the
signer active, so seed protection applies even if the signer is absent
from the configured idle set. For an exercise, the signed position ID
selects the buyer credited by the transfer. Later calls under the same
verification key cannot reuse the request or its signed bytes. The
closed position also rejects exercise under other keys. These results
require the [joint checks and accounting bounds](README.md#signed-options-payments-and-privacy)
over a complete interval. The payment amount, method, on-chain position
and beneficiary are outside the secrecy claim.

The [fixed policy](SoraSwap/SettlementPrivacy.lean) permits an absent
private Basic input or the configured pair joined by a colon. The
server policy validates every registered pair, including idle entries.
It requires the exact optional input and signing key of the first
matching environment. A missing environment cannot authorize a signed
submission. Both policies check the private input for signing keys
and protected file tokens. Public fields still exclude covered Basic
credentials. The ordinary settlement model relies on the supplied HTTP
body hash and public key derivation.
The [C10 release check](C10PrincipalRelease.lean) uses the modeled
Ed25519 derivation and matches each posted body digest to SHA-256.

For the C10 server policy, [ProfileExposure](SoraSwap/ProfileExposure.lean)
also flattens all seven public fields in the order listed above for
each modeled call, in event order. The intentional private Basic
input stays outside this stream. [ProfileOutputs](C10ProfileOutputs.lean)
screens the requests together, each output stream on its own and the
requests followed by each stream. The streams cover the raw reply,
publication, frame, combined packets, the supplied output order and
that ordered output prefixed by either browser or native captures.
Each check includes raw bytes and one JSON escape decoding pass. It
covers the registered profiles and the principal's selected data.
A password split across a request and an output can therefore block
release even when each part passes separately. The
[review proofs](C10ProfileEvent.lean) show that an exposed covered
key or nonempty protected text form withholds the entire reply and
keeps the starting checkpoint. This applies to the modeled readings,
including the raw byte stream. A [synthetic test](../tests/test_profile_exposure.py)
splits a 32-byte seed at each of its 31 internal byte boundaries.

This is a local proof boundary. The selection must stay private. No
additional secret collection or transmission is implemented. The
checker depends on complete events, faithful field bytes and codecs,
and independent enrollment of the values to protect. It does not cover
arbitrary interleavings, joins across separate reviews, every username,
unlisted personal data, arbitrary encodings, inference, timing, host
storage, or traffic outside the modeled signed call
submissions. Other signed HTTP traffic and standalone detached
signatures contribute no fields to this particular byte check. See the
[asset and checkpoint assumptions](PRINCIPAL_LIMITS.md).

### Signed calls without a transfer

[NoticeAudit](SoraSwap/NoticeAudit.lean) applies the ordinary settlement
privacy policy to an ordered history that also includes successful calls
with empty effects. Each success consumes a matching spending approval and
a fresh transaction stamp, even when it spends zero. A rejected attempt
retains its original signer cutoff and consumes neither. The host supplies
the complete outcome history. In particular, a transfer log cannot tell
whether a zero-payment exercise committed.

[NoticeSecurity](SoraSwap/NoticeSecurity.lean) proves prior browser
delivery, request and capture agreement, key protection and the field
checks above. The active signer and any alias with the same verification
key cannot reuse that request or its signed bytes. [NoticePrefix](SoraSwap/NoticePrefix.lean)
checks that each prefix has a unique checkpoint, that a consumed approval
identity stays absent and that a later capture cannot repeat an earlier
stamp or body. The suffix retains the earlier signer context.

[OptionsStream](SoraSwap/OptionsStream.lean) reviews user calls with
externally authenticated shout marks. [OptionsRecorded](SoraSwap/OptionsRecorded.lean)
extends that asset review across final series results.

### Signed oracle calls

Use [OptionsEnvelope.review](SoraSwap/OptionsEnvelope.lean) to check the
oracle and users together. Each price input carries the original call,
ticket and transaction capture. The projected asset review retains every
signer observation, user attempt and user capture in order. It consumes
spending approvals for committed user calls, including zero payouts.
Oracle calls must have a mutable Entry role, a valid grant, the exact
[decoded request](SoraSwap/OptionsOracle.lean) and an empty operation list.

[NoticeWire.delivered](SoraSwap/NoticeWire.lean) covers both roles in
the full sequence. It links each commit to a prior browser release, a
matching credential pair, the signed body and a fresh transaction stamp.
It applies the configured observation checks to each body and its
fragments. A later commit under the same verification key, including
through an alias, cannot repeat the request or its signing bytes in this
history.

[OptionsAuthority](SoraSwap/OptionsAuthority.lean) proves that the returned
checkpoint appends **all** transaction stamps in order. [OptionsCheckpoint](SoraSwap/OptionsCheckpoint.lean)
recovers a valid prefix review at every event boundary. The suffix
retains all earlier stamps and cannot repeat a request, signing message
or signed body under the checks above. A rejected attempt consumes no
receipt or spending approval.

[NoticeWirePrefix.across](SoraSwap/NoticeWirePrefix.lean) also excludes
reusing a transaction stamp or signed body across two successful wire
reviews on the same chain and network that share the intermediate stamp
book. The signer populations and policies may differ. Retain the full
checkpoint durably and serialize updates. The intermediate asset
checkpoint omits oracle receipts.
The request and signature comparison within one history needs the full
signer context. Receipt storage alone does not extend that comparison
to an independent history.

The [model and examples](README.md#signed-oracle-and-settlement-history)
assume faithful captures, outcome reporting, key enrollment, external
permission and clock resolution, trusted oracle data and the specified
cryptographic operations. The same observer and credential limitations
apply as for a positive payment. Public request fields remain visible.

### Local pair check

[CredentialBinding](SoraSwap/CredentialBinding.lean) adds a local check
against a fixed public-key derivation function. For submitted calls it
parses the configured secret and verification key in their respective
roles using [SigningKeys](SoraSwap/SigningKeys.lean). The derived public
key must agree with the parsed public key. For other HTTP traffic and
detached signatures without a modeled call it checks the profile pair
directly. The checker consumes private inputs at the signer. Only a
single verdict is needed by the portfolio verifier.

`accept_iff` proves that success requires both credential protection and
matching pairs on every profile that signed. A failure means a recorded
key or password exposure or a pair mismatch. Passing implies that
profiles sharing a signing secret agree on the public key wherever the
[history proof](SIGNER_TIMELINE.md#combining-interval-summaries) compares
them. Unused entries need no global agreement. For an accepted browser
delivery, `Confirmed` relates the parsed configuration to the body key,
HTTP header key and both signature checks over their distinct messages.

### Ed25519 keys and signature bytes

The [Ed25519 specialization](ED25519.md) uses a concrete public-key
function. Its [observer](SoraSwap/EdObserver.lean) pools signing capability
and signatures across profiles with equal pruned scalars. In this model
those profiles have equal derived public keys, even if their seed bytes
differ. Under the credential guard, no prefix gives this observer a
signing capability, the ability to sign arbitrary messages or a password.
The proof uses the model's explicit observation and learning rules.

[EdDelivery](SoraSwap/EdDelivery.lean) verifies both submitted signatures
against the corresponding messages and verification key. The decision
depends only on the projected key, messages and signature fields. A
failure persists when more events arrive. The [payment theorem](NativeEdVerify.lean)
still needs private evidence of the selected key and its origin. It gives
no general confidentiality guarantee for messages, financial records
or the behavior of code outside these models.

[NativeEdRelease](NativeEdRelease.lean) combines this check with the
[inline and file scanner](ED25519.md#what-leaves-the-scanner). Its
`disclosure` theorem covers acceptance and refusal. The final output
reveals the combined decision and, on success, exactly the modeled
visible payment history. It gives no separate reason for refusal.
The seed scan covers used and enrolled credentials. Equal pruned
scalars alone cannot establish that two profiles have the same bytes
to protect.

[NativeRequest](NativeRequest.lean) adds [digest verification](DIGESTS.md)
to the same release decision. The projected inputs include local
payload bytes and the full body. They can expose sensitive information.
[RequestDigests.independent](SoraSwap/RequestDigests.lean) holds these
inputs fixed. The [argument comparison](ARGUMENT_DIGESTS.md) requires
agreement on the payload, digest fields and browser code comparison
for its independence theorem. An account name may occur in the payload.
The final output still reveals only the combined decision
and the visible history on success, under the stated linkage and decoder
assumptions. The comparison makes no guarantee about the privacy of
the supplied bytes themselves.

The [operation receipts](OPERATIONS.md) use the same release and
strengthen its mathematical conclusions. The signer read, approval,
[numeric frames](NUMERIC_FRAMES.md) and intermediate ledgers remain
proof witnesses. [MixedDisclosure](IDENTIFIERS.md#disclosure-and-identity)
recovers every argument value given the record, chain, profile and ABI.
[CallDisclosure](CALL_FRAMES.md#what-the-bytes-reveal) also recovers the
target and code hash from a checked executable. The [browser transaction
proof](CALL_PAYLOAD.md#what-can-be-recovered) shows that a holder of
a matching transaction can recover the argument bytes from metadata
even without the public ABI or the identifier profile. The comparison uses
only the approved public fields, supplied image and candidate bytes
at a fixed chain and profile. These checks add no credential or payment
fields to the output.

The [replay comparison](OPERATIONS.md#what-the-event-stream-reveals)
assumes agreement on initial specifications, supplies and balance
amounts. Successful replays with identical retained events then agree
on those fields. Account presence and storage of zero balances need
additional information.

The [single-record proof](OPERATIONS.md#what-one-released-record-reveals)
shows what the recipient of an accepted record can compute without
any signing material or full opening ledger. The recipient can recover
the represented fields at every physical event boundary, including
the payer's and recipient's stored balances on both sides of a transfer.
These records contain sensitive financial information.

For submissions under the same key, [the paired proof](DIGESTS.md#comparing-submissions)
identifies what reusing the same signature bytes implies about the
payloads, requests and Ed25519 challenges. Profile identifiers may
differ. Equal verification keys alone do not establish equal seeds.

### Comparing the two signer reads

The console freezes a signing configuration. Native intent verification
loads another configuration from the selected client file. Even when the
path is the same, these are two observations at different times.

[CredentialReads](SoraSwap/CredentialReads.lean) starts with decoded
Ed25519 inputs. The native configuration must supply exactly one private
source, inline or via a file. A failed file read produces no key. An
inline value alongside a failed file setting also fails. The accepted
public key must equal the result of applying the modeled derivation
function to the selected native seed.

For a successful browser delivery, `delivered` carries the result of
[authority conversion](SoraSwap/Authority.lean) through this selection.
If the browser's own pair check fails, `mismatch` identifies a different
seed on the second read or two distinct public keys with the same
account commitment. This conclusion uses the actual two commitment
inputs and makes no global assumption about the digest.

There are two ways to use a stable seed.

* With a local no-collision premise, `confirmed` binds the transaction
  and HTTP verification inputs to the derived key.
* Given the native public bytes, `stable_iff` proves that comparing the
  public keys gives exactly the browser pair verdict, including refusal.
  This comparison requires no collision assumption.

The stability premise concerns the **decoded seed**. For two reads of
one data source, `same_seed` suffices when the sampled history spans
both reads and the intervening observations, changed bytes advance the
change clock, the clock agrees at the endpoints, and both decoders
agree on the initial bytes. A separately referenced key file needs its
own evidence. If the two sources differ, supply evidence of the decoded
seed agreement directly.

[CredentialReceipt](SoraSwap/CredentialReceipt.lean) checks a private
sequence. Each browser observation holds just the two public keys.
Other sends and detached signatures keep their local pair verdicts.
Either kind of exposure forces refusal. `Aligned` relates every position
to the original history and requires the two reads and seed agreement
for each browser delivery. Under this relation the verdict agrees with
the full credential check at **every prefix**, including across
concatenated histories. Only the final bit is the observation in
`disclosure`. The inputs themselves reveal more, including the order of
events and repetition of keys.

The generated [nativeCredentialReceipt](NativeCredentialReceipt.lean)
theorem carries that verdict through the full portfolio proof. The
funding example covers both private sources. A second example changes
the seed while keeping the native public key fixed under a synthetic
identity derivation. The public comparison passes and the browser pair
check fails. The two histories cannot satisfy `Aligned` in that case.

The [source checker](../scripts/check_signer_commitment.py) pins the
reviewed Rust path from `VerifyCall` through configuration loading,
source selection, error handling, key-pair construction and the Ed25519
public-byte comparison. [Mutation tests](../tests/test_signer_commitment_pair.py)
exercise these checks. Source matching cannot establish the behavior of
the parser, filesystem, cryptographic implementation or deployed binary.
The proof runner reads source code and synthetic examples only.

### From a key file to a payment

The [byte proof](SoraSwap/PrivateRecord.lean) identifies the Ed25519
file representation. It consists of the ASCII tag `802620` and 64
uppercase hexadecimal characters for the 32-byte seed, with an optional
final LF. The two possible lengths are 70 and 71 bytes. Equal records
identify both the same seed and the same choice of ending.

[PrivateAdmission.read_iff](SoraSwap/PrivateAdmission.lean) proves both
directions. A file returns a particular seed exactly when the seed is
nonzero and the bytes have one of those two forms. The model checks
the 10 KiB bound, UTF-8, single-line framing and equality with the
canonical spelling after decoding. The underlying Ed25519 decoder need
only accept canonical nonzero seeds correctly and reject the all-zero
seed on its canonical spelling. Other spellings cannot survive the
re-encoding check. [InlineAdmission.file_iff](SoraSwap/InlineAdmission.lean)
instantiates the decoder with the [inline parser](#inline-keys-and-payment-release).
The file grammar remains unchanged. The browser's hex parser alone does
not enforce the native nonzero or uppercase restrictions.

[PrivateSelection](SoraSwap/PrivateSelection.lean) compares the browser
signer's frozen secret against the native input. The inline branch uses
an already parsed nonzero seed. The file branch compares the observed
bytes with both permitted encodings. A missing source, a failed read
or two sources cannot pass. Native verification and the browser
configuration are separate observations. The model does not assume
that the console follows a native file reference.

[PrivateHistory](SoraSwap/PrivateHistory.lean) checks each browser
delivery in order. Other sends and detached signatures retain their
local checks. A key or password exposure still stops the check.
With authentic native reads, the new verdict is exactly the earlier
credential verdict together with seed agreement at every browser
delivery. If the earlier check passed, an additional refusal identifies
a specific delivery with a different seed. Appending later events
cannot reverse that refusal.

The generated [payment proof](NativePrivateHistory.lean) takes this
local verdict and the same payment packets as before. Acceptance proves
agreement and the complete credential and portfolio report. The final
records reveal the same data on success as in the disclosure theorem
below. A [synthetic reserve payment](NativePrivateExample.lean) succeeds
with either line ending. Under a deliberately constant derivation, a
second seed with the same public key changes the verdict without
changing the public-key comparison or the original event sequence.

The [position proof](SoraSwap/PrivatePosition.lean) recovers the unique
material at an observed delivery index. In `NativePrivateExample.repeated`
the same browser delivery appears twice. One native file has a final LF
and the other does not. Both reads pass and the projected events are
equal. The private observations still distinguish the two file reads.
The [payment attribution proof](EFFECT_AUDIT.md#which-signer-read-authorized-a-payment)
uses these observations locally. It adds no fields to the released
payment records.

### Key files and output protection

[PrivateToken](SoraSwap/PrivateToken.lean) connects a supplied CLI
token file to the native record. Both permitted endings select the
same token. The Python token reader also accepts CRLF, which native
file admission refuses. `from_descriptor` relates a successful protected
read to the initial bytes under the explicit [file history](SoraSwap/FileIdentity.lean)
assumptions.

If the same bytes are supplied to the protected CLI reader and its
combined output scan passes, the accepted record cannot occur in the
concatenated bytes or after one JSON escape decoding. This covers
records split across output parts. The [field proof](SoraSwap/PrivateRecordPrivacy.lean)
also applies to allowed public-key fields and released metadata lines
when the selected secret parses to that seed.

`PrivateRecordPrivacy.decoded_hex` connects every successful character
decode to the byte scanner's hex relation. For a protected seed,
`no_spelling` excludes both the bare 64 digits and a complete spelling
accepted by either the private or public key parser. Changing hex case or
substituting a public tag cannot hide the same 32 bytes from that scan.
The public tag here labels a copy of the secret bytes. A derived public
key has its own payload.

`PrivateCoverage.signer_text` applies this result to every signer used
by the checked history and each idle signer listed in a successful coverage
check. `staged_text`, `quoted_text`, `field_text` and `metadata_text`
specialize it to the corresponding CLI and publication checks. The
[CLI regression](../tests/test_client_echo.py) uses synthetic files,
alternate tags, mixed hex case and a split inside a JSON escape.

[SignerSpelling.excludes_iff](SoraSwap/SignerSpelling.lean) shows that
the same exclusion covers every inline alias that the scanner normalizes
to that seed. This includes optional `ed25519:` prefixes and mixed-case
key pairs with any syntactically valid public half. The scanner can
therefore block a pair even if native signing would reject it. The
`history` theorem derives coverage from accepted signing observations,
the supplied inline or file inputs, the separate idle and text checks,
and a successful scan. The publication proofs cover the guarded field,
the metadata line, both keys checked for treasury output, and the
original and effective override keys when rendering a public key.

The check does not automatically enroll a separate native key file.
The scan needs the selected token or the corresponding supplied file.
The local parser observation distinguishes success, excess size,
invalid UTF-8, line framing and key rejection. It excludes paths, host
diagnostics and timing. The proof assumes faithful capture of native
inputs and the ordered signer events. It does not establish that these
offline checks run in a deployed process.

### Checking the scanner's credential list

[PrivateCoverage](SoraSwap/PrivateCoverage.lean) asks whether the
tokens actually selected by the CLI cover the signer history. It checks
every browser send, other send and detached signature. Each signing
seed must equal the result of parsing a selected token. One token can
cover several profiles using the same seed. A matching public key alone
does not suffice. An exposure forces refusal.

The caller can also name idle profiles and supply a finite list of
sensitive strings, such as passwords. Each listed string must be
nonempty and selected by the scanner. Under the modeled codecs the
guarantee covers its literal, JSON-escaped, URL-quoted and Base64
forms whenever the corresponding form is nonempty. For selected
signing seeds it covers the raw bytes, mixed-case hex, padded and
unpadded Base64, the private DER record and its Base64 encoding.
These exclusions apply to the combined output and one escape decoding.
They are checks for contiguous occurrences. They do not guarantee
secrecy under arbitrary transformations or repeated queries.

[NativePrivateRelease](NativePrivateRelease.lean) combines this check,
the existing CLI scan and the payment audit. Success preserves the full
payment report and protects the matching signing seed even when the
approval and browser delivery use different profiles. Failure returns
no payment records. The comparison theorem applies to this result only.
The inspected inputs and CLI output bytes remain separate observations.

In the [reserve example](NativePrivateExample.lean) the public output
is `{}` and the text codecs are identity functions. The ordinary scan
passes with or without the synthetic token. The combined rule permits
release only with the token. A [CLI test](../tests/test_client_echo.py)
uses two distinct synthetic seeds and checks each one with and without
its source. This additional coverage requirement is an offline Lean
rule. The deployed CLI has no complete signer timeline and cannot infer
which credentials were omitted.

### Inline keys and payment release

[InlineAdmission.read_iff](SoraSwap/InlineAdmission.lean) characterizes
the modeled native Ed25519 reader in both directions. Each payload uses
uppercase hex. The 32-byte seed must be nonzero.

| Native input | Allowed contents |
|---|---|
| Inline seed | `802620` followed by 64 seed digits |
| Inline pair | `802640` followed by 64 seed digits and 64 digits encoding the public key derived from that seed |
| Either inline form | May begin with the exact prefix `ed25519:` |
| Key file | Unprefixed seed form with at most one final LF |

[InlineSpelling](SoraSwap/InlineSpelling.lean) proves the more permissive
redaction grammar. A mismatched public half makes native reading fail
while the scanner still selects the seed. [InlinePrivacy](SoraSwap/InlinePrivacy.lean)
proves that passing the scan excludes every native spelling of that seed,
including spellings different from the one supplied. This follows from
the occurrence of the seed digits inside every spelling. The conclusion
holds on the combined output and one JSON escape decoding. Separate
results apply to each checked public field, metadata line and treasury
line for the configured secret.

[InlineSource](SoraSwap/InlineSource.lean) distinguishes an absent file
setting from a failed read. Configuring both sources always fails.
For a browser observation, [Provided](SoraSwap/InlineEnrollment.lean)
requires a source that loads to the observed material and was supplied
to the scanner. The same inline string must be the configured key or a
supplied token. For a file, the observed bytes must occur among the
successfully tokenized inputs. Other sends and detached signatures need
a supplied source for their own signing seed. A native
`private_key_file` setting does not cause the scanner to read a path.
For `assert-output-clean`, provide that file using `--secret-file`.

Given this correspondence and an accepted private payment history,
[NativeInlineRelease.ordinary](NativeInlineRelease.lean) proves that
release with no additional secrets succeeds exactly when the ordinary
CLI scan passes. With additional idle profiles or private strings,
`exact_release` retains their separate coverage check. The report links
each browser observation to an admitted input and a successful native
public-key check. It protects the seeds of the signing profiles and
their relevant approval aliases.

The [funding fixture](NativeInlineExample.lean) uses the same successful
transfer and record for all six inputs. It publishes the text `ok` and
refuses the raw seed under every inline spelling. It uses identity text
codecs and a constant public-key function. The [CLI tests](../tests/test_client_echo.py)
exercise the Python codecs on synthetic inputs. The [Rust source check](../scripts/check_signer_commitment.py)
tracks the reviewed parser and pair validation. Lean assumes faithful
configuration decoding, the correspondence of these implementations to
the models, correct public-key derivation and complete observations.
The proof reads no user credentials and establishes no cryptographic
hardness claim.

### One curl configuration and a payment history

The protected curl wrapper scans the account in its own configuration
and supplies no additional token files. [InlineAccount.check_iff](SoraSwap/InlineAccount.lean)
characterizes the offline source check for this case. Once browser and
native reads agree, it is equivalent to having no file tokens and a
corresponding supplied source for every signing observation. It refuses
a browser file read even if the file and inline seeds agree. Profiles
can share one inline seed. Two signing profiles with different seeds
cannot pass this check together. An empty signing history requires no
signing seed. Explicit idle profiles and sensitive strings still need
coverage. The wrapper itself receives no signing history.

[NativeCurlPayment](NativeCurlPayment.lean) couples this decision with
the private payment check and [curl release](SoraSwap/CurlRelease.lean).
It returns the payment records and output parts together only if all
checks pass. The [account result](EFFECT_AUDIT.md#which-signer-read-authorized-a-payment)
applies to protected debits. [InlineCurl](SoraSwap/InlineCurl.lean)
binds the original Basic authorization to the scanner. It proves
exclusions for the combined capture in read order, each captured part
including headers, and each released body, stdout and stderr. Each
view covers raw bytes, one JSON escape decoding and supported quoted
fields. The proof covers enrolled signing seeds and their native
spellings, named idle keys, and the nonempty literal, JSON, URL and
Base64 forms of listed private strings. It assumes faithful capture.
It gives no guarantee for rearranging
fragments from separate destinations.

`NativeCurlPayment.validated` discharges the two authentication validity
premises from the configuration reads. For a Basic request, both configs
must have an HTTPS scheme and the same login and password on successful
release. Other configuration fields may change. `CurlCredentials.changed`
proves that a change in Basic credentials prevents release, and
`password_safe` protects the original password in the aggregate capture,
each captured file and every delivered part. The
[source check](../scripts/check_curl_credentials.py) binds the validation
and origin calculations to the reviewed client and wrapper. The
[offline tests](../tests/test_curl_credentials.py) compare Python and zsh
with Lean and use a recorder in place of curl to observe attempted sends.

[NativeCurlEvidence](NativeCurlEvidence.lean) checks the authenticated
case from inspection through release. The saved directive must match the
bytes on both private pipes. The scanner reads its own pipe. The captured
stdout, stderr, headers and staged paths must agree with the observed file
contents in order. A successful verdict gives one HTTPS target at the
configured authority and ties each enrolled signing event to the decoded
inline key. The password exclusions apply to the complete capture, each
file and each delivered part. Different decoded keys, mismatched Basic
reads or altered pipe or capture evidence prevent release. A funded
example accepts a password containing a colon and reversed Basic field
order. It rejects missing scanner input and removed credentials.

This is an offline audit. It treats the observations as sensitive inputs
and adds a decoded key comparison to the existing checks. It assumes
faithful parsing, codecs, private file allocation, arguments, pipe
delivery and observations from the same invocation. The handler trace
and signing history require independent evidence. The audit cannot
establish DNS resolution, TLS security or final destination writes.

[NativeCurlDelivery](NativeCurlDelivery.lean) adds the writer observations
to that payment verdict. It reconstructs the original file arguments and
pairs each destination with the bytes of its corresponding stage. Position
in the list identifies the write even if two filenames match. Only stdout
and stderr follow the file jobs. This stage describes the writes authorized
by the capture scan, before the final checks on their order.

For every observed entry, including a partial one, the proof excludes
the original password, covered credential forms, enrolled private text
and key spellings of active and enrolled idle signers. It ties each
protected debit to the inspected signer, the same account selected for
the scan and that balance's spending limit. In the synthetic reserve
transfer, one writer emits `ok` in two writes. Another stops after `o`.
The same transfer is accounted for in both cases. The assumptions about
the descriptor, effective user, configuration stamp and write counts from
[CurlDelivery](SoraSwap/CurlDelivery.lean) apply to the same invocation.

[NativeCurlDispatch](NativeCurlDispatch.lean) applies the final scan to
the original path arguments. If it rejects, the writer emits nothing.
Otherwise the write trace is exactly the one above. `Report.partials`
applies the credential, enrolled-text and signer exclusions to fragments
of every emitted prefix, including a fresh decode. This covers an
individual write destination, the full delivery, the two streams together
and repeated writes to one requested filename. `protects_prefix` ties
the protected payment to the same signer and limit for each such view. Both the full write and the one-byte example
pass this final scan. The offline audit remains independent of the
writer, so an output refusal cannot be used as evidence of a refund.

[SignerSpelling.checked](SoraSwap/SignerSpelling.lean) derives the
alternate-spelling exclusions for active and enrolled idle signers from
the history verdict, account check, extra enrollment and successful
curl release. `reading` extends them to supported quoted values.
`withheld` proves refusal if a spelling spans a cut in any checked view.
In particular, `adjacent` covers a literal split between consecutive
captures, including a header boundary, even when curl fails.

`NativeCurlPayment.origin` ties this exclusion to the signer of each
recorded principal operation. It uses equality of the signing seed
and the seed selected by the observed read, even when the profile
indices differ. `NativeFundingPrivacy.Release.source` carries the same
guarantee for a debit that determines a wallet's positive funding
requirement. `NativeCurlPayment.adjacent` proves that a split spelling
blocks the entire joint release. The checked capture and delivered
parts are the scope of the byte exclusion. Neither the serialized
payment records nor arbitrary combinations of outputs are covered.

For an active signer, `published` also protects the origin line when
the configuration used for publication and the one supplied to the
scanner agree on the decoded seed. The two strings can use different
aliases. The authorization directive is intended for the upstream
server and falls outside the origin-line guarantee.

The [example](NativeCurlExample.lean) uses anonymous authentication,
a synthetic prefixed pair, identity JSON and URL encoders and standard
Base64. It pairs a proven reserve payment with a failed curl invocation
that can still release a public diagnostic. A seed on stderr, a failed
stderr read, or a browser key file with either native ending prevents
the combined release. The example also checks every possible split of
a prefixed key pair with an incorrect public half between stderr and
headers. This is an offline evidence rule. It does not
infer a committed payment from a response or roll one back.

### What a single wallet needs to retain

[NativeFundingPrivacy](NativeFundingPrivacy.lean) defines a smaller local
view of the combined curl and payment decision. Choose one plan by its
position in the enrolled list. A missing position and a refused release
both give `none`. An accepted view carries two quantities for that
wallet, its [minimum opening amount](FUNDING.md) and what remains when it
starts at that minimum. The view has no field for an account identifier,
a key, a signature, a response, a complete receipt or a failure reason.

For any proposed opening amount the pair answers one question. Can this
wallet cover every debit in order and, if so, how much will it have left?
The answer is the closing amount on success and `none` on failure.
For an enrolled plan, `NativeFundingPrivacy.Checked` assumes the result
comes from the combined audit with linked observations, valid authentication
settings, the reviewed decoder, matching layout, safe amounts and a valid
execution. Under these assumptions, Lean proves that the answer for the
actual opening quantity agrees with the native closing ledger.
The minimum is at most the gross debit volume, which is
at most the plan limit. A positive minimum retains a proof of the source
payment in the private audit. No payment witness is part of the pair.

[NativeFundingView](NativeFundingView.lean) proves that two views are equal
if and only if every such query has the same answer. Any disclosure that
supports all those queries exactly must distinguish different views.
Under the same assumptions, answers from zero through the selected
plan's maximum suffice. Comparing two such plans takes a bound covering
both. The first successful opening gives the minimum and that answer gives the
remainder. No success in this range means the view was withheld.
`recover` is a mathematical witness. The audit never enumerates
quantities up to a wallet limit.

Different accepted histories can have the same view. It suffices for the
selected wallet's ordered nonzero debit and credit pairs to agree, even
with different layouts, unrelated movements, response bytes or plan
positions. The [example](NativeFundingViewExample.lean) checks an active
and an idle plan, a missing plan, a captured key echo and a failed read.

This result describes what an observer of just this local view learns.
Both amounts, the selection context and the fact of release can reveal
activity. Retaining the full audit, observing other outputs or querying
other plans can reveal more. The proof introduces no network interface
and makes no claim that an arbitrary caller may read a user's view.

For intermediate readings, the [wallet statement](WALLET_STATEMENT.md)
keeps ordered debit and credit amounts for one balance after the signed
request audit. The rows omit the opening snapshot and counterparty
fields. An observer with all balance and spending readings at a
sufficient opening can still reconstruct every row. A public key
selects a plan and does not authenticate the observer. Authenticating
the local request requires the separate [reader check](STATEMENT_READER.md).
The
[three-record example](WALLET_STATEMENT.md#what-stays-private-under-this-projection)
shows the limits of reconstruction from these amounts alone.

Even [balance readings without spending](WALLET_STATEMENT.md#when-only-balance-readings-are-needed)
reveal the amount of every ordinary debit and credit if the reader
can vary both the opening and the row count. The only possible differences
are self-transfers fully covered by the preceding surplus.

### Private contract-state proofs

The [local state checks](STORAGE_EVIDENCE.md) handle raw contract values
and paths in private. The disclosure theorems in
[NativeStateEvidence](NativeStateEvidence.lean) and
[NativeStateCatalog](NativeStateCatalog.lean) compare any two runs with
linked input histories and the specified decoder. Their optional outputs
are equal exactly when the success flags agree and, on success, the
original visible histories agree. The histories include public balance
information. The raw point journals and proof paths never become additional
receipt fields. The verdict can depend on them.

`NativeStateCatalog.unaffected` proves the same decision and records after
arbitrary replacement of the five old lookup functions for account, asset,
map, amount and indexed observations. The check supplies its own
reconstructed lookups. It still trusts identifier resolution, imports,
subjects, the private evidence, the four host control inputs and the other
settings. The proof protects neither local memory nor the caller against
a hostile host, a guessed-value comparison oracle or timing analysis.
Positive HAS and LEN checks can involve the full stored value. Keep the
verifier and its inputs local.

### Indexed payment observations

[AmountPrivacy](SoraSwap/AmountPrivacy.lean) changes the two indexed
observation tables in the resolver while keeping the request, identities,
configuration, identifier maps, scales and proposed site sequence fixed.
For each reviewed ticket the tables must agree at its own address and
at positions below the length of its proposed site sequence. The theorem
does not require agreement on data for other tickets, other addresses
or later positions. Both acceptances and refusals are preserved.

[NativeRecalculation.privateRelease](NativeRecalculation.lean) extends
this to the full release decision using the specified request body decoder.
It replaces those tables in each block while holding the other inputs
fixed. Agreement at the positions of every listed approval suffices.
The proof goes through receipt review, the sequence of blocks and each
wallet audit. It proves equality of the result including the refusal bit,
without assuming that either check passed. This permits omission of
unrelated indexed observations when the agreement condition holds.

The theorem leaves the contents of relevant cells, shared configuration,
signed requests, product states and credentials fixed. It places no secrecy
guarantee on those inputs. A relevant balance can affect the verdict.
The [signing process](SoraSwap/SignerProcess.lean) separately treats the
visible child-process channels. Its trace equivalence varies seeds and
equal-length messages under a fixed tool and user ID. The observer sees
descriptor numbers and lengths. The child receives the seed. Descriptor
contents and actual OS behavior are outside the observer model. Neither result
models a malicious host, network observer, memory disclosure or timing.

### Payment records and disclosure

[NativeCredentials](NativeCredentials.lean) uses the conjunction of all
interval verdicts. The generated [funding example](NativeCredentialExample.lean)
adds a password exposure to an otherwise identical execution. The
handler chain and payment packet stay the same. The credential verdict
changes. Consequently no function of those packets alone can reproduce
this check on every history.

[NativeCredentialPrivacy.disclosure](NativeCredentialPrivacy.lean)
characterizes equality of the final outputs for two histories, even with
different signer populations, layouts, policies and numbers of accounts.
Every profile in both histories must use the reviewed
[body decoder](BODY_CODEC.md) (`BodyCodec.decode`).
The acceptance bits must match. On acceptance the ordered physical
segments, nonempty posted calls with their principal events, and opening
readings must agree interval by interval. Two refusals both return
`none`. The observation excludes timing, intermediate verdicts, packets,
issuer replies and any earlier records already released. The physical
and financial data in an accepted record remain sensitive.

These are offline Lean checks. They require a complete, authentic
history and a faithful signer-side verdict. An omitted exposure or a
forged verdict is outside the proof. The generic example uses a
constant function to exercise the binding condition. The
[Ed25519 payment](ED25519.md) proves derivation and verification in
Lean for a separate, stricter audit. [The request extension](DIGESTS.md)
also computes the transaction, HTTP and argument digests. Correspondence with cryptographic
libraries and the deployed binary remains an external assumption.
The proof runner collects no user key material. Storage, memory erasure and transport protection require
separate guarantees.

## Assumptions and coverage limits

- The projection proofs concern explicit data flow at the selected output dictionaries. They treat the request payload, prepared transaction, public metadata, warnings, file identity including size and timestamps, public keys and flags as observable inputs. The flags can reveal whether credentials are present. The canonical request and transaction signatures are released deliberately. Basic auth is sent separately to the configured upstream. The private `auth-toml` and `curl` config modes intentionally output credentials.
- The signing model proves ordering for the extracted straight-line block under early failure. The checker matches the Python subprocess handoff and selected Rust comparisons and calls in source order. It assumes the executed binary implements that path and trusts parsing, serialization, transaction construction, key binding, fee validation, digests, simulation comparison, Ed25519 and clock reads. Correct configuration of the selected network and account, cryptographic security, freshness between samples, Torii behavior, final settlement and resistance to replay remain open.
- The tree noninterference theorem holds name and public-policy classifications fixed. Changing an authorization value can change whether it qualifies for the public exception. String rewriting in diagnostics, path redaction, plain-text fallbacks, malformed JSON and encoded or mislabelled secrets are outside the tree proof.
- The CLI and console echo proofs each cover a specific selection of credentials. The CLI assumes all relevant external token files are supplied. Fragments, transformations outside the specified encodings, accidental copies in public inputs, exception paths and skipped checks require separate analysis.
- [Conformance tests](../tests/test_privacy.py) exercise the original helpers, including both UIs and the shell redactor. They sample the correspondence between the recursive Lean models and production code. A general semantics-preserving translation of Python, JavaScript, Rust and shell remains open.
- The proofs give no confidentiality guarantee for on-chain data, account identifiers, public request fields, activity history or shared browser storage. A trusted browser, operator, selected upstream and host are assumed. Runtime isolation, external CLI arguments, file-system races, memory erasure, logs outside these projections, timing and other side channels remain outside the proof.
