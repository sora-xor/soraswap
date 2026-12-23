# Recovering payments without a proposed source path

A reviewer may know the request and the state used to price it, but
lack the list of source instructions that ran. The Lean model can
calculate all distinct payment batches consistent with those inputs.
It can also check a wallet spending limit without selecting a branch.
These calculations run privately and use no user signing key.

For a known sequence of committed nonempty payments,
[product-based recovery](BRANCH_RECOVERY.md) removes the need to supply
operation kinds. It uses additional product state for 18 writers.

## Which payments can be recovered

For a **successful source prediction**, fix the canonical request,
credential, network, directory, identifier and storage resolvers, writer
tables, price inputs and tick snapshot. Vary only the source path.
The generated `siteRecovery` theorem checks the following split for the
current [writer inventory](SoraSwap/PathInventory.lean).

| Writers | Evidence sufficient to recover the whole ordered payment batch |
| ---: | --- |
| 10 | The fixed inputs suffice for three direct and three routed DLMM swaps, three n3x methods and the native TWAMM tick. Their quotes determine the entire batch. |
| 62 | The fixed inputs and the ordered operation kinds identify one source path. |
| 15 | Some sequences of kinds admit several paths. Recovery still succeeds if the successful predictions for that sequence agree. Otherwise the reviewer needs more evidence. |

Here a kind is transfer, mint, burn or registration. An ordered payment
also includes the specific asset, accounts and operands. The 15 writers
span the epoch auction, pool liquidity, intents, launchpad, options and
perpetuals. Their individual sequences and multiplicities appear in
[SiteInventory](SoraSwap/SiteInventory.lean), along with paths whose
whole quotes already determine the answer.

[SiteCandidates.range](SoraSwap/SiteCandidates.lean) proves both
directions. A batch occurs in the result exactly when
[SourceBatch.predict](SOURCE_REPLAY.md) produces it for some choice of
the path function. The calculation receives neither proposed instructions
nor that function. It restores the request, checks it against the writer
ABI, prices possible paths, checks operand alignment and removes duplicates.
[SiteAgreement](SoraSwap/SiteAgreement.lean) provides two decisions.

* `recover` returns the unique batch among all successful predictions.
* `reconstruct` first filters by the ordered operation kinds. When one
  successful prediction is known, refusal means another successful
  prediction has the same kinds and different payments.

Both return `none` for no match or several distinct answers.
`some []` identifies a unique empty payment batch. The
[wallet receipt proof](NativePathPayment.lean) includes
[SiteRecovery.Evidence](SoraSwap/SiteRecovery.lean) for the very same
signed request, committed batch and ticket as each released debit or
credit. This lets a reviewer check membership, agreement where guaranteed,
and the ceiling on the amount without adding those details to the reply.

## Checking source paths

A site records the helper call stack, instruction index and operation
kind. [SiteMachine](SoraSwap/SiteMachine.lean) interprets the projected
control flow, including rejection, loops, breaks and early returns. Its
parser can record sites or consume a queue. Lean proves both modes
against the same successful-path relation.

The kernel evaluates `siteCensus` on the generated routes. For 369 methods
including 86 writers there are 707 distinct successful site sequences.
Grouping by method and ordered kinds gives 433 groups with a unique path
and 51 with multiple paths. The latter involve 24 methods.
[SiteCensus](SoraSwap/SiteCensus.lean) connects each count to distinct
witnesses and characterizes membership of the complete ambiguity list.

The remaining method is the 64-round TWAMM tick. Enumerating every
combination of branches is unnecessary. [SiteTick.exact](SoraSwap/SiteTick.lean)
checks the prepared payments in groups of four, tags each leg and
consumes the indexed queue against the projected body. It accepts
exactly when there is a successful path with aligned operands and leg
labels. The proof includes empty ticks and incomplete groups.
[Path counts](PATH_COUNTS.md) describe the difference between a possible
control-flow length and a fully priced tick.

## Replaying committed requests

[SiteReplay](SoraSwap/SiteReplay.lean) takes an opening ledger and the
ordered credential and request pairs for **nonempty committed batches**.
It needs no proposed paths, operation kinds or payment lists. It rejects
duplicate pairs and tries each nonempty prediction at the current ledger
state. A failed batch drops the entire alternative. The next request
starts from the previous batch's closing state.

The `exact` theorem characterizes the surviving histories. Every one
has a single choice of the path function that predicts all its batches
and passes the ledger's funding, registration and policy checks in order.
Every history satisfying these conditions with distinct request pairs
occurs in the result. As in [source replay](SOURCE_REPLAY.md), offline
ledger checks assume the original execution has already checked grants.
The computation can grow exponentially with the number of ambiguous
requests. It is an offline specification.

[SiteJournal](SoraSwap/SiteJournal.lean) proves that the original batches
survive at every cut of an audited history. If only one history survives,
its flattened operations equal the posted journal in order, including
multiplicities, and replay recovers the exact closing ledger. Refusal
on audited input means a different history survived too.

[SiteQuoted.complete](SoraSwap/SiteQuoted.lean) proves that an audited
history made entirely of the ten whole-quote methods always has a unique
payment history. The generated `recoveredHub` proof uses the full route
table and three synthetic n3x requests. It reconstructs the deposit,
redemption and fee payment, the closing ledger and two statements.
The user's n3x balance starts and ends at zero, with 36 units received
and 36 paid. The treasury receives three units of the third reserve asset.

## Wallet statements and key protection

[SiteStatement](SoraSwap/SiteStatement.lean) compares gross amounts for
one wallet and asset across all surviving histories. On audited input
the calculation returns the actual debits, credits and closing balance
exactly when every history agrees on the two gross amounts. Otherwise
it withholds the statement. This permits agreement on one wallet even
when unrelated transfers differ.

The `disclosure` theorem accounts for the refusal signal. Equal responses
mean both checks withheld a statement or both returned the same gross
amounts and had the same opening balance. The opening balance can be
deduced from a returned statement. This offline calculation requires
private access to the opening ledger. The [signed reader](STATEMENT_READER.md)
has its own authorization and nonce checks.

For any prefix, `protectedPrefix` assumes the source audit, coherent
credential aliases and the full shared safety check. Every contributing
request then has a signed origin. At every observation cutoff in the
**full** modeled history, even after combining aliases, the observer
cannot derive that credential's private key or sign arbitrary messages.
The proof uses the [shared observer model](SoraSwap/SharedSafety.lean).
It does not certify a live key store or host.

## Spending limits and private inputs

[SiteBounds](SoraSwap/SiteBounds.lean) computes the maximum for one
asset and one nonnegative measure, such as the gross debit to a wallet.
`within` requires a successful prediction and checks **every** successful
alternative against the limit. A missing prediction fails even at a
generous limit. The separate accounting total assigns zero to a request
with no prediction. For a fixed asset and measure, one choice of path
function attains all request maxima simultaneously. Thus their sum is
the least uniform upper bound on the source estimator. Different assets
or measures may attain their maxima on different paths.

For an [audited history](SOURCE_REPLAY.md#correctness-and-authorization),
[SiteBudget](SoraSwap/SiteBudget.lean) proves at every prefix that gross
posted debits plus the maxima for all unconsumed requests stay within
the total for the deduplicated request book. A cap on that total bounds
gross debits and implies that opening balance plus credits is at most
current balance plus the cap. These bounds apply to a fixed input
environment. Changing the storage evidence or quote can change them.

[SiteScope](SoraSwap/SiteScope.lean) restricts the directory and price
inputs to the selected credential and request. It masks indexed
`observed` and `amountAt` reads at other addresses, other tickets' keys
or requests, and positions outside every successful path of the method.
This preserves the candidate set, reconstruction, maximum and limit
decision. The shared identifier mappings, unindexed configuration and
selected request remain trusted private inputs.

**Keep limit decisions private.** The `disclosure` theorem shows that two
contexts give the same answer at every limit exactly when their optional
maxima agree. The first accepted limit is the maximum, and a zero
limit distinguishes a missing prediction from a maximum of zero. This
is a characterization of all thresholds, with no claim about how many
queries an observer actually receives.

## Reproducing and interpreting the checks

Run `python3 scripts/check_path_sites.py` to compare the reviewed inventory
with a fresh projection of the Kotodama sources. Run `make verify-lean`
for the generated certificates, checks on the reviewed statements and
[regression cases](../tests/test_path_sites.py). The bytecode lane also
joins the generated proofs to the [image comparison](IMAGE_EVIDENCE.md).

[SiteExamples](SoraSwap/SiteExamples.lean) uses synthetic signing fixtures
and one projected rule at a time. For a pool `seed_bin` request with
zero base and six quote units, the model predicts both transfers, either
transfer alone, or neither. A single transfer is ambiguous. Ledger
admission rules out a zero transfer, so every admitted nonempty batch is
the six-unit quote transfer. The posted example attains the quote debit
maximum and the limit one atomic unit lower fails. A cover reserve
request recovers one transfer without supplying kinds. An empty request
body yields no prediction and fails the limit check.

[Ledger examples](SoraSwap/SiteReplayExamples.lean) reconstruct that
same deposit and both wallet totals, reject a balance short by one
atomic unit and reject a repeated request. An idle account still gets
a zero-activity statement. [Two synthetic TWAMM fills](SoraSwap/SiteTickExamples.lean)
exercise the projected tick with the generated bindings. Reordered
fills reach the same closing ledger but fail slot alignment. Increasing
the output on both paired legs passes alignment, while full pricing
excludes the changed batch.

A projected choice can include a branch whose concrete predicate would
fail. Even a unique prediction establishes neither signature validity
nor permission to spend. Those require the separate [signing and payment
checks](STATEMENT_READER.md) and faithful execution evidence. These
theorems do not establish completeness of live captures, runtime key
custody, compiler correctness or the native SCCP settlement binding.
