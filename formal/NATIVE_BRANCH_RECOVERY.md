# Recovering payments from a checked native history

For the 87 [asset writers](BRANCH_RECOVERY.md), the reader can recover
the committed nonempty batches without keeping a separate product
snapshot for every request. It can use the opening product state or
native events. Both methods require the ordered pairs of credential
index and complete canonical request, the retained source inputs below
and independent evidence of execution.

## Using the opening product state

[NativeBranchReplay.fromOpening](NativeBranchReplay.lean) proves exactly
when the [opening state reader](NativeBranchBooks.lean) recovers the
posted payments, assuming source review and product continuity.

* For liquidity, auction, local bridge, sale, seeding, options and perps,
  the reader starts with the corresponding configuration and opening
  book. It computes the next book after each payment. In particular,
  [liquidity replay](SoraSwap/BranchLiquidity.lean) accounts for swaps
  and routed swaps interleaved with liquidity edits.
* The swaps, vault, cover, farm, referral, escrow, services, margin,
  redemption and TWAMM windows only admit calls with direct recovery.
* An n3x hub window can include unrelated calls. This reader recovers
  its posted payments exactly when every posted call has direct recovery.
  The native event method below also covers mixed hub windows.

Continuity is a premise about the audited history. An arbitrary opening
snapshot and a list of successful requests cannot establish it.

## Using the native event groups

[NativeBranchGroups](NativeBranchGroups.lean) aligns each committed
payment batch with a nonempty group of native principal events.
[Extraction](NativeBranchCapture.lean) compares each complete group
against the predicted translations of distinct nonempty source
alternatives. It checks the order and all fields even when only one
alternative exists. The proof uses the fixed native layout, including
distinct asset definitions and distinct account and scope pairs within
a definition.

For a single alternative the reader consumes no choice. For several
alternatives it consumes one zero-based index into their ordered list.
[BranchIndex](SoraSwap/BranchIndex.lean) and
[BranchTape](SoraSwap/BranchTape.lean) prove inversion and uniqueness.
The reader rejects empty candidate sets, repeated credential and request
pairs, missing or surplus choices and out-of-range indices. The number
of indices is bounded by the **number of calls** to the 18 writers that
can need product state. One writer may occur many times. This bound
counts natural numbers, without assuming a byte encoding.

[BranchTape.range](SoraSwap/BranchTape.lean) describes what ledger replay
alone accepts. It ranges over histories consistent with the projected
source alternatives and the ledger. For example, the
[two-request fixture](SoraSwap/BranchTapeExamples.lean) starts with two
base units and six quote units. A projected DLMM seed precedes a
one-unit base deposit to the cover reserve.

| Private choices | Seed transfers | Payer's final base | Payer's final quote |
| --- | --- | ---: | ---: |
| `[0]` | One base, then six quote | 0 | 0 |
| `[1]` | One base | 0 | 6 |
| `[2]` | Six quote | 1 | 0 |

All three histories pass this synthetic ledger check. Only independent
evidence can identify the executed history. In the
[signed reserve fixture](NativeBranchExample.lean) the sole transfer is
forced and the reader rejects even one extra choice.

## Using a flat native log

[NativeBranchStream](NativeBranchStream.lean) accepts the event log
without request separators. The [event filter](NativePhysicalTrace.lean)
keeps positive moves, burns and mints, plus definitions, retirements and
relocations. It drops account events and zero amounts. The checked
capture and fee conditions establish that the retained sequence is
exactly the translated principal operations. Filtering a log on its
own cannot establish that correspondence.

* `recover` returns the ordered operations once a complete grouping fits.
  All compatible groupings give the same movements under the fixed layout.
  The opening ledger then suffices for full replay. A wallet's opening
  balance suffices for its whole-window statement.
* `read` also identifies each request's batch. `rank` uses the checked
  groups to resolve only the choices left open by the flat stream.
  The code is unique for the actual batches and empty exactly when
  their grouping is forced. It consumes at most as many indices as
  the grouped reader's choice list. Keep the two formats separate.

[NativeBranchAttribution](NativeBranchAttribution.lean) proves that the
event counts possible after a given request prefix include the actual
count. If only one count fits, every split of the full log at that
principal count replays to a native ledger matching the prefix ledger.
Replaying the remainder reaches the final native ledger. Several splits
can have the same count because the filter skips auxiliary events.

[NativeBranchStatement](NativeBranchStatement.lean) can answer a wallet
query even when several counts fit. For a checked history it returns
the actual gross debits, credits and closing balance exactly when all
groupings agree on both gross amounts for that wallet and asset.
See the [ambiguous seed example](BRANCH_RECOVERY.md#attributing-a-flat-stream-to-requests).
The returned figures reveal the opening balance as well.

## Authorizing an aggregate statement

[NativeBranchAccess](NativeBranchAccess.lean) uses the checked flat log
to answer one question about the whole interval. How much did the
enrolled wallet pay and receive, and what was its balance at the end?
The server supplies the opening native ledger. The reader cannot select
a prefix or provide grouping hints through the signed request.

The generated `nativeBranchAccess` theorem requires the same audit as
`nativeBranchStream`. On a valid interval, a statement is returned
exactly for an approved ticket with a unique eligible wallet plan.
The proof ties the closing amount to the final native ledger and the
two gross amounts to the committed journal. The server must check the
audit before offering this view. A feasible partition alone cannot
authenticate the log, the selected plans or the opening ledger.

The [signed reserve example](NativeBranchAccessExample.lean) uses
distinct audiences for the detailed and aggregate readers. The detailed
request and its signature copied to the aggregate context both fail.
The properly signed request yields one debit, zero credits and an empty
closing wallet. Repeating it fails. Duplicating the wallet plan also
prevents selection. See [the permission assumptions](PRIVACY.md#aggregate-statements-from-a-flat-log).

## What the native and image proofs add

[NativeBranchReplay.verified](NativeBranchReplay.lean) starts with a
matching opening ledger, a valid initial window, coherent credential
aliases, the canonical decoder, safe scaling and budget, a native store
chain, the accepted constrained audit and hook evidence. The audit
still needs its original authorization, path, product and execution
inputs. With these premises, extraction succeeds and the reader
reconstructs the actual payments and final ledger.
[NativeBranchProof.verified](NativeBranchProof.lean) carries the same
audit and symbolic key protection through the flat-log calculation,
including the attribution and statement results at every history split.

For the grouped reader, [BranchArchive](SoraSwap/BranchArchive.lean)
computes how many choices a prefix consumes from its requests and
source inputs. The prefix gives the exact intermediate ledger, gross
debits, gross credits and closing balances. The remaining choices replay
the suffix starting at that ledger. The proof retains the original
spend limits and [symbolic key protection](PRIVACY.md#symbolic-signature-and-key-security)
for the credentials of committed requests over the entire history.

With [image evidence](IMAGE_EVIDENCE.md),
[NativeBranchOrigin](NativeBranchOrigin.lean) isolates the unique choices
for each request using the widths of the preceding requests and the
request itself. From the ledger immediately before that invocation,
this slice replays exactly its operations to its closing ledger.
The same invocation has a signed image receipt and a native trace
position for every operation, even for repeated identical transfers.

## What stays private

The offline reader needs no signing key, proposed payments, paths,
approvals or per-call product snapshots. Keep the network, source tables,
identifier bindings and unindexed configuration fixed. For each request
retain the credential account and submitted target, applicable price
inputs and indexed reads at possible payment positions across matching
tickets. Full ledger replay also needs the opening ledger. A wallet
statement uses the wallet's opening balance.

[BranchOrder](SoraSwap/BranchOrder.lean) and
[BranchReader](SoraSwap/BranchReader.lean) prove that changes outside
the retained inputs preserve the order of alternatives, extraction,
replay and wallet results, including failures. The wallet calculation
can mask each request separately.

**Protect the choices as payment history.** For the grouped reader,
with fixed requests and retained context, two successful reads have
equal choices exactly when their ordered payment batches agree. With
the same layout, this also characterizes equality of the grouped
principal events. For [ranks from a flat log](SoraSwap/BranchPartition.lean),
the same equivalence requires fixing the filtered stream as well.
These results say nothing about equality of auxiliary events, labels
or the entire raw audit record. Neither format authenticates a choice
or grants spending authority.

## Reproduction and limits

Run `make verify-lean` for the Lean checks and `make verify-lean-bytecode`
for the compiled comparison workflow. The
[asset checker](../scripts/check_asset_access.py) instantiates
`nativeBranchInputs`, `nativeBranchReplay` and `nativeBranchExample`.
It also instantiates `nativeBranchStream` and
[`nativeBranchStreamExample`](NativeBranchStreamExample.lean). The signed
reserve example checks both wallets, recovers the transfer with no rank
and rejects a surplus rank or an extra copy of the transfer.
The [image checker](../scripts/check_image_evidence.py) adds
`branchImages` and, for an accepted observation, `observedBranches`.

For the underlying partition and rank tests, run
`python3 -B -m unittest discover -s tests -p 'test_payment_partition.py' -v`
from the repository root.

These results assume faithful capture of execution and metadata. They
do not establish compiler or VM equivalence, live key custody, protection
against memory or timing leaks, or the native SCCP settlement binding.
An offline example cannot establish which images a live chain runs.
