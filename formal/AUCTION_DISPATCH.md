<!-- SPDX-License-Identifier: Apache-2.0 -->
# Auction close from entry to settlement

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionDispatch](SoraSwap/AuctionDispatch.lean) verifies the manual and
native close paths in the local baseline image. [AuctionCommit](SoraSwap/AuctionCommit.lean)
follows the resulting writes through later closures and recovery of the
settlement amounts. These are proofs about partial interpreters and
mathematical models with the assumptions below.

## Entry and trigger

The interpreter checks the 247 words in the active guard, manual and
native wrappers, implementation and trigger name helper, plus the shared
abort sequence in [AuctionReads](AUCTION_READS.md). It traces state reads,
height, clearing, the arguments to storage, and the trigger call. On a
normal return it also checks the result buffer, stack and saved registers.
The `paths` theorem checks all 32 combinations of entrypoint, active status,
time comparison, order count and clearing outcome.

| First applicable condition | Manual close | Native close |
| --- | --- | --- |
| Status differs from 1 | Error 7 | Disable the close trigger |
| Block height below deadline | Error 8 | Return with the trigger still active |
| Active order count zero | Close with zero tick and amounts | Same write, then disable |
| Clearing failed | Propagate the first failure | Propagate it without disabling |
| Clearing succeeded | Write tick, volume, bids, asks and block height | Same write, then disable |

At equality the deadline has arrived. Neither early exit nor the empty
book queries the asset definitions. Native close checks status again after
a successful call to the private implementation. Its trigger argument
is the published name `soraswap_epoch_auction_close` and the disabled flag.

## Scale loads and calculations

[AuctionScales](SoraSwap/AuctionScales.lean) interprets words 1003–1058
and 160–206. The base definition is requested first. A missing definition
stops processing with error 35. Inside a present definition the numeric
scale is an optional field at byte offset 48. The metadata field at offset
56 is distinct. A missing scale defaults to 28 and an explicit zero stays
zero. The two saved values are passed in base, quote order. The proof
covers every scale representable by the model, from 0 through 28.

The [order-loop entry](AUCTION_ENTRY.md), [row reads](AUCTION_READS.md),
[crossing and capacity](AUCTION_CROSSING.md), [outer scan](AUCTION_SWEEP.md)
and [midpoint check](AUCTION_FINISH.md) supply the clearing result. On a
legal grid, `result` gives equivalence with the ordered source model.
`first_fault` characterizes the exact [first failing check](AUCTION_ERRORS.md)
even when the index or a required order field is missing. For a reachable,
indexed book with both definitions present, `written` identifies the
unique result when the close is due. It includes the actual block height
and the native flag.

## Storage and payments

The [persistence interpreter](AUCTION_PERSIST.md) sets status to 2.
`AuctionCommit.positive` derives a positive epoch ID by induction from
configuration and the submit and cancel rules. Thus the projected call
updates six current fields and archives five of them. `stored` proves that
reading this archive after any list of closures with different IDs
recovers the original selected epoch when supplied its two scales.
Reclosing the same ID can replace it. `no_write` preserves the store on
rejection or a successful action without a close.

`settlement` uses that recovered record for a payment history. After
any prefix, the vault holds the original balances plus the outstanding
amounts. The remaining live count plus the number paid is the original
active count. Once all are paid both vault balances return to their
original values and no slot remains active. [Ledger-unit rounding](AUCTION_UNITS.md) connects the computed fill to the owner’s exact credit and refund. The history starts from
the locked ledger for this book. Interleaved ledger activity of other
books has its own [shared-vault model](AUCTION_ARCHIVES.md).

## Checking and assumptions

[The coverage audit](AUCTION_COVERAGE.md) accounts for all 2,091 words in the
20 compiled functions reached by the two entrypoints. For any sequence of
reads projected from the table, [AuctionStable](SoraSwap/AuctionStable.lean)
proves that changing all 24 omitted fallback instructions leaves the
result unchanged.

The [dispatch checker](../scripts/check_auction_dispatch.py) and
[scale checker](../scripts/check_auction_scales.py) check the words,
literals, callable signatures, frame sizes, code and source locations,
and the reviewed definitions. The latter also checks the field list in
the selected Iroha checkout. [Dispatch tests](../tests/test_auction_dispatch.py)
compare the traces to an independent case table.
[Scale tests](../tests/test_auction_scales.py) exercise 144 combinations
of definition presence and optional scale. Both suites mutate every
selected instruction and check rejection of changed bindings.

The model starts after authorization. It assumes consistent typed reads
and read-your-writes, canonical codecs, distinct storage paths and
valid handles, preserved frames at the private call boundaries, adequate
resources and representable arithmetic. Applying the projected journal
assumes successful atomic commit, with no effects on rejection. The
trigger model concerns the requested change, excluding external scheduler
behavior. The host, compiler, instruction extraction, actual permissions
and deployed image remain trusted. The [strict bytecode gate](BYTECODE.md)
independently requires whole-function comparison.
