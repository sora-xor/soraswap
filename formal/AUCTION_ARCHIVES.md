<!-- SPDX-License-Identifier: Apache-2.0 -->
# Archived auction settlements in a shared vault

[AuctionArchives](SoraSwap/AuctionArchives.lean) models any finite collection
of closed books for one vault and one distinct asset pair. Requests carry
an order ID. Owners, clearing records and order offsets come from the
archive. A paid ID is retained globally. The settlement trace may alternate
among epochs in any order.

## Funding and selection

1. `start` treats the vault's opening balances as extras. `archive` takes a
   [reachable book](SoraSwap/AuctionBook.lean) funded from the current ledger
   and a successful [close](SoraSwap/AuctionClose.lean). Its active deposits
   add exactly the new outstanding base and quote amounts. The resulting
   invariant can be passed to another `archive` or to `journal`. This also
   permits closing another funded book between two settlement batches.
2. `Follows` requires increasing epoch IDs, nonoverlapping ordered index
   ranges, stable scales and a reserved name for every earlier order.
   `reserved` derives exclusion in the new book from submission, cancellation
   and slot reuse. `disjoint` and `routed` give a unique archive for a known
   order. `viaEpoch` equates selection with reading the stored epoch ID and
   finding its close record. `Keys` assumes those reads agree with every
   archived name and have no additional names in the modeled domain.
3. `dispatch` uses [AuctionScan.attempt](SoraSwap/AuctionScan.lean) for the
   selected unpaid order. `Faithful` requires the indexed rows at each
   payment state, including the status of earlier paid orders. `indexed`
   constructs such a reader from the closing books. `selected` recovers
   the exact clearing prefix and ledger operation proposal.

## Settlement guarantees

`Safe` equates the vault balance in each asset with its opening balance
plus all outstanding liabilities in ledger units. `debit` splits off one
order's claim from that sum before admission. Every other archive keeps
its original contribution. `covered` derives affordability without drawing
on opening funds. `advance` preserves the invariant and proves one or two
committed transfers. `rollback` covers a failed gate or transfer, including
a refused second leg. `replay` rules out any further proposal for a paid ID.

For any request list, `journal` checks execution against the atomic ledger.
Its report preserves supply and other assets, rules out decreases to
non-vault balances during settlement, and bounds the committed row count.
Every committed row has an entitled request, and every newly paid ID has
a matching request and row. The paid list has no duplicates. `paidOnce`
guarantees membership when an active order's owner makes a request with
[AuctionProgress.Grants](SoraSwap/AuctionProgress.lean). If every remaining
active order has such a request, `complete` restores both opening balances.

## Assumptions and checks

This extends the [single-epoch model](AUCTION.md). The contract's global
maps, archived close fields, authenticated identities, asset scales,
absolute offsets, representable arithmetic and atomic host execution must
agree with the projections. The model treats each new reachable book
through close as a batch. It does not model settling an older order during
the deposit and cancellation phase of an open book, unrelated vault
activity, delivery of requests, runtime grants or compiled execution.

[Kernel controls](../tests/test_auction_archives.py) build two funded books
with different ticks, manual and native close, and nonzero opening funds.
They check the six committed transfers, wrong callers, a refused refund,
missing indices, reused IDs, overlapping offsets, a misdirected epoch read and
duplicate requests. They also prove completion for arbitrary request lists
that include all four qualifying owner calls.

From the repository root, run

```sh
LEAN_NUM_THREADS=2 python3 -B tests/test_auction_archives.py
```
