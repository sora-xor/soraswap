# Compiled auction lot and first order

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionEntry](SoraSwap/AuctionEntry.lean) checks 188 additional words
of the local auction image. At the entry to `totals_at_tick`, word 5851,
the abstract caller supplies a tick, the two asset precisions, a result
pointer, a return link and saved registers.

| Words, inclusive | Checks |
| --- | --- |
| 5851–5924 | Save locations, argument tables, lot call, epoch and indexed first-order reads, present option |
| 6152–6159 | Missing option and jump to 5925 |
| 2462–2526 | Both unit calls, tick price, division rounding up to base precision, zero-lot comparison |
| 207–227 | Round the smallest ledger quantity up to one tick of either asset |
| 6265–6284 | After the published result, restore saved registers, stack and link |

The interpreter also executes the [tick price words](AUCTION_CROSSING.md)
at 5827–5850. It checks the two nested stack frames and all four combinations
of the lot comparison and first-index presence. The epoch is decoded as an
integer, encoded as a key and used with `EpochFirstOrderIndexById`.
A present first index of zero is distinct from an absent first index.
The latter reaches the [loop's rejection path](AUCTION_LOOP.md).

For a positive tick, `asset_unit`, `zero_branch` and `lot_exact` show how
the emitted ceiling operations produce the lot in base ticks. The zero
sentinel is used exactly when a single base tick is worth at least one
quote tick. Otherwise the lot is the smallest whole number of base ticks
worth at least one quote tick.

`initialized` proves that the resulting live registers and frame match
[AuctionGrid.entry](SoraSwap/AuctionGrid.lean). The successful result
also goes through the restored return path. `linked` gives the labelled
per-price result and `executes_iff` transfers the grid theorems to the
reader starting at 5851. `exact_result` includes failures.

## Conditions and controls

The proof assumes the specified three arguments, a valid call ABI, stable
storage, canonical decoding and fresh disjoint allocations. Numeric host
operations must implement the given rounding with representable values.
The proof verifies creation of the saved cells at entry and restoration
given those same cells after publication. Preservation across the intervening
loop remains a frame assumption. The host implementation, gas and complete
compiler equivalence remain outside this projection.

[The checker](../scripts/check_auction_entry.py) binds the words,
literals, callables, source and mapping to the image. [Offline controls](../tests/test_auction_entry.py)
cover precision extremes, values either side of a rounding threshold,
absent and present indexes, the integrated totals result and mutations
of every selected word.
