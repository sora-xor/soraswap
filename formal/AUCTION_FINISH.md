# Compiled auction price selection after the sweep

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionFinish](SoraSwap/AuctionFinish.lean) interprets 154 words of the
local `compute_clearing` image after the sweep. Word 1121 receives the
winning record in the 304-byte frame. The record holds the first and last
winning prices, matched volume, imbalance and cached bids and asks from
the first winner.

| Words, inclusive | Behavior |
| --- | --- |
| 1121–1137 | Compare best volume with quantity zero and publish the empty result |
| 1324–1354 | Subtract endpoint prices, divide by grid spacing and then by two, test for a positive result |
| 1355–1391 | Form the midpoint, pass both scales to `totals_at_tick` at 5851, reload three results |
| 1392–1430 | Check volume, then call `quantity_distance` at 3611 and check imbalance |
| 1431–1444 | Reload the first winner and its stored totals on fallback |
| 1470–1485 | Restore the link, registers and stack and return the four-field table |

## What Lean checks

The interpreter follows both outcomes of every data-dependent comparison.
The `shape` theorem checks the resulting decision tree, including when
calls occur and which symbolic values reach the output. The totals call
is a node whose continuation runs only on success. A failed midpoint
observation propagates the original cause. A midpoint with matching
volume **and** imbalance supplies its own bid and ask totals. On either
mismatch the result uses the first winner's cached pair.

`linked` identifies the interpreted result with
[AuctionErrors.Projection.finish](SoraSwap/AuctionErrors.lean) for any
abstract reader, grid and record. The instructions use signed differences
and division toward zero. The proof relates these to natural arithmetic
even for reversed endpoints, where the positive-step guard fails.
`interior` and `reader_eq` show that with positive spacing the reader need
only agree on strictly interior prices aligned to the first endpoint.

## Correspondence limits

The input record, scales, caller's result pointer, saved registers and
return link are supplied at the sweep exit. The proof assumes a stable
positive grid spacing, successful host reads and decoding, representable
arithmetic and valid stack and result memory. Lean totalizes division by
zero. No behavior of a host division by zero follows from the theorem.

The call summaries assume the [per-price reader](AUCTION_CROSSING.md)
and absolute bid/ask distance, correct call frames and preservation of
callee-saved registers. The model checks the call sites and return table
under those assumptions. The compiler, host implementation, gas and
whole-entrypoint equivalence remain outside this proof.

[The checker](../scripts/check_auction_finish.py) validates the image,
callables, literals, code, exact source and compiler spans. The
[controls](../tests/test_auction_finish.py) include empty, odd and even
intervals, failed reads, each tie condition, fresh versus cached pairs,
and changes to every selected instruction.
