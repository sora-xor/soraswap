<!-- SPDX-License-Identifier: Apache-2.0 -->
# Closing an epoch over several calls

A full book of 64 orders on a grid of 64 prices does not fit the heap or
the gas of one call. [EpochAuction](../contracts/batch_amm/epoch_auction.ko)
therefore searches for the clearing price in parts.
[AuctionResume](SoraSwap/AuctionResume.lean) proves that this changes only
how many calls a close takes. It does not change the result.

## What one call does

`configure_epoch` places the search at the lowest price. A due call
evaluates the next price, or the next two if the epoch has at most 32 rows.
Canceled orders leave a row, so they count. The call reads each row from
storage. It then stores its place, the first and last best price and the
totals of the best one. The epoch stays active. The call after the last
price tests the midpoint, writes the epoch and, on the native path,
disables the trigger.

## What is proved

* `due`: a call never fails on a reachable book. It stores a strictly later
  place, or it closes the epoch with the result of one uninterrupted
  search. An unfinished call leaves the epoch, its archive and all balances
  alone.
* `closes`: the number of searching calls is at most the number of prices
  divided by the prices of one call, rounded up. The next call closes the
  epoch with the optimum, for every grid, every reachable book and any mix
  of the trigger and other callers.
* `always` and `quickly`: this is at most 65 calls, or 33 with at most 32
  rows.
* `refines`: a call reads the same totals as the uninterrupted search
  whenever that search can read its rows. It does not read the owner of an
  order, so a missing owner cannot block a close.
* `frozen`: no order can enter, leave or change between two calls. Both
  submission and cancellation reject from the deadline on.
* `written` and `reserves`: whichever call writes the epoch, the vault
  covers every payout of it, after any prefix of settlements.
* `fails`: the exact list of errors, in the order of the checks. A missing
  row always names the first one. The closing call reads the rows only if
  there is a midpoint to test.

[The source checker](../scripts/check_auction_resume.py) compares the
contract functions with the Lean projection. It rejects a different work
limit, a reset or skipped place, a midpoint test before the end, and a
close or a disabled trigger before the last price.

[The instruction proof](CODE_C10.md#closing-the-epoch) executes the decoded
words of both entrypoints and shows that each compiled call has the result
of this model. `closes`, `always` and `quickly` therefore also hold for the
checked image.

## Limits

The model counts calls. It does not count gas or heap. The earlier contract
satisfied its proofs too, although a close with about five orders on the
bootstrap grid ran out of memory every time and its deposits stayed locked.
The evidence that a call fits is the contract suite
[`epoch_auction_close_memory_regressions`](../tests/kotodama/epoch_auction_close_memory_regressions.test.ko),
which closes a full book on a full grid with the real heap limit.

The proof assumes faithful table reads and scales, representable
arithmetic, block heights that do not decrease and atomic calls.
[AuctionTotals](AUCTION_TOTALS.md), [AuctionErrors](AUCTION_ERRORS.md) and
[AuctionClose](AUCTION.md) describe the uninterrupted search, which is the
reference here. [AuctionLoop](AUCTION_LOOP.md) and the other
[baseline image proofs](baseline/README.md) concern the earlier contract.

```sh
python3 scripts/check_auction_resume.py
(cd formal && lake build SoraSwap.AuctionResume)
python3 -B -m unittest discover -s tests -p 'test_auction_resume.py' -v
```
