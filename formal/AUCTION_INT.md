<!-- SPDX-License-Identifier: Apache-2.0 -->
# Checked auction integers

[AuctionInt](SoraSwap/AuctionInt.lean) checks the signed integer operations
in the [epoch auction](../contracts/batch_amm/epoch_auction.ko). The interval
is `−2^511` through `2^511 − 1`, inclusive. The `cast` theorem relates the
nonnegative index check to the signed check. Prices in the finish tree use
signed subtraction and two separate divisions toward zero.

## Closing and settling orders

For a [reachable book](AUCTION.md) and its indexed snapshot, `winner` needs
only three integer-width assumptions. The stored upper tick, tick step and
exclusive next order index must fit. No extra headroom above any of them is
needed at close.

* `rows_exact` checks the [inner loop](AUCTION_LOOP.md) before the stop
  comparison. Starting with `first ≤ stop`, a successful continuation has
  `first + offset < stop`. The next address therefore fits even on the
  iteration that breaks at equality. At offset 64 there is no address
  addition. The offset increment is bounded by 64.
* `sweep_exact` proves that a legal aligned grid leaves at least one whole
  step before every continuing iteration. The [outer sweep](AUCTION_SWEEP.md)
  exits at the upper tick without adding another step. The proof follows
  the actual ranking update. A new winner sets both endpoints, a tie changes
  only the last, and a zero-volume tie can leave the first at zero.
* `prices_exact` and `finish_exact` check the [finish instruction tree](AUCTION_FINISH.md).
  The first endpoint is at most the last, which is at most the upper tick.
  The difference bounds both quotients. Multiplying the half-step count by
  the spacing cannot exceed the difference, so adding the first price
  gives at most the last price. The spacing and the second divisor are positive.
* `exact_result` and `linked` prove agreement with the nominal-fault
  projection and `AuctionGrid.Executes`. The outer `none` means an arithmetic
  check failed. An inner `Except.error` preserves the original read fault.
  Agreement holds even with missing rows or malformed sides, provided any
  loaded first index is at most the representable stop and the grid is legal
  with representable upper tick and step.
* `settlement` covers the separate `capacity_before_order` scan for a live
  target after prior settlements. The prefix cannot pass the target's slot.
  This bounds the address of the target itself and every earlier read, and
  yields the same prior capacity as [AuctionScan](SoraSwap/AuctionScan.lean).

## Opening, submitting and cancelling

`configuration` uses the positive lower tick to bound the subtraction,
remainder, quotient and final addition of one in the tick-count guard,
even if the count is later rejected. `limit_tick` bounds the subtraction and
remainder for an order within the configured price interval. The count
and free-stack checks use the live order count plus the number of vacancies,
which equals the number of physical rows and is at most 64.

Under representable grid inputs, `checked_iff` characterizes committed book
histories with all these integer checks. They are exactly the reachable
book histories whose final exclusive next index fits. This follows because
fresh inserts increase the index by one, while reuse and cancellation leave
it unchanged. `append_iff` identifies the remaining limit on a proposed
submission. If the global next index is already at the maximum, only a
reused slot avoids overflow. A per-epoch order cap alone cannot guarantee
room for another fresh index.

## Scope and reproduction

The proof refines the existing source and instruction projections. It relies
on their storage, frame, scale and host assumptions, including stable grid
reads and a faithful nonnegative representation of stored counts and prices.
It does not establish the implementation of host arithmetic, representability
of decimal conversion or quantity arithmetic, gas sufficiency, or a global
bound on the number of future epochs. The book history covers committed
transitions. Actual rollback on host failure remains an execution assumption.

Run `python3 -B -m unittest discover -s tests -p 'test_auction_int.py'` at the
repository root. The [offline tests](../tests/test_auction_int.py) exercise
both signed endpoints, malformed arithmetic inputs, a 64-tick sweep at the
maximum, early breaks, failure preservation, and a synthetic history where
cancellation allows reuse but the next fresh append exceeds the range.
