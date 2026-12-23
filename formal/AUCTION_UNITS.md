<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact auction amounts in ledger units

[AuctionUnits](SoraSwap/AuctionUnits.lean) evaluates the rounding steps
of [EpochAuction](../contracts/batch_amm/epoch_auction.ko) using integers
that count units of 10⁻²⁸. The [settlement model](SoraSwap/AuctionSettlement.lean)
counts ticks of each asset. One tick at precision `s` has
`10^(28-s)` ledger units. The proof covers every pair of optional scales,
including an absent scale defaulting to 28.

* `exact_price` proves the price in millionths is represented exactly.
  `smallest_eq` proves ceiling the smallest ledger amount to a specified
  precision returns exactly one tick of that asset.
* `size_eq` proves that rounding a quote tick divided by the price
  upward to base precision yields the modeled lot, including the zero
  sentinel for a single base tick. `lots_eq` checks the scale-zero count
  and the scale-28 multiplication back into an amount.
* `purchase_eq` and `value_eq` preserve the two distinct output
  precisions. `cap_eq` and `earlier_eq` give the capacity of the order
  and its entire prefix. Cancelled entries are skipped and previously
  settled entries still contribute.
* `allocation_eq` checks a proportional fill rounded down to base
  precision and then rounded down to whole lots. `delta_eq` computes
  the difference of the rounded allocations and the difference of their
  separately rounded quote values. Rounding the value of the difference
  can change the charge.
* `safe` uses the matched-volume bound for an active crossing to prove
  the price and side total positive, both differences nonnegative and the
  debit affordable. `paid` gives the exact assets and amounts credited
  to the owner for any admitted settlement with a positive deposit and
  distinct assets. It also preserves supply and unrelated balances.

[The settlement checker](../scripts/check_auction_settlement.py) compares
the contract helpers with the tick projection and pins the reviewed
ledger-unit equations. [Independent rational tests](../tests/test_auction_units.py)
exercise both directions, all 900 precision pairs and four prices for
7,200 cases. They include a cancelled order, a settled order and an
opposite-side order in the prefix.

These identities assume asset-aligned inputs, the indicated floor and
ceiling semantics, representable results and the stated ledger model.
The calculation uses unbounded natural numbers. The proof does not show
that arbitrary-size intermediates fit a particular host implementation.
The algebraic identities are total even at zero divisors in Lean.
The execution argument uses the positive-divisor proof on the active
branch and the full-refund rule on skipped orders.
