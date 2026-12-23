# Epoch auction indexed clearing

[AuctionTotals](SoraSwap/AuctionTotals.lean) models the two loops behind
both close entrypoints in [EpochAuction](../contracts/batch_amm/epoch_auction.ko).
It starts from the same [index table](SoraSwap/AuctionScan.lean) used for
settlement. Order amounts count whole ticks of the deposited asset.
This is the search without interruption. The contract runs it over several
calls, and [AuctionResume](AUCTION_RESUME.md) proves the same result.

## Which reads are required

`due_ok` characterizes the read failures of an active, due invocation
with ordered grid endpoints, for either entrypoint and arbitrary table
contents. If the active count is zero, close writes a zero result without
consulting the table. Otherwise the first index must exist. Every position
from that first index up to the earlier of `NextOrderIndex` and first + 64,
exclusive, must have a name. Only rows with status 1 require an owner and a
stored epoch. A foreign stored epoch excludes that order from the totals.
It does not reject the close. The required lookup range is independent of
the price. For a malformed slice with more than 64 positions the loop
ignores the rest. The [book proof](SoraSwap/AuctionBook.lean) excludes such
a slice in its reachable histories.

## From table reads to reserves

* `summed` shows that each bounded scan of an indexed, reachable book
  returns exactly the crossing bid and ask capacities and their minimum.
* `computed` checks the physical tick loop with both stopping tests,
  updates on volume and imbalance, retained first and last winners, and
  optional recomputation at the lower midpoint. The result agrees with
  [AuctionClose](SoraSwap/AuctionClose.lean), including zero volume and a
  losing midpoint.
* `closed` covers the manual and native deadline, write and disable
  decisions. `from_book` instantiates it with the table constructed from
  a reachable book. `reserves` applies the ledger history proof using
  this operational close as its premise. See [AUCTION.md](AUCTION.md)
  for the precise balance and history scope.

`substitute_totals` applies even to malformed tables on a legal grid.
A pure helper on the same snapshot can replace the entire per-price scan
provided it returns the same triple or failure at every grid price. The
proof bounds both endpoints of every positive winner and the optional
midpoint. Agreement outside the grid is unnecessary.

## Scope and controls

The model assumes the correct snapshot and field decoding, valid asset
scales, successful definition queries, representable arithmetic, faithful
rounding and an admitted invocation. Missing or unusable storage reads
are modeled as specified above. The result distinguishes rejection from
success. [AuctionErrors](AUCTION_ERRORS.md) separately tracks the fault
labels of failed reads. Gas exhaustion and host failures remain outside
these models. A bytecode comparison needs separate evidence for those
observable outcomes, the actual callable and ABI, and absence of effects
before using a helper replacement. These Lean results do not discharge
the [bytecode comparisons](BYTECODE.md).

[The source checker](../scripts/check_auction_totals.py) reuses the
reviewed token checks for configuration, slot allocation, both bounded
loops, the close paths and settlement arithmetic. It pins the additional
Lean equations for the operational loops, table representation and
indexed reads. Translation from contract tokens to Lean remains a manual
review. [The tests](../tests/test_auction_totals.py) check missing and
foreign rows, both sides of the 64-row limit, short circuits, midpoint
retention and replacement. They compare physical clearing and close
effects to an independent fraction calculation and reject mutations to
source and model.
