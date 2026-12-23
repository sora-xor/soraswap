# Epoch auction close failures

[AuctionErrors](SoraSwap/AuctionErrors.lean) refines the two close paths in
[EpochAuction](../contracts/batch_amm/epoch_auction.ko) and the successful
actions of [AuctionTotals](AUCTION_TOTALS.md). `nominal_error` characterizes
every modeled rejection on ordered grid endpoints. `unique_code` proves
that the five reported labels have distinct numerical codes. The internal
`Cause` records which read failed, including its index and order id where
available. `report` erases this information before returning a nominal error.
[AuctionResume](AUCTION_RESUME.md) gives the errors of a close that spans
several calls.

| First applicable condition | Direct close | Native close |
| --- | --- | --- |
| Status differs from 1 | `EpochNotActive` (7) | Disable the trigger without writing a close |
| Current block precedes the deadline | `EpochNotClosed` (8) | Return without a write or disable |
| Active count is zero | Write zero clearing values | Write zero values and disable |
| Base definition, then quote definition, is absent | `AssetDefinitionMissing` (35) | Same |
| First order index is missing | `OrderIndexCorrupt` (28) | Same |
| First faulty row lacks an indexed order name | `OrderIndexCorrupt` (28) | Same |
| First faulty row is active and lacks an owner or stored epoch | `OrderMissing` (24) | Same |

The first three paths do not use the definitions or the order table.
For the others, `rows_error` requires all earlier rows to be readable.
The scan stops before `NextOrderIndex` or after 64 rows, whichever
comes first. Every row needs a name. Only status 1 requires a lookup of
the owner followed by the epoch. An active order in a different epoch
contributes nothing. An absent side defaults to zero. Any side other
than 1 or 2 contributes nothing, even if its limit would cross. The
owner and epoch checks still run before side and price filtering.

`price_independent` proves equality of failure behavior, including the
first faulty location, across prices, scales, side maps and compared
epoch ids on a fixed table and stop index. `clearing_error` shows that a
failed table read in the full search would already fail on its first
tick. These results allow malformed tables without assuming reachability.

## Connection to existing proofs

`erase_invoke` recovers the optional result of `AuctionTotals` when both
definitions exist. To use its Boolean side representation, `normalize`
assigns invalid sides zero amount while preserving status and all required
lookups. This modifies only the proof representation. `ordinary` establishes
exact agreement on the original table for sides encoded from its bid flags.
`reachable` proves that a due, active invocation on a faithfully indexed
reachable book with those sides and existing definitions returns the
mathematical winner, time and correct trigger action.

The argument assumes an admitted call with stable storage and faithful
decoding of indices, names, epochs, flags and nonnegative amounts. The
raw side map supplies the signed integer after applying its default.
The two definition flags distinguish missing definitions from existing
definitions without a numeric scale, for which the scale defaults to 28.
Physical execution additionally requires valid positive prices and
spacing, supported precision, representable arithmetic, faithful rounding
and successful host operations including trigger updates. Gas, traps,
host failures and compiled bytecode equivalence remain outside this result.

[The checker](../scripts/check_auction_errors.py) reads the declared error
codes, checks the Lean projection and failure predicates, and reuses the
source token checks for both call paths and all helpers. The translation
from reviewed tokens to Lean is manual. [Offline controls](../tests/test_auction_errors.py)
cover simultaneous defects, the 64-row cutoff, raw side tags, early
returns and mutations to labels, guard order, permissions and equations.
