# Compiled auction crossing and capacity

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionCrossing](SoraSwap/AuctionCrossing.lean) discharges the
[AuctionReads](AUCTION_READS.md) continuation at word 6204 of the baseline
auction image. Its 451 additional instruction words include the caller
and five complete private helpers.

| Words, inclusive | Work checked |
| --- | --- |
| 6204–6232 and 6066–6116 | Crossing call, side reload, capacity call and result register |
| 2750–2894 | Side and limit lookup, default zero, crossing predicate |
| 692–782 | Capacity routing, inlined bid conversion, whole-lot calls |
| 2693–2749 | Amount lookup and default zero |
| 5827–5850 | Tick conversion and division by one million |
| 6288–6341 | Zero-lot bypass, whole-lot count and multiplication |

The branch at 6064–6065 uses the existing read projection. The kernel
checks 16 combinations of side and limit classes and 12 combinations of
direction, amount class and lot presence. The symbolic interpreter checks
the key, ordered reads, argument tables, result addresses, restored live
registers and arithmetic operands. The interface at 6100 forgets dead
scratch cells and assumes fresh, disjoint temporary allocations.

For any positive tick, bids cross at or above the queried price and asks
at or below it. Missing and invalid sides skip. A missing limit is zero
and therefore crosses for an ask. A crossing row reloads its side and
reads its amount, which also defaults to zero. The extra absence flags
only distinguish absent entries from explicit zeros.

The bid path floors quote deposits into base precision at the decimal
price. For a nonzero lot, either side then divides by the lot at scale
zero with floor rounding and multiplies back at scale 28. The
`exact_capacity` theorem relates those operations in ledger units to
[AuctionSettlement](SoraSwap/AuctionSettlement.lean) in base ticks.

## Composition and assumptions

`crossing` supplies the skip at 6243 or the exact side and quantity at
6117. Given the [loop](AUCTION_LOOP.md) context, first-index option and
a positive tick, `linked` gives the [labelled totals](AUCTION_ERRORS.md)
for arbitrary tables. `first_fault` characterizes the first failed read
and `totals` recovers the normalized optional result.

The starting context supplies the correct tick, base scale, lot, stack
and output pointer. The proof assumes stable storage, typed nonnegative
amounts and limits, aligned precision, representable arithmetic, canonical
host decoding, exact decimal prices and the stated rounding semantics.
It verifies a partial instruction interpreter with these host operations.
The compiler, host implementation, allocation, gas, initial lot calculation
and whole-entrypoint equivalence remain outside this result.

[The checker](../scripts/check_auction_crossing.py) validates the local
image, words, literals, callables, source and compiler maps. The
[offline tests](../tests/test_auction_crossing.py) compare mixed books at
different prices and precisions to independent integer calculations and
mutate instructions, map references, helper calls and arithmetic inputs.
