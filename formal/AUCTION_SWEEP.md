<!-- SPDX-License-Identifier: Apache-2.0 -->
# Compiled price sweep and auction reserves

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[The sweep](SoraSwap/AuctionSweep.lean) models the loop in
[compute_clearing](baseline/epoch_auction.ko) starting at
the lower-tick load, with both scales already in the caller frame.
[The composition](SoraSwap/AuctionGrid.lean) connects the two price
queries to the compiled row scan, then connects the selected record to
settlement.

## Instructions and path checks

The partial interpreter reads literal words and decodes register indices,
signed stack offsets, branches and call targets. Symbolic cells distinguish
each input, frame slot, price and quantity. The comparison outcomes are
finite cases. The main proofs instantiate them from arbitrary mathematical
prices, totals and prior records. A missing instruction, wrong operand,
invalid access or exhausted interpreter budget returns no projection.

* Words 1059–1120 and 1445–1469 initialize all eight loop variables and
  test the counter before reading the upper price. Both early exits
  preserve all six fields of the score. The counter limit has its own
  out-of-line exit.
* Words 1138–1323 marshal the tick and two scales, call the order scan,
  unpack the result, rank the price and rotate the frame. On a larger
  volume or a smaller imbalance at equal volume, both winning endpoints
  move. On a perfect tie only the last price changes. Lower scores leave
  the entire winner unchanged. The upper price is processed once and
  exits before incrementing. The continuing path advances both the
  counter and price.
* Words 3611–3648 compute the quantity distance. Both subtraction orders
  are checked with the larger quantity first. The interpreted helper
  returns through the saved link with the original bid and ask intact.

`started`, `header`, `measured`, `ranked` and `advanced` check the word
sequences by kernel reduction. `rotated` connects their field selection
to the score function. `walked` proves agreement for every remaining
budget whose sum with the current counter is 64. `linked` gives the
entire price sweep including any failed totals call.

## From storage to the vault

For an immutable table, a reader must agree with the projected order
loop on every positive tick. [The reads](AUCTION_READS.md),
[crossing and lot calculation](AUCTION_CROSSING.md) and
[row loop](AUCTION_LOOP.md) supply that reader. The result includes
failures. No outcome is assigned to a failed interpreter step.
`AuctionGrid.evaluated` uses the positive lower bound for the sweep
and the strict interior result for [midpoint selection](AUCTION_FINISH.md).
Thus every permitted completion of the reader agrees. `exact_result`
proves equivalence in both directions and `first_fault` identifies the
indexed lookup error on a legal grid.

On a reachable book with matching physical slots, `winner` identifies
the successful result with the clearing computation. `reserves` uses
that result for an arbitrary valid settlement history. The two vault
balances retain their initial amounts plus all pending payouts. The
remaining live count plus the settlement count equals the number of
active orders and the physical book has at most 64 slots.

## Reproduction and limits

Run `make verify-lean` from the repository root. After the local build,
`python3 scripts/check_auction_sweep.py` checks 311 words, 20 literal
slots, three callable records, the model definitions, reviewed source
ranges and same-generation compiler sidecars. [The tests](../tests/test_auction_sweep.py)
compare the projection to an independent ranking calculation and mutate
each instruction, equations, literals, frames and source metadata.

The proof requires a faithful translation of these instructions and the
stated frame interfaces between blocks, correct initial scales, the first
index option and lot at row-loop entry, stable typed state and successful
host arithmetic within the representable range. It abstracts gas, host
faults and transport. [Entry](AUCTION_ENTRY.md) checks the initial row-loop inputs.
[Dispatch](AUCTION_DISPATCH.md) supplies the scales, checks the caller and
connects the result to archived storage and a settlement history. These results do not replace either
whole-entrypoint comparison in the [bytecode gate](BYTECODE.md).
