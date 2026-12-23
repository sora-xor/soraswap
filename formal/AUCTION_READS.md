# Compiled auction order reads

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionReads](SoraSwap/AuctionReads.lean) checks 248 additional baseline
instructions from the same local epoch auction image as
[AuctionLoop](AUCTION_LOOP.md). It connects the loop's live index at
word 5964 to rejection, a skip at 6243 or the crossing setup at 6204.

## Ordered reads and outcomes

The symbolic machine tracks the provenance of the index, the order name,
map paths, typed records, option fields and comparisons. A state read
consumes the next matching response. An unexpected path, extra read or
unconsumed response makes the execution unsupported.

| Observations | Result |
| --- | --- |
| Missing indexed name | Abort with `OrderIndexCorrupt` (28) |
| Name present twice, status missing or other than 1 | Skip |
| Active, owner absent | Abort with `OrderMissing` (24) |
| Active, owner present, epoch absent | Abort with `OrderMissing` (24) |
| Both present, reloaded epoch differs from the current epoch | Skip |
| Both present, reloaded epoch equals the current epoch | Continue at word 6204 |

Seven Lean evaluations cover these paths, distinguishing an absent status
from a present inactive value. Both private calls are executed in the
projection. The 80-byte `order_epoch_value` frame calls the 64-byte
`assert_order_exists` frame. The checks include argument and result
locations, typed results, return addresses, saved registers and the shared
abort sequence at 32–37. Success preserves the loop's first index, offset,
totals, price, scale, lot and result-table pointer. Register 6 carries the
indexed name, passed separately to the next continuation.

`refined` proves the [loop](SoraSwap/AuctionLoop.lean) body obligation for
arbitrary tables assuming only the remaining `Crossing` obligation on live,
owned orders in the current epoch. `linked` and `first_fault` consequently
recover the per-price totals and first failed read of
[AuctionErrors](AUCTION_ERRORS.md).

## Scope

The proof assumes a stable snapshot and canonical, successful host
operations. Symbolic classes track exactly the comparisons used here,
including status equal to 1 and equality with the current epoch. The table
already gives the defaulted status. An extra bit distinguishes a missing
record from a stored zero. Owner membership requires no payload decoding.
[AuctionStable](SoraSwap/AuctionStable.lean) proves the requests from a
snapshot give identical answers to repeated reads. It proves successful
execution for every such request sequence and shows that arbitrary
instructions at the 24 omitted fallback positions cannot change its result.
Stack and fresh option addresses represent disjoint memory. The proof
assumes faithful decoding, hash and syscall semantics. It does not verify
the implementation of those operations, gas, bytecode equivalence of the
whole entrypoint or the crossing and capacity continuation.

[The artifact checker](../scripts/check_auction_reads.py) verifies the two
helper callable records, used literals, compiler budget and source mapping
and all selected words. [Offline controls](../tests/test_auction_reads.py)
cover the seven paths, a synthetic crossing continuation, changed helper
arguments and results, changed map paths and abort parameters, and
mutations to every selected instruction.
