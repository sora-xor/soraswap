# Compiled auction close writes

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionPersist](SoraSwap/AuctionPersist.lean) checks all 256 words of
`close_current_epoch` (783–865) and `persist_current_epoch_state`
(3438–3610) in the local baseline image. The interpreter tracks five typed
arguments, the two stack frames, result and argument tables, saved
registers, return links and both Unit results. It records state reads,
writes and every host call in execution order.

## Ordered effects

`shape` checks both branches. `ordered` specializes the symbolic writes
to arbitrary prices, quantities, closing slots and signed epoch IDs.

| Destination | Ordered fields |
| --- | --- |
| Current epoch, every close | Tick, matched base, bid base, ask base, closing slot, status 2 |
| Archive, only for positive epoch IDs | Status 2, tick, matched base, bid base, ask base |

Each archive write uses a freshly read epoch ID as its key. Decoding a
current field retrieves the latest value written to that scalar in this
call. The archive therefore receives the actual closing values.
`state_only` verifies that the 15 host calls on the nonpositive path and
55 on the positive path use only typed serialization, state reads and
writes, key construction and integer comparison. Neither helper issues
an asset operation.

`current`, `archived` and `unchanged` identify the stored values and
preserve all other archive keys. Given the asset scales, `recovered`
reconstructs the closed epoch used for settlement. `retained` proves
the same result after any number of further closures with IDs different
from that epoch. Reusing the same positive ID overwrites its archive.
Freshness and admission of a close are separate obligations.

## Scope

The result assumes valid incoming arguments, aligned quantity handles,
a stable epoch ID, read-your-writes storage, distinct canonical paths,
disjoint memory and successful calls with their specified semantics.
The asset scales are supplied independently. The proof covers neither
the causes of host failure nor VM rollback or gas.

[The checker](../scripts/check_auction_persist.py) checks all instruction
words, typed literals, field names, private callable records, compiler
ranges and source. [The tests](../tests/test_auction_persist.py) compare
the ordered journals, check archive replacement and preservation, and
reject changes to the ID branch, map bindings, return slots and calls.
