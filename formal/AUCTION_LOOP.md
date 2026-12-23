# Compiled auction loop

> These proofs concern a retired image. It was compiled from [epoch_auction.ko](baseline/epoch_auction.ko), not from
> the [current contract](../contracts/batch_amm/epoch_auction.ko). See [the retained sources](baseline/README.md).

[AuctionLoop](SoraSwap/AuctionLoop.lean) checks a projection of 111 words
in the retired image `artifacts/baseline/batch_amm/epoch_auction.to`.
Two are direct calls in `compute_clearing`. The other 109 belong to the
437-word `totals_at_tick` callable in [EpochAuction](baseline/epoch_auction.ko).
All program counters below are instruction indices relative to the start
of the executable stream. Ranges include both endpoints.

| Words | Checked behavior |
| --- | --- |
| 1152, 1386 | Both linked jumps target word 5851, including the midpoint call. |
| 5925–5933 | Read the first-index option tag. Absence routes the auction error descriptor and code 28 to word 32. |
| 5934–5940 | Load the present index into register 7. Set both quantities and the offset to zero. |
| 5941–5945 | Compare the offset against integer literal 64. A full traversal goes to 6250. |
| 5946–5963 | Put first plus offset in register 3. Read and decode `NextOrderIndex`. Continue at 5964 only for a strictly smaller index. |
| 6117–6135, 6233–6242 | Dispatch on the side and add the supplied capacity to the correct accumulator. |
| 6243–6249 | Preserve both quantities when the row is skipped. |
| 6136–6151 | Increment by one, rotate the saved totals and jump back 210 words to 5941. |
| 6250–6264, 6285–6287 | Select the smaller total and publish the three quantities in bid, ask, minimum order. |

## What Lean proves

`guard` gives the exact next PC and computed index. `advanced` checks
registers and frame slots after the three possible row continuations.
`published` checks the result table, pointer and result word count.
`run_rows` proves agreement with the remaining iterations of
[`AuctionErrors.Projection.rows`](AUCTION_ERRORS.md) at every legal offset
and accumulator pair. Running out of proof fuel still requires the emitted
exit test to succeed.

`linked` proves agreement of `execute` with the entire per-tick result,
including rejection. `first_fault` applies the first malformed read
characterization to that execution. An unsupported instruction, bad
continuation or failed decoding gives the outer `none`, separate from
a modeled nominal error.

## What remains assumed

* At 5925 the previous code has correctly obtained the first-index option
  in register 8, established the stack and distinct writable result table,
  and supplied the tick, base scale and lot in registers 24, 23 and 9.
* `Faithful` states the obligation for the intervening row code starting
  at 5964, including its private calls and out-of-line branches. On every
  in-range index it must either return the precise `visit` error or
  supply a compatible skip or side and capacity at 6243 or 6117. It must
  preserve the loop context, first index, offset and **pre-addition**
  accumulator slots. A contribution of zero can agree by skipping or by
  adding zero. The theorem does not establish the lookup or capacity
  implementation itself.
* Handles denote stable typed values, index arithmetic fits, asset scales
  and rounding are faithful, and the named host operations have their
  projected semantics. The next index is stable. The rejection handoff to
  32 is treated as a nominal error. The result proof stops before the
  epilogue at 6265. Host faults, gas, caller setup, frame teardown,
  unrelated effects and full-bytecode equivalence need separate evidence.

[The checker](../scripts/check_auction_loop.py) validates the image hash,
CNTR callable, literal directory and eight used literals. It compares
each word to the Lean lists and checks the partial interpreter definitions.
The compiler build record binds the image, budget and source map to one
generation. The checker validates the selected spans and reuses the
auction guard and arithmetic source checks. Run it after local compilation
with `python3 scripts/check_auction_loop.py`.

[Offline controls](../tests/test_auction_loop.py) include a kernel witness
for a synthetic live bid satisfying the body premise, malformed
continuations, both cutoffs, and mutations of every pinned word. When a
compiled image is available the tests also alter copies of its literals,
callable and generation metadata in memory.
