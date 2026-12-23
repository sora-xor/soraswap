# DLMM fill buffer

[FillBuffer.lean](SoraSwap/FillBuffer.lean) connects the arithmetic
projection and the ordered updates of
[swap_plan](../contracts/dlmm/dlmm_pool.ko). The input is the list of
keys visited by [SwapExecution.scan](SoraSwap/SwapExecution.lean).
That scan handles impact limits, exhausted input, the visit bound and
the end of the linked index.

## One pass

`walk` runs the existing rounded offer calculation for each visited bin.
A positive input and a positive output are both required to append a
record. Each record holds the directed key, new base reserve, new quote
reserve and fee. One empty bin uses a visit but leaves the buffer and
remaining input alone.

`walk_refines` works for any initialized prefix and enough free slots for
the remaining visits. It gives the arithmetic plan's remaining input and
output and exactly the writes computed by the reserve model. `planned`
derives the required space for a fresh buffer from the visit budget of at
most 64 bins. It requires no assumption that the swap will pass slippage
or full-fill checks.

## Two consumers

* `quote` proves that projecting the payout from the bounded computation
  gives the same option as the arithmetic quote, including rejection.
* `unpacked` proves that iterating the live prefix yields exactly the
  debit, payout and ordered record list of the model. Either side may
  start with arbitrary unused memory. Reads outside the live prefix fail.
* `writes_exact` uses the linked-index invariant to establish uniqueness,
  the last traded cursor, the resulting reserves and the complete replay
  of fee credits.
* `settlement` also requires consistent initial LP accounting, distinct
  assets, a vault distinct from the trader and recipient and successful
  atomic ledger admission. It reconciles the trader's debit, recipient's
  credit, the vault's input and output balances and both fee pots. Supply
  stays unchanged.

## Conditional writes

[FillBranches](FILL_BRANCHES.md) covers append and skip arms with
different lengths. It proves exact visibility after later visits,
identifies the first overflow and relates the resulting records to
the swap calculation.

## Heap storage and readback

[FillHeap.lean](SoraSwap/FillHeap.lean) takes the next step from optional
records to the byte addresses of individual words. The list occupies
2,064 bytes. The first two words hold the length and capacity. A record
uses four consecutive eight-byte words for the directed key, base
reserve, quote reserve and fee. Row `i`, field `j` begins at byte
`base + 32*i + 8*(j+2)`.

* `address` and `distinct` prove alignment, separation and bounds for
  all 256 field locations given an allocated region that fits the
  unsigned 64-bit address space.
* `appended` checks that an append publishes the new length after the
  four stores, leaves the capacity intact and preserves existing rows.
  `deny` covers the full list. `materialized` preserves memory below the
  handle and from the first unused row onward.
* `factor` derives the totals and stores from the same visit sequence,
  even on an unsuccessful append. `refines` proves the readback
  equivalent to `FillBuffer.unpack` through rounding, slippage and
  full-fill checks. `stale_independent` permits two different handles
  and arbitrary old contents. `effects` recovers the directed reserve
  and fee updates and the cursor under the linked-index invariant.

The words stand for decoded typed values. This assumes stable handles,
faithful encoding and decoding, exclusive access to the allocated space
and the arithmetic and index hypotheses of the
[swap model](SoraSwap/SwapArithmetic.lean). No confidentiality is claimed
for the unused memory itself. The claim concerns what the consumer reads.
The proof does not interpret every instruction or prove the compiler,
allocator or VM. The [bytecode comparison](BYTECODE.md) passed all
41 obligations each for the pool quote and the three swaps. The
[producer](FILL_PRODUCER.md) and [consumer](FILL_POSTING.md) projections
check selected instruction ranges on both sides of the list interface.

[The compiler check](../scripts/check_fill_heap.py) pins reviewed Rust
definitions in the selected Iroha checkout. They cover tuple flattening
and reconstruction, allocation, slot addresses, loads, stores and
`try_push`. A changed digest requires review of the corresponding functions
against this model. [The ABI tests](../tests/test_fill_heap.py) compile
the selected `crates/ivm_abi/src/list.rs` with Rust, compare all 256
field addresses and the allocation size with Lean, and check read
eligibility at every slot for lengths 0 through 65. They also check
mutations to the gate, stride, store order and header.

Run from the repository root with the configured Iroha checkout.

```sh
zsh -c 'source scripts/common.sh && python3 scripts/check_fill_heap.py "$SORASWAP_IROHA_ROOT"'
python3 -m unittest discover -s tests -p test_fill_heap.py
```

Run `python3 scripts/check_swap_arithmetic.py` for the selected Kotodama and
Lean fragments. Run `python3 -m unittest discover -s tests -p test_fill_buffer.py`
for kernel examples and executable boundary checks, including both asset
directions, missing records, stale memory, full and partial fills, slippage
and the sixty-fourth write.
