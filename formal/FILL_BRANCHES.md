<!-- SPDX-License-Identifier: Apache-2.0 -->
# DLMM fill lists of unequal length

The [pool's planning loop](../contracts/dlmm/dlmm_pool.ko#L947) visits up to
64 bins. A visit with zero debit or zero payout leaves the list unchanged.
A positive debit and payout add one four-word row. At a branch merge the
heaps can therefore have different lengths.

[FillBranches.lean](SoraSwap/FillBranches.lean) proves a way to merge
those heaps at a common base. The two input lengths must match the
headers and live rows in the [heap model](FILL_BUFFER.md).

* `selected` and `joined` use one guard for the headers and every word
  live on both arms. Words live only on the longer arm can always come
  from that arm. `outside` preserves the selected heap outside the
  2,064-byte allocation.
* `length_only` specializes this rule to a skipped visit versus a single
  append with space. The representation may keep all four candidate
  words and select only the new length. `masked` shows why a consumer
  must honor that length. Even a fully typed, valid-looking stale row
  remains invisible to both indexed lookup and whole-list consumption.
* `resume` proves the same readback and failure behavior after any
  subsequent sequence of skips and appends. `prefix_bound` counts the
  exact appends through each visit and preserves neighboring memory.
  `first_denied` identifies the first append to a full list. A skipped
  visit at capacity succeeds without writing another row.
* `visits` derives the decisions and records from the rounded offers.
  `walk` agrees with [FillHeap.walk](SoraSwap/FillHeap.lean) after
  consumption, including failure. `planned` bounds every prefix of the
  actual scan before the final swap checks. `swap` recovers
  [SwapExecution.execute](SoraSwap/SwapExecution.lean) and the ordered
  reserve and fee records, including the rejection cases.

The words denote semantic values. The proof assumes stable typed
envelopes, representable arithmetic, a common allocation and exclusive
access. Inactive memory can differ from a concrete execution, so this
result requires consumers to use the live prefix. It provides no secrecy
or erasure of old words. It gives no permission to execute an unselected
instruction, load a dormant pointer, suppress a fault or reuse a live
alias. It does not verify a compiler transformation, symbolic executor
or deployed VM.

[Offline tests](../tests/test_fill_branches.py) compare all 256 sequences
of eight guards with an independent filter. They check both merge
polarities, a forged length exposing an old row, mistyped fields, a gap
in a real offer sequence, slippage, full capacity and overflow.

```sh
(cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.FillBranches SoraSwap.GuardedRows)
LEAN_NUM_THREADS=2 python3 -B -m unittest discover -s tests -p test_fill_branches.py -v
```

## Keeping the fields for settlement

[GuardedRows](SoraSwap/GuardedRows.lean) relates the source fill sequence
to two representations at once. The machine heap may retain stale words
in an inactive row. The symbolic table can choose arbitrary defaults for
those same fields. Only the live fields have to agree.

* `captured` initializes the table from any represented heap. `joined`
  selects the length and field values under the same branch condition.
  `appended` publishes the count only after all four fields are written.
* `load_iff` characterizes every successful payload read. It requires a
  complete publication and an aligned offset naming a field in the source
  sequence. The result is exactly that field. `past_end` excludes a read
  once the index reaches the proven upper bound on the length.
* `invariant` preserves both representations through any history of these
  joins and checked appends. `live_read` proves the corresponding heap
  address is in bounds and fits in 64 bits. `reader` connects this history
  to the compiled reader projection below. `decoded` reconstructs each fill
  directly from the four guarded loads. `posting` proves the resulting
  cursor, reserves and fee credits agree with the heap consumer at every
  bin, including when a key occurs more than once.

These claims use a single allocated base and the checked append protocol.
The proofs assume faithful branch conditions and typed word operations.
They do not establish correctness of arbitrary accesses through aliases,
the Rust symbolic interpreter or the complete pool bytecode.

## Which consumers can ignore row contents?

[FillShape](SoraSwap/FillShape.lean) retains a length and a proof that
some sequence of typed, readable records occupies the active prefix.
Two equal header words alone do not establish this invariant.

- `accepted` characterizes recognized appends. Four typed fields must be
  written at the next row's exact addresses, followed by a single update
  of the length. `preserves` replays all five stores and preserves the
  surrounding allocation. `bound` and `safe` prove that the maximum across
  branches and a charge of one slot per possible append suffice to bound
  each dynamic field address, including its final byte.
- `joined` retains the invariant when two different lengths are selected
  with the same guard as the heap. `predicts` relates a symbolic length
  to exact readback of both header words after arbitrary later visits,
  including failure at capacity. `hidden` allows all row values to differ
  when the append decisions and initial lengths agree.
- `quote_swap` proves the quote projection matches the modeled swap's
  output and failure for the same snapshot, minimum and full-fill flag.
  This keeps the computed totals and uses only the append decisions for
  capacity. `fee_visible` constructs two valid one-row lists with the same
  observable header and different fees. Settlement must retain the rows.

These results require the semantic word model, a stable exclusive
allocation and faithful guards and totals. The store recognizer is a
Lean definition. The [producer projection](FILL_PRODUCER.md) checks
the actual append instructions separately. Verifying all faults and
excluding other uses of the handle remain separate obligations. No statement here permits the disclosure of a hidden row.

[Tests](../tests/test_fill_shape.py) exercise forged store positions and
tags, skipped publication, partial and full trades, all 64 slots at the
highest possible base, two overflow indices and 256 guard assignments.

## Reading the compiled fill list

[FillReader](SoraSwap/FillReader.lean) checks the C10 instructions for
[reading the plan](../contracts/dlmm/dlmm_pool.ko#L1064) inside
`swap_direction`. [The checker](../scripts/check_fill_reader.py) parses
the C10 header, requires ordinary mode and compares five ranges of
little-endian words against the constants Lean decodes. A digest covers
the entire 8,035-word executable, so changes elsewhere in the stream
also require review. Indices below start at its first instruction.

| Word indices | Proved behavior |
| --- | --- |
| 6712–6715 | Read the count through register 6 into register 5. Initialize the index in register 3 to zero and the increment in register 4 to one. |
| 6718 | Branch to 6782 if the signed index is at least the count. Otherwise enter the row reader at 6719. |
| 6719–6733 | Compute the 32-byte row stride and load the four consecutive fields into registers 7, 8, 23 and 24. |
| 6777–6778 and 6781 | Advance the counter and jump back to 6718. |

`fetch` computes the exact ordered addresses and the resulting record,
including the modulo-2⁶⁴ arithmetic. `traverse` proves agreement with
the length-bounded source read, including the last exit check when
the list is full. `records` gives the ordered typed rows of any valid
allocation and `planned` applies it to the modeled swap plan.
`independent` permits arbitrary different inactive words. The
[tests](../tests/test_fill_reader.py) change all 23 instruction words
one at a time and exercise stale rows, mistyped fields, fee changes,
both branches and a list at the highest legal base.

The proof projects out stack spills, reserve writes, the fee helper
and all other instructions between the selected blocks. To apply the
iteration result their execution must reach each continuation with
the count, pointer, index, increment and active list intact. It assumes
an admitted C10 image, a correctly allocated aligned region and stable
typed handles. The reader uses [CodeC10Word.decode](SoraSwap/CodeC10Word.lean)
and restricts the result to its own instruction set. This proof does
not establish how callers reach the loop, that all intervening code
returns, or that any transfer commits. [Posting and settlement](FILL_POSTING.md)
checks the intervening stores, calls and payment paths under explicit
interface assumptions.
