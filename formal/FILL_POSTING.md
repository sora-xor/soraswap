<!-- SPDX-License-Identifier: Apache-2.0 -->
# DLMM swap entry, bin writes and settlement

The [pool source](../contracts/dlmm/dlmm_pool.ko) has three public swap
entrypoints. Lean checks how each selects a direction, passes the request
to the planner and consumes a successful plan. The [plan producer](FILL_PRODUCER.md)
adds 324 distinct words to the 763 described below and links the
computed list and payment queue. The [planner proof](CODE_PLAN.md)
checks the full `swap_plan` body, including its surrounding decision blocks.

## What the local artifact supplies

The instruction lists below cover 763 distinct C10 words.
Indices start at the first executable word. The intervals are inclusive.
The [entry tests](../tests/test_fill_entry.py) check the union for gaps
and overlaps, including all of 6758–7133.

| Word indices | Function | Checked behavior |
| --- | --- | --- |
| 6971–7059 | `swap_exact_in` | Read authority twice, compare the requested definition against base then quote, allow partial fills, propagate the returned quantity or reach error 28 for an unrelated asset. |
| 7060–7096 and 7097–7133 | Directional swaps | Use the authority as trader and recipient, require a full fill, select base or quote respectively and return the output. |
| 6758–6801 | `swap_direction` entry | Save the caller frame, pass amount, minimum, full-fill flag and direction at word 6790 to 7134, save used and paid, load the list handle into register 6 and the active bin into register 21. |
| 6802–6871 | Fill loop | Read each row, write the base and quote reserves at its key, call the fee helper at word 6866 with its fee and the original direction, and advance the cursor and index. |
| 2304–2437, 1644–1698, 3052–3175 | [Fee helper and getters](FILL_CREDIT.md) | Select the share and fee records, handle zero fees and missing records and compute the two fields of the fee update. |
| 6872–6970 | Payment tail | Publish the cursor, select both asset definitions and call the payment helper at words 6919 and 6936. Restore the frame and return the output on success. |
| 4257–4324 and 96–101 | Payment helper and shared abort | Suppress zero payments, reject positive self-transfers before queueing them and preserve the already proposed prefix on rejection. |

[FillEntry](SoraSwap/FillEntry.lean) treats private calls as boundaries.
It records the argument words, checks both table widths and their
separation, clobbers volatile registers and supplies the callee's
symbolic result on success. `generic` covers all four combinations of
asset comparisons, with base taking priority. The settlement theorem
requires distinct assets.

The [reader](FILL_BRANCHES.md#reading-the-compiled-fill-list) starts from
a valid list address. [FillPosting](SoraSwap/FillPosting.lean) checks the
two state paths, quantity encodings, call target and arguments using
field labels. Thus even equal numerical values cannot hide a swapped
operand. `ordered` and `plan` recover the final cursor and both sides of
every bin. [FillFrame](SoraSwap/FillFrame.lean) checks every recorded
stack store, including shadowed spills. It aligns the private frames at
their respective offsets and proves the persistent memory equals the
payment projection after masking unused locations. Scratch words may
change on every iteration. The cursor label represents the last traded
key, or the initial active bin when no row is consumed.

[FillPayments](SoraSwap/FillPayments.lean) checks all 32 combinations of
direction, the two positive-quantity tests and the two vault-alias tests.
`trace` uses kernel reduction with a 256-step limit. A failed second
guard can leave a proposed first transfer. [FillSettlement](SoraSwap/FillSettlement.lean)
proves the prefix cannot commit under the atomic model and connects
the queue to the ledger for arbitrary quantities and accounts.

## Joint result

[FillRoute](SoraSwap/FillRoute.lean) connects the projections at the
specified interfaces. `unknown`, `rejected` and `proposed` cover the
selector, plan and custody checks. `rollback` preserves the opening
ledger and storage together on rejection. `settled` reconciles both
account balances, vault income and withdrawals, LP fee pots and every
touched bin. It identifies the fee interpreter's result for each live
row with faithful storage, preserves unvisited bins and every asset
supply, and proves the resulting cursor is valid.

`prepared` recovers a successful plan and its exact debit and payout
from any accepted draft. `history` extends the original funded
[swap history](SoraSwap/SwapHistory.lean) using those operations. It
accounts for the sign of the bin IDs in the two directions, proves the
minimum payout and full debit for directional calls, and preserves LP
positions. The theorem is conditional on a matching snapshot and
successful admission. A synthetic example starts with 1,000 units in
each reserve. Trading 100 base pays 99 quote, leaves reserves of 1,099
and 901, and credits one base unit to the fee pot. Denying the second
leg restores the opening ledger, reserves and pot.

The [pool image proof](CODE_FILL.md) checks the loop words and fee
getters in the same file as the payment program. It executes the reads,
stores and fee calls in order and proves the first refused fee stops
the loop before any following row or transfer.
[CodeC10PoolSwap.postedRows](SoraSwap/CodeC10PoolSwap.lean) passes the
planner's returned handle and actual heap to the reader. With a valid
index, allocated list and linked inventory, it recovers exactly the
ordered fill records, touched addresses, final cursor and inventory.
The same module's `settlement` and `rollback` theorems cover ledger
admission and refusal under a matching caller and venue snapshot.
Connecting a payment to an audited [signed history](CODE_PLAN.md#conditional-signed-history-theorem)
requires the additional history and image certificates.

## Reproduction and limits

Run `make verify-lean-c10` for a fresh build. After local compilation,
the [reader](../scripts/check_fill_reader.py), [posting](../scripts/check_fill_posting.py),
[entry](../scripts/check_fill_entry.py) and [credit](../scripts/check_fill_credit.py)
checks bind these fragments to the local pool. They compare instructions,
literal types and values, private signatures, public dispatch names,
`AssetOps` policy and entry PCs, the complete CNTR directory, and
selected source spans in the matching compiler sidecars. These checks
depend on the reviewed local build and on the Python extraction. They
do not authenticate a deployed image. Changing a reviewed encoding
requires rechecking its interpretation.

To run the fill tests from the repository root, select a build's
`artifacts/compiled` directory containing `dlmm/dlmm_pool.to` and
matching compiler sidecars.

```sh
SORASWAP_C10_ARTIFACTS=/path/to/build/artifacts/compiled \
  python3 -B -m unittest discover -s tests -p 'test_fill_*.py'
```

The individual projections above require the following assumptions
when applied to the host.

- A valid admitted call with authentic, stable authority and asset
  identities, and actual enforcement of the entrypoint policy.
- Correct plan computation and publication at a disjoint aligned
  allocation. Handles remain stable, live values are well typed,
  private calls honor the ABI, and the continuations used by the
  projections are reached with the indicated registers.
- Faithful host codecs, key paths, arithmetic, equality, state and queue
  operations, sufficient resources and no unmodeled interference.
  Both transfers pass zero in register 14. Iroha's
  `transfer_scope_for_policy` in `iroha_core/src/smartcontracts/ivm/host.rs`
  therefore requires global balance policies. A dataspace-restricted
  definition would trap before queueing.
- Valid funded books and index, correct asset and vault bindings,
  representable quantities, and atomic host publication or rollback.
  Fees outside the contract, scheduling, imported calls and key custody
  have separate scopes.

The finite control proofs cover instructions in the listed projections.
They do not establish a single small-step execution of the whole VM.
The [C10 image checks](CODE_C10.md) and the
[public comparisons](BYTECODE.md) have separate scopes.
