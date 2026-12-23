<!-- SPDX-License-Identifier: Apache-2.0 -->
# How a candidate fill reaches the payment queue

[FillProgram](SoraSwap/FillProgram.lean) joins the projected planner to
the [public entry and settlement proofs](FILL_POSTING.md). It uses the
same heap for writing the rows, reading them back and posting the reserve
and fee updates. The proof covers both directions, rejected plans,
partial fills and full-fill requests. It requires the arithmetic and
resource assumptions below.

## Checked instruction ranges

The [local build check](../scripts/check_fill_publish.py) compares 324
C10 executable words and 29 source map ranges. It also checks three
function budgets, hashes of the corresponding normalized source bodies,
host literal encodings, error codes and the planner's private call
signature. The indices are inclusive and relative to the executable.
The projection includes 263 words from the 854-word planner and 61 words
from the two fee helpers.

| Words | What the projection checks |
| --- | --- |
| 7134–7155 | Save the return link, external result table, ten callee-saved registers and the four request arguments. |
| 7310–7330 | Request 2,064 bytes. Initialize the length to zero and the capacity to 64. Keep the handle and initialize remaining input and accumulated output. |
| 7701–7821 and 7885–7916 | Check positive debit and output, call the fee calculation, select reserve direction, append one row if there is space and update the running totals. Follow the error branch to the abort stub on overflow. |
| 2991–3024 and 3025–3051 | Apply the fee multiplier to the gross amount. The decimal calculation uses one million as the denominator. The final quantity operation uses divisor one, scale 28 and floor rounding. |
| 7383–7449 | Check the debit, full-fill requirement and minimum output. On success, return used input, output and the original list handle, restoring the frame. |

## From a candidate to a committed history

[FillPush.trace](SoraSwap/FillPush.lean) interprets the two fee
helpers and the append path. Lean checks all 16 combinations of positive
gross input, positive output, direction and space. If either amount is
zero, the program leaves the list and both totals alone, even at
capacity. A positive fill with no space reaches error 12 without a row
write. Otherwise the four writes use displacements 16, 24, 32 and 40
from the handle plus 32 times the current count. Only then does the
program publish the incremented count. The order matters because the
reader trusts the published length.

[FillPublish.one](SoraSwap/FillPublish.lean) interprets the symbolic
operands at arbitrary amounts and bin snapshots. `scan` proves equality
to the heap model for any sequence of candidate keys, including the
previously accumulated output. `consumer` constructs an image that
satisfies the list invariant and gives the same row order, cursor and
per-bin inventory when the compiled consumer projections run.

[FillExit.trace](SoraSwap/FillExit.lean) checks the 16 combinations of
nonzero debit, full-fill requirement, complete debit and minimum output.
The failure order is insufficient input used (29), partial fill (30),
then slippage (31). `FillProgram.guard` instantiates these tests at
arbitrary natural amounts. `planned` proves that the resulting option
equals the source decision and publication, including failure.
`refines` extends this result to the entire proposed ledger queue and
all projected bins. Given a matching funded snapshot and successful
admission, `history` extends that same history. The caller's minimum is
met and both directional selectors consume exactly the supplied input.

The [tests](../tests/test_fill_publish.py) change every selected
instruction word individually, including the two fee helpers. They
also exercise changed scales, caller slots, branch limits, field
displacements, error codes and return values. At a synthetic unit price
with a one percent fee and 1,000 available output, the partial-fill
planner uses 1,011 of 2,000 offered units and pays 1,000. Requesting
a full fill rejects the same input. Use the
[selected-build command](FILL_POSTING.md#reproduction-and-limits) to
run these tests with the matching compiler outputs.

## Remaining boundary

The projections on this page start at selected program points.
They assume the supplied candidate keys, price and capacity calculations,
gross and output offers, input alignment and live slots. The
[planner proof](CODE_PLAN.md) checks the surrounding decision blocks and
ordered heap construction against the [arithmetic](SoraSwap/SwapArithmetic.lean)
and [index](SoraSwap/SwapExecution.lean) models.

The list model requires a stable exclusive aligned allocation with a
typed prefix and a count at most 64. [FillHeap.address](SoraSwap/FillHeap.lean)
gives the per-word bounds under that invariant. The instruction
projections assume disjoint stack, heap, transient and result areas,
faithful host arithmetic and ABI semantics, representable amounts and
sufficient resources. Reaching an error branch identifies the proposed
prefix. Actual VM abort and rollback remain host assumptions. The
[C10 planner theorem](SoraSwap/CodePlanExecution.lean) covers the entire
decision loop within these assumptions.
