<!-- SPDX-License-Identifier: Apache-2.0 -->
# DLMM swap planning from the C10 pool image

[CodeC10Pool.verified](SoraSwap/CodeC10Pool.lean) requires a pool image
and checks every loaded copy of `dlmm.dlmm_pool`. On each copy it binds
the method directory, call programs, arithmetic, posting loop, planner
and error descriptor to the same file. The resulting C10 certificate
also checks each method's source role. For an allocated fill list with
the same handle, records, direction, initial cursor and inventory, the
posting proofs fix the ordered payload reads and the result even when
other heap cells and registers vary. If a nonzero fee encounters a
bin with zero total shares after a funded prefix, the reader stops after
that record and returns no posting result.

[CodePlanExecution.exactFile](SoraSwap/CodePlanExecution.lean) uses
only the planner and arithmetic checks on that file, a valid bin index
and an allocated list region. For every amount, minimum output,
full-spend setting and initial heap, the planner agrees with
`SwapExecution.execute`. Rejection returns no result. Success returns
the same debit and payout, the allocated handle, and the exact heap
obtained by writing the model's ordered fill records.

[CodeC10PoolSwap](SoraSwap/CodeC10PoolSwap.lean) uses this equality to
connect the C10 quote, posting and public swap calls. For a matching
snapshot and linked bin inventory, `commitExact` reduces the combined
update to the modeled swap decision and ledger run. If either fails,
the ledger, cursor and inventory keep their opening values. On success
`settlement` accounts for both assets, including the vault's fees,
and preserves every asset supply and all unrelated asset balances.

## Conditional signed-history theorem

[CodePlanEvidence.each](SoraSwap/CodePlanEvidence.lean) considers any
successful nonempty direct or routed payment in the audited swap
history. It assumes [pool](SoraSwap/CodePoolBundle.lean),
[router](SoraSwap/CodeRouteBundle.lean) and [bin](SoraSwap/CodeBinBundle.lean)
certificates over `CodePolicy.Loaded`, valid scale and address bindings,
and a successful ledger run. The C10 image certificate over
`CodeC10Policy.Loaded` alone does not establish these hypotheses. Given
them, the theorem identifies the checked images, approved invocation
and ledger transition. For every admissible receipt context it proves
the following.

- A matching typed snapshot exists. Every matching snapshot produces
  the same draft.
- The private plan returns the recorded debit, payout and list handle.
  Posting consumes exactly the freshly written payload in order.
- The draft contains the approved operations. Committing it reproduces
  the ledger, cursor and inventory. Ledger refusal preserves the
  opening state.
- A released receipt has exactly the declared public trade fields
  and relative offsets, including the supplied surrounding bytes.
  The complete output satisfies the configured credential, key and
  private-text checks.

## Instruction coverage

Both pool certificates require [CodePlanImage.Verified](SoraSwap/CodePlanImage.lean).
[CodePlanBlocks.covered](SoraSwap/CodePlanBlocks.lean) checks 854
contiguous C10 instruction words at word indices 7134 through 7987,
plus 467 words in ten helper blocks. The file check compares every
word in all 27 body blocks and the ten helpers, including paths a
particular swap never takes. The planner also checks the private call
signatures, 15 typed state paths, three scalar argument and result
counts, and 13 numeric literals. Stack displacements are encoded
directly in the C10 instructions.
[CodePlanFetch](SoraSwap/CodePlanFetch.lean) reads the blocks from
the same file. Some blocks reuse the tables in the
[fill producer](FILL_PRODUCER.md) and [pool arithmetic](CODE_POOL.md).

The control and helper interpreters use [CodeC10Word.decode](SoraSwap/CodeC10Word.lean)
and meet at typed boundaries. Word coverage alone does not imply
whole-machine execution.

| Projection | Checked behavior |
| --- | --- |
| [CodePlanMachine](SoraSwap/CodePlanMachine.lean), [CodePlanStep](SoraSwap/CodePlanStep.lean) | Decode instructions, check stack accesses, call arguments, symbolic operands and branch targets. |
| [CodePlanFrame](SoraSwap/CodePlanFrame.lean) | Preserve caller arguments, saved slots and the handle at offset 88. Temporary words 512 and 520 are separate from the 368-byte frame. |
| [CodePlanControl](SoraSwap/CodePlanControl.lean) | Execute 72 combinations across entry, price and impact checks, directional liquidity and loop continuation. A missing opening price permits a fallback. A missing visited price rejects. |
| [CodePlanHelperMachine](SoraSwap/CodePlanHelperMachine.lean), [CodePlanHelperPaths](SoraSwap/CodePlanHelperPaths.lean), [CodePlanHelper](SoraSwap/CodePlanHelper.lean) | Check 21 helper cases, including missing neighbors, absent reserves, precision defaults, rounding and errors 12 and 41. Combine with the fee and minimum helpers. |
| [CodePlanDecisions](SoraSwap/CodePlanDecisions.lean) | Connect the branch predicates to the directed snapshot, limits, rounded quantities and checked per-bin arithmetic. A dry bin bypasses pricing. |
| [CodePlanAppend](SoraSwap/CodePlanAppend.lean), [CodePlanLoop](SoraSwap/CodePlanLoop.lean) | Read the count, apply the interpreted stores, carry the returned totals into the next iteration and stop within 64 visits. The caller supplies no precomputed fill list. |
| [CodePlanExit](SoraSwap/CodePlanExit.lean), [CodePlanExecution](SoraSwap/CodePlanExecution.lean) | Check the frame, allocation, positive debit, full-spend requirement and minimum output. Rejection returns no triple or heap. Success fixes both. |

## Host records and the heap

[CodePlanSnapshot](SoraSwap/CodePlanSnapshot.lean) checks a typed
snapshot over the declared live IDs and active anchor. The loader
binds the base and quote asset IDs at slots 56 and 58. It uses physical
signed keys for prices (slot 7), reserves (18 and 20) and links (24
and 25). It checks definition precision against the supplied pool
configuration. Missing precision means 28. A missing definition fails.
A retired active bin retains its link and uses the initial price.
The loader checks all live rows, so it can reject a bad snapshot even
if a particular swap would never reach the affected bin.

[CodePlanIsolation](SoraSwap/CodePlanIsolation.lean) proves that changes
outside the indexed rows and observable links cannot affect the plan.
[CodePlanEnvironment](SoraSwap/CodePlanEnvironment.lean) extends this to
the payment. [CodePlanLoaded.hidden](SoraSwap/CodePlanLoaded.lean)
allows secret-dependent scratch state, heap contents, allocated
addresses, matching host maps and checked images. With the same venue,
caller, request, inventory and ledger policy, the proposal and committed
state agree on both acceptance and refusal.
[CodePlanRealization](SoraSwap/CodePlanRealization.lean) constructs
a matching host for every venue using its two distinct assets.

[CodePlanWrites](SoraSwap/CodePlanWrites.lean) resolves the interpreted
store log. [CodePlanHeap](SoraSwap/CodePlanHeap.lean) proves that each
positive trade writes four aligned words followed by the count.
No payload address repeats. A partial record leaves the old count and
earlier records intact. Stale memory outside the live payload can
remain in the allocation.

[CodePlanInvoke](SoraSwap/CodePlanInvoke.lean) checks the quote result
and the settlement call from word 6790 to word 7134. Its four inputs
are the supplied amount, minimum output, full-spend flag and direction.
The returned debit, payout and handle feed [posting and transfers](CODE_FILL.md)
along with the freshly written heap.
[CodePlanSettlement](SoraSwap/CodePlanSettlement.lean) decodes the
transfers and stages the actual posted inventory. [CodePlanReceipt](SoraSwap/CodePlanReceipt.lean)
equates the payload store addresses with the ordered posting reads.

## Public output and limits

[CodePlanRelease](SoraSwap/CodePlanRelease.lean) uses the payment and
relative offsets from this execution. A batch must be nonempty. Every
participant's scan must accept the entire concatenation, including any
prefix and suffix. Equal ordered public trade fields give equal output
bytes when both releases succeed. The release decision may reveal
whether a scan failed. See the [data boundary](PRIVACY.md) for covered
encodings and the key-loading and publication assumptions.

The proofs assume valid indexed links where required, faithful typed
host reads, representable arithmetic and rounding, the modeled ABI and
live values at block boundaries, disjoint aligned memory, adequate
resources and atomic host settlement. The image, source projection and
signed history must describe the same invocation. No theorem here
authenticates a deployed instance, proves the host VM implementation or
cryptographic primitives, ensures erasure, covers timing or unmodeled
logs, or enforces scanning in an external client.

## Reproduction

Use `make verify-lean-c10` to build fresh images and check their
[C10 bindings](CODE_C10.md). To run the planner checks alone, set the
path below to a build directory containing `dlmm/dlmm_pool.to`.

```sh
(cd formal && lake build SoraSwap.CodePlanEvidence)
SORASWAP_C10_ARTIFACTS=/path/to/build/artifacts/compiled \
  python3 -B -m unittest discover -s tests -p 'test_code_plan_*.py'
```

The [compiled-image test](../tests/test_code_plan_image.py) compares
the instruction ranges and asks the Lean kernel to verify the planner
and arithmetic checks for the selected bytes. With a synthetic pool
snapshot and arbitrary initial heap, it proves that 300 input units
produce 278 output units and two records. Raising the minimum to 279
rejects the plan. Without `SORASWAP_C10_ARTIFACTS`, that test is
skipped. The remaining tests cover
[image mutations](../tests/test_code_plan_image.py),
[helper branches and store order](../tests/test_code_plan_helpers.py),
[typed snapshots](../tests/test_code_plan_snapshot.py) and
[execution and rollback](../tests/test_code_plan_execution.py).
In the capped example the plan spends 230 units for 215 output.
Requiring the full 300 then rejects.
