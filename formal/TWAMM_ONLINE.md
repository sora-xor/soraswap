<!-- SPDX-License-Identifier: Apache-2.0 -->
# TWAMM execution with deferred settlement

[`TwammOnline.lean`](SoraSwap/TwammOnline.lean) computes the child requests
of [the hook's native tick](../contracts/dlmm_hooks/hook_manager.ko#L810)
from successive replies. Here “online” refers to computing each next
decision as a reply arrives. The tests run entirely offline.

## Consecutive ticks and owner credits

The [linked proof](../scripts/check_tick_postconditions.py) adds specifications
to a private copy of the hook. It checks the executable tokens against the
original, including the loop and the calls to the router. The [translator](../scripts/check_tick_clauses.py)
checks all twelve tick postconditions against [TickClauses](SoraSwap/TickClauses.lean).
Use a common finite index covering the support of the order maps at every
step. Missing counters read as zero. Presence and the owner with an authority
fallback are checked separately, so an absent order stays distinguishable
from one owned by the caller.

For a contiguous sequence of successful ticks, let `x` and `y` be the
increases in the sums of executed input and executed output. These sums are
over order IDs, including orders completed during the sequence. The bound
adds numeric quantities across directions. It is a conservative limit on
each individual row.

* [History.report](SoraSwap/TickPublic.lean) proves unchanged supply, a
  change of at most `2 × (x + y)` in either direction for each account
  and asset, and a decrease of exactly `x` in total remaining input.
  Each order's executed counters rise together or stay unchanged.
* `History.origin` recovers a particular order when a balance changes.
  The order consumed input and gained output. It kept its owner and, if
  complete, reached its original minimum. A nonzero count left over on
  an early return cannot alone witness a trade.
* [History.credit](SoraSwap/TickCredits.lean) sums output less already
  claimed units for one owner and side. This sum increases by the exact
  new output recorded for those orders, between zero and `y`. Scheduling,
  claiming, cancellation or any intervening edit requires a new sequence.
  These are book credits. They do not by themselves establish withdrawal
  rights, funding or the order of payments.
* `History.no_overfill` and `History.beneficiary` add two premises. The
  opening book requires executed plus remaining input to be at most the
  deposit. This permits a prior refund. It has nonnegative executed input,
  identifies each funded order's owner and has no excess claims. Final
  remaining quantities are nonnegative. Then executed input at every
  intermediate step stays within the original order, and a balance change
  identifies an owner whose unclaimed credit strictly increases. The
  owner need not hold the particular balance that changed.

[Examples](SoraSwap/TickPublicExamples.lean) cover a two-order tick, a
repeated height and the last fill. They exclude a short final payout,
reassignment and marking output claimed during a tick. The examples are
witnesses to the postconditions. Actual quote and transfer order use the
execution model below.

[MapReadFacts](SoraSwap/MapReadFacts.lean) proves the conditions used by
the verifier for quantified map reads. At admitted keys, a zero default
reads the same numeric leaf as `sum`. Read facts valid on the typed domain
can accompany a top-level universal assumption across private calls.
[Counterexamples](SoraSwap/MapReadFactsExamples.lean) show the need for
the typed domain, a valid intermediate state when composing guarded
summaries, and the distinction between zero and other defaults. These
lemmas assume the map representation and type predicates. They do not
verify the Rust translation or the deployed runtime.

## From deposit to claim

The [direct payment check](../scripts/check_twamm_payments.py) verifies a
second copy of the same hook, with extra conditions on `schedule_twamm`,
`cancel_twamm`, `remove_stale_twamm` and `claim_twamm`. It compares executable
tokens, matches the original and extra clauses on every successful exit
and checks 419 obligations over an arbitrary queued ledger. This check
uses no imported method guarantees. A [separate translator](../scripts/check_twamm_payment_clauses.py)
matches [the Lean statements](SoraSwap/TwammPaymentClauses.lean) to those clauses.
It also reads the configuration and order status guarantees for the tick and
the common guarantees for eight methods handling permissions, policy,
trigger configuration, limits, withdrawal mode and limit orders. Each
of the eight keeps every observed TWAMM order row, custody and both
asset definitions, every balance and every supply unchanged.

[TwammPayments.lifecycle](SoraSwap/TwammPayments.lean) follows one scheduled
order through any contiguous sequence of successful ticks and one of two
endings. Either the order has no remaining input and proceeds directly to a
successful claim, or it closes by cancellation or stale removal before a
successful claim. For this sequence Lean establishes the following.

* A fresh order escrows the positive deposit from its owner. Executed input
  plus the refund equals that deposit. Direct completion has no refund.
* Cancellation requires the recorded owner. Stale removal requires the
  skip count to exceed the configured limit and refunds the owner regardless
  of who submitted the removal. Closing clears the remaining input and
  cannot be repeated immediately.
* The successful claimant is the original depositor. The claim pays the
  entire executed output, meeting the original minimum when the refund is
  zero. The remaining and unclaimed amounts both end at zero.
* `Payment.rows` gives the exact ledger debit and credit, and preserves
  every unrelated row and every supply. The identities and coin definitions
  are observed at each payment boundary. The proof does not identify
  different configurations across an intervening tick.
* Another claim fails the public conditions, even after further ticks
  with nonnegative final remaining input. Those ticks also preserve the
  owner, so scheduling the same ID again would violate freshness.
  `Settled.retained` proves that placed minus executed input continues to
  equal the exact refund, and both output and claimed output remain
  equal to the amount paid.

The [two-order example](SoraSwap/TwammPaymentsExamples.lean) starts with
a deposit of nine base units. A fill spends five. Cancellation returns
four base units and the claim pays four quote units, leaving two quote
units in custody for the other order. The stale-removal example assumes
three observed skips with a limit of two. It does not derive those skips.
The negative cases reject an unfunded order, early removal, cancellation
by another user, a diverted payout and a repeated claim.

## Interleaved hook calls

[TwammTrace](SoraSwap/TwammTrace.lean) follows one order through arbitrary
sequences of successful calls to the 13 public mutating methods after
initialization. A step records the input refunded and output paid for
that ID only. A tick uses the linked tick guarantees and the independently
checked configuration guarantee on the **same** before and after books.
A call on another ID must leave the selected row unchanged. Calls can
share assets, accounts and custody.

* `Trace.next_payments` ties each positive refund or payout to an exact
  balance change at that step. The owner, asset direction, custody and
  asset pair come from the opening book. Every step preserves supply.
* `Schedule.account` gives two equalities after any such sequence.
  Remaining input plus executed input plus all refunds equals the
  deposit. Paid plus unclaimed output equals executed output. If no
  refund occurred and the order is filled, output meets the minimum.
* `Schedule.at_prefix` bounds executed plus refunded input at each
  intermediate step by the deposit, assuming the final remaining amount
  is nonnegative. `Trace.no_replacement` prevents rescheduling an existing ID.
* `Close.no_more_refunds` rules out further refunds after either kind of
  closure. `Trace.closed` bounds later claims by the outstanding output.
* `Schedule.single_claim` proves a successful claim consumes all the
  output exactly once. A tick that leaves input remaining must keep the
  order's status. The proof derives that no input remains at the claim,
  because a live order does not satisfy the claim conditions. The claimant
  is the original owner, earlier payouts sum to zero and no later payment
  or claim is possible. These results assume nonnegative final remaining
  input. They do not assume the order was empty before the claim.
* [Trace.accounted](SoraSwap/TwammTraceAccounting.lean) preserves the
  opening accounting conditions for the whole book, including refunded
  orders and unused keys.

The [two-owner example](SoraSwap/TwammTraceExamples.lean) pays two quote units
to the other owner between the first owner's refund and four-unit claim.
Each history counts its own proceeds and both end with no credit left.
A different custody account or a smaller recorded payout fails the check.

The proofs assume faithful amounts and common indices covering all
observed accounts and orders. They require consecutive successful calls,
without reinitialization, unmodeled writes, reentry or upgrades. They
do not prove solvency of a shared account, eventual fills or withdrawal,
host admission or that every supplied postcondition witness is reachable.

## Execution

`prepare` uses [the scan projection](SoraSwap/TwammTick.lean) for order
selection. The first on-time routable slice requires a configuration
reply. A closed venue stops the scan at that slice. Late recovery and
undersized slices issue no router calls. `independent` proves that changing
the opening book's venue flag and price guesses cannot change preparation.

For each selected routable order on an open venue, `walk` quotes a full
fill at zero minimum against the current provisional bins. A low quote
records a skip. Otherwise the synchronous route gate must allow the call.
The proof uses `TwammPool.reprice` to justify using the quoted amount for
the route at the order minimum. A route immediately advances the bin
inventory and pool cursor. Its four principal transfers are appended in
order. The next quote sees those updated bins and the opening ledger.

`run` submits the complete transfer list to `Ledger.run` once, after the
last child returns. The returned trace records attempts for analysis.
Only a committed tick publishes its provisional pool, principal ledger,
hook rows and counters.

| Result | Attempted children | Published projection |
| --- | --- | --- |
| `childFailure` | Answered prefix followed by the first unanswered request | Opening state |
| `settlementFailure` | Every attempted child returned a reply | Opening state |
| `committed` | Every attempted child returned a reply | Settled state |

`responses` and `rollback` prove this failure distinction and restoration.
`admission` proves that even denial of the first transfer cannot remove
later children from the preparation trace when the other inputs stay fixed.

## Proof connections

* `generated` reconstructs the [scheduled calls](TWAMM_REPLAY.md) from
  computed prices and configuration, proves one ordered write per selected
  ID, and shows that preparation preserves the ledger. `queue` identifies
  the full ordered queue with the four movements per answered route.
  `processed_count` equates the batch count to the number of completed
  routes. On an inactive tick the prior counter stays in storage.
* `realize` splits successful final settlement at the actual route
  boundaries. `trace` derives a `TwammReplay.Trace`, and `replay` proves
  the earlier interpreter reproduces both replies and final state.
  This agreement requires successful settlement. Earlier replay checks
  payments at each route, so a denied payment can shorten its transcript.
* `committed` derives a [`TwammPool.Batch`](SoraSwap/TwammPool.lean) and
  the matching sequence of ticket replacements from the same execution.
  `published_row` and `unselected_row` cover the visible row lookup.
* `conservation` proves both asset balances across the pool books and
  hook liabilities, backing of the fee obligations, custody balances,
  unchanged supply and unchanged balances outside the two vaults.
  It also obtains the new pool soundness and hook custody history.

The [prediction proof](PATH_COUNTS.md#from-a-quote-to-a-journal) also
works before settlement. Each completed route contributes exactly four
instructions in order. For any predicted instruction position `i`, the
completed route is at index `i / 4` and the leg at `i % 4`, both zero
based. This counts completed route replies separately from quote probes.

## Signed order histories

[TwammIndexed](SoraSwap/TwammIndexed.lean) constructs the scan from the
live slots and a persistent table of order identities. The `prices`
theorem checks that every successful read came from the intermediate
pool state recorded at that read. The market and price assumptions at
the opening, together with the preserved cache fields, supply the
read evidence. The `indexed_commit` theorem carries a postcondition
through the ordered writes so that the new rows can be used for the
next tick. The index proof uses the bound of one visit per order within
a tick.

[TwammPosted](SoraSwap/TwammPosted.lean) connects the scan to individually
approved calls. It compares the complete transfer list with the posted
batch, carries custody and pool backing across every prefix and bounds
the earliest slot of any later tick. Cancellation, stale removal and
output claims use the retained ticket and evolving amounts. A tick
without a payment ends this interval because it can still update
counters and slots. The [examples](SoraSwap/TwammPostedExamples.lean)
check cancellation after a partial fill, a next-slot finish, refusal
of a repeated tick and rollback of a denied fourth transfer.

## Recovering payments from the published book

[TickReconciliation](SoraSwap/TickReconciliation.lean) starts with a
successful indexed tick. Given the opening book, slot, venue decision
and final rows, `fills` reconstructs every routed call and its result.
The calculation needs no proposed list of fills. Lean proves that
the selected IDs are registered and distinct, the writes follow scan
order and all other rows are unchanged. Both execution counters are
monotone. A filled row consumes the full available slice and receives
positive output at or above its required minimum. A skipped row keeps
both counters, its remaining input, claims and refunds.

For each selected ID, `accumulate` either leaves the ledger untouched
or splits the successful run at that order's four transfers. The
published decrease in remaining input supplies the corresponding
change in `PoolChanges.Scan`. Summing the counter differences over
**all registered IDs** gives the same totals regardless of storage
order. These scalar totals combine directions for the bound. Use
`Reconciled.net` for the per-asset equation. Zero processed orders
is equivalent to zero added output and implies an empty transfer
list and unchanged ledger. Order metadata can still change.

[Three funded orders](SoraSwap/TickReconciliationExamples.lean)
exercise two unequal fills with 2.25 input and 3.6 output at scale 28.
Reversing the two groups of transfers preserves every balance but
fails the tick check. Exchanging the two completed rows preserves
both totals but violates an order's remaining-input equation. The
third order receives a quote of 0.4 against a minimum of 1 on the
next tick. Only its skip count advances among the checked counters.
The pool and admission policy in this example are synthetic.

[NativeDelegatedPost](NativeDelegatedPost.lean) includes the
reconciliation for **every tick** in a certified TWAMM interval.
The continuity check requires a successful nonempty payment for
this entrypoint. From the name and position alone, the proof derives
that payment, its approval and the recovered transfers. `slice`
locates the four principal events for each fill in the compact
record, even when two fills have identical amounts and parties.
Skip-only ticks are checked in the indexed model and end such an
interval. As with the rest of the interval proof, initial storage,
configuration and the correspondence between actual execution and
the projection are assumptions.

## Dispatch with history

[TwammDispatch](SoraSwap/TwammDispatch.lean) independently executes the planned
requests. It receives the method and arguments of each call. It reads the
current provisional pool and runs the swap calculation again at the actual
minimum for a route. It derives replies and effects from that calculation.

* `exact_dispatch` proves agreement with the generated attempt, including
  the first failed child. It requires neither settlement nor a valid opening
  book. `snapshot` covers arbitrary call sequences. Every successful dispatch
  preserves the opening principal ledger, including after multiple routes.
  `overlay` transfers that fact to the generated plan.
* `causal` and `replay` permit an additional admission policy to read the
  complete history of previous calls, replies and queued transfers. Filtering
  the unrestricted result at the first denial gives exactly the same
  attempted calls and provisional outcome as deciding before each call.
  `accepts` checks every history split. `refused` identifies the first
  denied request and proves authorization for all its predecessors.
* `tick` settles the queue reconstructed from the recomputed replies.
  `gate` and `rollback` show how a denial, a child failure or a settlement
  failure restores the opening projection. `success` gives the same
  committed result as `TwammOnline.run` along with the complete permissions
  and the ledger run. `responses` establishes that a child failure ends
  in exactly one unanswered request. All children have answered when
  settlement fails. `TwammDispatch.conservation` gives the funded-market
  guarantees above under the history-dependent policy.

The hook rows, prices and counters still use the generated plan. Only the
child replies, provisional pool updates and transfer list are recomputed.

The extra policy can deny a request. It cannot modify a price, replace a
reply, admit a route denied by the original gate or change the receiver.
The planned calls are pure model inputs. Only the dispatched prefix is
observed. [Local bytecode comparison](BYTECODE.md) passed all 50 obligations
for the tick and 41 each for the pool quote and the three imported pool swaps.

## Assumptions and scope

The proof uses the scan and amount projections checked by
[`check_twamm_tick.py`](../scripts/check_twamm_tick.py) and its companion
source checks. It assumes faithful storage, valid slot indexing and
representable arithmetic. `Layout` locates each selected ticket, direction
and asset scale after earlier row replacements. `Faithful` requires the
actual read snapshots to match pool inventory, active bins, direction
and ticks. Substituting the intermediate principal ledger during successful
replay must preserve those reads. Conservation further assumes a sound
opening pool, funded ticket history and matching venue accounts.

The host, binding and invocation context are fixed. The configuration is
a normalized availability and pair decision. A missing read or failed pool
calculation can deny a quote. The original route gate uses the provisional state and call. The
additional dispatch policy sees the queue reconstructed from this tick's
preceding replies. It does not see unrelated transactions or the queue
of another invocation. Calculations assume a stable price snapshot
between each quote and its route, no reentry and no concurrent writes.
The projection omits host fees, router metadata, resource exhaustion,
error identities, slot-map writes and trigger delivery. Slot management
has a [separate model](SoraSwap/TwammSlots.lean). Atomic publication is a
model rule. These results do not establish compiled dispatch equivalence,
host rollback or production execution.

## Checks

[`test_twamm_online.py`](../tests/test_twamm_online.py) reuses the funded
two-order market. The kernel checks both 99-unit payouts owed, stale input
guesses, a missed minimum, a closed venue, late recovery, a second quote
that fails against changed bins, synchronous denial of the second route
and deferred refusal of the first transfer.

```sh
(cd formal && lake build SoraSwap.TwammOnline)
python3 -B -m unittest discover -s tests -p test_twamm_online.py -v
```

[Dispatch tests](../tests/test_twamm_dispatch.py) deny the second route
only after the first four payments and all prior calls are present.
Removing the configuration reply changes that decision. A separate test
changes a minimum without changing the earlier quote. The route then fails.
The tests also cover denied views, unreachable later requests, successful
settlement and a deferred refusal. A policy allowing fewer than eight
prior transfers accepts both orders. The conservation theorem recovers
the 99 units owed in each direction under that policy.
