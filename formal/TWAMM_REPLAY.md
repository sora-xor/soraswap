# TWAMM child call replay

[TwammReplay.lean](SoraSwap/TwammReplay.lean) connects the ordered calls
from the [hook](../contracts/dlmm_hooks/hook_manager.ko) to the
[router](../contracts/dlmm/dlmm_router.ko) with the pool and ledger models.
The results apply to one atomic tick, including the effects of earlier
slices on later calls. This use of replay means offline reconstruction.

[Online TWAMM settlement](TWAMM_ONLINE.md) extends the replay result.
It derives the replies in order and submits the queued transfers together.
Its success proof constructs the corresponding replay trace. On failure
the model distinguishes child refusal from later denial of the batch.

## What determines the next result

A `Host` fixes the market, participants, configuration result, admission
function, asset ticks and a deterministic reader of the current pool.
`Call` distinguishes the configuration view, the quote view and the two
route directions. A quote includes amount, input direction and minimum.
For a route, direction identifies the entrypoint and the arguments are
amount and minimum. Configuration replies retain only the hook's decision
about the asset pair and pause flag.

The interpreter `replay` records each attempted call and its optional reply.
The first failure stops execution. Views leave the pool and ledger unchanged.
A route uses `SwapExecution.execute` with full fill, then `Ledger.run` on the
four ordered movements through the router. `SwapHistory.swapped` updates
the cursor, inventory and ledger before the next child runs.

All theorem names below belong to `SoraSwap.TwammReplay`.

| Theorem | Result |
| --- | --- |
| `reconstruct` | For a `Trace` witnessed by the pool reads, calculations, movements and any final rejection, replay of just its requests reproduces the replies and optional final state. |
| `determined` | With a fixed host and opening state, two such traces with equal ordered requests have equal replies, success or failure and optional final state. |
| `continue_from` | Any continuation of a successful prefix runs from that prefix's post-state. This holds for any number of mutations and intervening views. |
| `route_iff` | Given a successful zero-minimum quote, returning that amount at the specified final state is equivalent to meeting the route minimum and completing all four movements with the corresponding pool update. |
| `rollback` | A failing next child after a successful prefix ends the trace at that child and `commit` returns the opening pool and ledger, regardless of the remaining requests. |
| `history` | For a bound venue, each successful prefix extends the pool's `SwapHistory.History`. Its state can be provisional. |

## Scheduled batches

`calls` uses [TwammTick](SoraSwap/TwammTick.lean)'s selected orders.
An on-time scan probes configuration once if it reaches a routable order.
The open-venue scan identifies that probe even if a closed venue then
stops the actual scan. Small or late slices issue no child calls. A quote
below the computed threshold produces a skip. A failed quote aborts the
tick. The hook uses a zero minimum for the quote and the order's computed
minimum for the route.

`checked` takes a successful `Trace` for this schedule and a `Layout`
identifying the ticket, direction and scales for each selected order.
The next ticket must remain available after replacing any earlier row.
The trace supplies evidence for the observed quote and route returns
separately. Lean proves that both reads use the same unchanged snapshot,
that the two outputs coincide and that there exists a corresponding
[TwammPool.Batch](SoraSwap/TwammPool.lean). With the existing funding,
snapshot and binding premises, that batch yields the pool and hook histories.

The model assumes faithful inputs, representable arithmetic, stable router
and pool bindings, admission at each ledger state, and no reentry or
unmodeled concurrent effects. `Trace` requires a matching snapshot on each
successful quote and route. Scheduler inputs, including observed values,
must describe the actual calls. The request list alone cannot identify hook
rows or distinguish orders with identical calls. Atomic commit is the
model's rule. This proof does not verify host rollback, compiler behavior,
ABI serialization, gas, router history metadata or scheduling on a live chain.

[Local bytecode comparison](BYTECODE.md) passed all 50 obligations for
the tick and 41 each for the pool quote and the three imported pool swaps.

## Offline example

[The kernel fixture](../tests/test_twamm_replay.py) starts with the seeded
pool from [TwammExample](SoraSwap/TwammExample.lean) and funds two orders
in opposite directions. All amounts below are multiples of 10¹³ ledger
units, which keeps the position above the pool's minimum size. The first trades 100 base for 99 quote, leaving
1,099 base and 901 quote in reserves. The second trades 100 quote for
99 base. Lean constructs both histories and checks that hook custody has
99 of each asset and the pool vault has 1,001 of each, including fees.

Denying the third transfer of the second route restores the opening
state. A separate 950-unit quote succeeds on the opening pool and fails
after the first fill, exercising rollback on a view. The fixture also
checks a changed route minimum, a closed venue and late recovery.

```sh
(cd formal && lake build SoraSwap.TwammReplay)
python3 -B -m unittest discover -s tests -p 'test_twamm_replay.py' -v
```
