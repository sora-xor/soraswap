<!-- SPDX-License-Identifier: Apache-2.0 -->
# Launchpad liquidity executor

[CodeC10SeedLedger.exactCall](SoraSwap/CodeC10SeedLedger.lean) proves that
the checked [executor](../contracts/launchpad/liquidity_executor.ko)
reproduces the [posted model](SoraSwap/SeedPosted.lean) for both direct
and factory seeding. The proof takes a valid outer plan, reconstructs
its two executor payments and checks the full journal with the supplied
ledger grants. [CodeC10SeedLedger.simulate](SoraSwap/CodeC10SeedLedger.lean)
lifts the equality to the batch checker for arbitrary inputs, including
rejections. The model uses an independent sale plan and pool calculation.

## One seed

The executor interprets `amount_in` as the base deposit and `min_out`
as the quote deposit. The immediate caller must be the configured
factory. Both amounts must be positive. The executor must be unpaused.
The following word offsets count from the start of the text section.

| Word | Operation | Effect |
| ---: | --- | --- |
| 542 | `seed_liquidity` | Check pause, factory and deposit amounts |
| 631 | First call to helper at 461 | Stage base from factory to executor |
| 658 | Second call to the same helper | Stage quote from factory to executor |
| 677 | `seed_launchpad_liquidity` | Pass both deposits to the configured DLMM pool |
| 681 | Check returned shares | Abort with error 9 on zero, otherwise update five fields and return shares |

[CodeC10SeedLedger](SoraSwap/CodeC10SeedLedger.lean) checks the comparisons.
The helper proposes a scope-zero transfer at word 501 only for a
positive quantity between distinct accounts. In the posted model the
factory, executor and pool vault are distinct.
The ledger proof composes the staged
pair with the pool deposits. [The failure proof](SoraSwap/CodeC10SeedDisclosure.lean)
distinguishes early refusal from a zero return after both helper calls
and the pool call. No counter write precedes the late failure.
All-or-nothing rollback of tentative transfers requires atomic execution.

[CodeC10SeedRelease.settled](SoraSwap/CodeC10SeedRelease.lean) recovers a
call and pool calculation for each accepted application. The journal may
also include an inventory top-up before the four transfers and treasury
proceeds afterward. Direct calls draw only on the free budget. With a
ready opening state, total asset supply and every executor balance are
unchanged after the batch. The position receives the minted shares.
[CodeC10SeedTotals.window](SoraSwap/CodeC10SeedTotals.lean) counts
one seed per accepted batch and proves exact sums for base, quote,
shares, position growth and total issued shares over arbitrary windows.
It constructs the closing store from the initial store and the sequence
of receipts, then proves that two public reads give the same totals.
A failed call contributes no posted batch.

## Image and control

[CodeC10SeedProgram](SoraSwap/CodeC10SeedProgram.lean) pins all 992
C10 words, including the initial halt, and checks the nine public entry
offsets. [CodeC10SeedABI](SoraSwap/CodeC10SeedABI.lean) checks 11 callable
rows including the two helpers, 14 state descriptors, 34 literals and
the error table. [CodeC10SeedRelease](SoraSwap/CodeC10SeedRelease.lean)
requires the source registry and resolves both imports against a single
DLMM image. The test checks the pool digest over the supplied bytes.
[CodeC10SeedSelectors](SoraSwap/CodeC10SeedSelectors.lean) checks the
nine public selectors and the two pool targets, including byte offsets,
entry kinds, permissions, argument labels, result types and wire schemas.
The instance declarations describe the required permissions. Actual
grants remain a separate premise.
The second call at word 857 selects `execution_account`. The host must
bind the stored `PoolContract` to this target.

[CodeC10SeedMachine](SoraSwap/CodeC10SeedMachine.lean) decodes actual
C10 words with [CodeC10Word](SoraSwap/CodeC10Word.lean) and runs typed
symbolic cells. Stack cells, host calls and observations use the shared
[specification](SoraSwap/CodeSeedSpec.lean). For example, the call at
C10 word 677 has observation label 685. These labels carry no control
flow. The interpreter uses the C10 program counter for every fetch,
branch and helper target. It records helper arguments and checks the
called frames separately.

[CodeC10SeedTrace](SoraSwap/CodeC10SeedTrace.lean) checks all 35 modeled
paths by kernel reduction. [CodeC10SeedReplay](SoraSwap/CodeC10SeedReplay.lean)
proves that changing answers outside a path's recorded host queries has
no effect. This connects the path check to actual comparisons for any
modeled input.
[CodeSeedDecode](SoraSwap/CodeSeedDecode.lean) accepts a successful
plan only after matching the full transcript and its effect sequence.

[Request replay](SoraSwap/CodeC10SeedRelease.lean) checks the registry and
keeps the nested factory grant separate from the outer approval.
[CodeC10SeedAdmin](SoraSwap/CodeC10SeedAdmin.lean) proves the initialization
writes, distinct assets and four separated principals. The initial
state is paused. With admin admission, the guardian or owner may pause
and only the owner may resume. Only the owner can propose granting or
revoking a transfer permission for the pool's returned account. The
contract checks the name `CanTransferAsset`. The host must validate the
rest of the payload, including its scope.

## User data and keys

[CodeC10SeedDisclosure](SoraSwap/CodeC10SeedDisclosure.lean) reconstructs all 14 fields
and the current subject from four public replies. The fifth view repeats
the count. The same proof shows
that two public `liquidity_state` readings enclosing one seed reveal both
deposits, minted shares and the execution slot. Across a longer checked
window they reveal the totals and final slot.

[CodeC10SeedObserver](SoraSwap/CodeC10SeedObserver.lean) proves that an
adaptive reader of these views between management batches sees the same
results after erasing every permission request. The two executions start
from the same store and retain the same pause requests, callers, admin
and acceptance flags, execution subject and observation schedule. The
permission payloads, recipients and grants may differ. A change to the
pause bit is visible in the configuration view. Transaction timing,
management outcomes and later transfers fall outside this observer.
The host sees the payload before
the name check and both accounts in a failed factory comparison.

[CodeSeedSigned](SoraSwap/CodeSeedSigned.lean) binds each journal row
to its position, purpose and decoded request. The direct signer specifies
both deposits. A sale signer specifies the sale and any top-up. The
configured sale plan supplies the pair. [CodeSeedOrigins](SoraSwap/CodeSeedOrigins.lean)
connects browser preparation, signing, deadlines and the accepted body.
[CodeC10SeedRelease.atRow](SoraSwap/CodeC10SeedRelease.lean) recovers the checked
prefix, call, suffix, target and receipt with the original ledger grants.
Its request replay is a reconstruction within an accepted history.
Approval and actual authorization still have to be established.

The observer proof excludes modeled key and password observations.
The [output checks](PRIVACY.md) also require a passing scan of the supplied
raw and decoded chunks with the complete relevant credentials, events,
codecs and sensitive text. No theorem establishes secrecy of public
balances, physical key custody or cryptographic hardness.

## Assumptions and checks

The model assumes faithful host services, fresh deployment, isolated
frames, consistent state and identity resolution, representable inputs and
cumulative results, sufficient resources and atomic nested execution. It assumes that the
deployed receiver matches the checked target. The pool calculation uses
[Liquidity](SoraSwap/Liquidity.lean) and the enclosing sale uses
[SaleActivation](SoraSwap/SaleActivation.lean). The executor proof does
not execute either contract's full VM program. The journal window needs
a complete history with fixed configuration and no omitted changes.
The ledger projection computes the pool terms before preparing a journal.
It proves the accepted result and rollback. The first error to surface
when several checks fail depends on runtime ordering. The history scanner
treats posted batches as admitted. The signed application proof separately
requires the actual grants. The browser and observer results depend on the stated directory,
signing and event checks. Native VM equivalence, external software,
side channels and live deployment are outside this result.

Run `make verify-lean-c10` to build a fresh executor and pool and run
the focused tests on those bytes. The `CodeSeed` instruction fixtures
exercise the shared model on synthetic data. Only the C10 reader handles
compiled executor files. With no compiled pair the focused suite skips
the retained-image cases. A partial pair fails the image test.

Run `python3 -B -m unittest discover -s tests -p 'test_code_seed_*.py'`
for the focused suite or `make verify-lean` for the repository workflow.
See the tests for [image binding](../tests/test_code_seed_image.py),
[transcripts](../tests/test_code_seed_trace.py),
[management](../tests/test_code_seed_admin.py),
[public replies](../tests/test_code_seed_views.py),
[ledger commits](../tests/test_code_seed_commit.py),
[signed arguments](../tests/test_code_seed_signed.py),
[origins](../tests/test_code_seed_origins.py),
[replay](../tests/test_code_seed_release.py) and
[disclosure](../tests/test_code_seed_disclosure.py).
