# DLMM router proofs

The local bytecode gate builds `routeBundle` and `binPrograms` from the compiled images,
their callable and entrypoint tables, the nested call certificates and
the source plans. [CodeRouteBundle](SoraSwap/CodeRouteBundle.lean)
and [CodeBinBundle](SoraSwap/CodeBinBundle.lean) require a router
image to be present. They check every such image and
the declared access role of each method below. PCs are instruction
indices from the beginning of the code section.

| Method | PC | Property |
| --- | ---: | --- |
| `quote_bin` | 688 | Signed bin price, fees, scales, floors and cap for one offer |
| `quote_direct` | 1209 | Validated full-fill request to the pool and the returned amount |
| `route_exact_in_base` | 1444 | Direction 1 and the original amount and minimum |
| `route_exact_in_quote` | 1467 | Direction 0 and the original amount and minimum |
| `route_swap` | 1490 | Both directions, rejection, transfers, return and history |
| `select_best_quote` | 1860 | Greater quantity, with the direct argument selected on equality |
| `set_nested_transfer_permission` | 1886 | Owner check, permission name, recipient lookup and grant or revoke |
| `set_paused` | 1984 | Pause and resume authority, legal values and the single state write |
| `swap_history_head` | 2083 | Exact counter |
| `mirror_swap_history` | 385 | Six public fields, missing row error and defaults |

## From the image to a payment

[CodeRouteMachine](SoraSwap/CodeRouteMachine.lean) follows both arms of
symbolic branches. It checks frame allocation, argument and return tables,
saved registers, literal roles, transfer scope and the complete instruction
sequences that populate the heap argument blocks for nested calls.
[CodeRouteTable](SoraSwap/CodeRouteTable.lean) compares the resulting
programs with the expected guards, operands and effects. The child
targets use the same checked physical call sites, binding digests and
interface ordinals as the [nested call proof](CODE_TARGETS.md).

[CodeRoutePrograms.refinement](SoraSwap/CodeRoutePrograms.lean) gives
the result for an arbitrary pool response, including rejection. The
validation helper at 2101 checks the pause flag, positive input, direction
and input precision. A negative direction cannot turn into zero. The
asset-scale helper at 116 rejects unreadable definitions and uses 28
when a readable definition has no scale. Quantities count units of 10⁻²⁸.

The direct quote calls the pool at 1252 with the full-fill flag set.
The writer calls the common implementation at 1513. It debits the
captured trader, passes the amount and minimum unchanged to one of the
two [pool calls](CODE_ORIGINS.md#the-router-on-both-swap-directions),
credits the trader with the returned quantity of the opposite asset
and calls the history writer at 1269 with that quantity.

[CodeRoutePool](SoraSwap/CodeRoutePool.lean) states the additional
premises needed for the minimum-output and quote-agreement results.
The decoded trader, accounts, address and directed assets must match the
venue. The router must be unpaused and its input precision must agree
with the venue. The child must answer the relevant requests according
to [SwapExecution](SoraSwap/SwapExecution.lean) on the same snapshot.
The model supplies an example child satisfying that premise. An
arbitrary child reply has no such price guarantee.

[CodeRouteLedger](SoraSwap/CodeRouteLedger.lean) expands a full fill
into four ordered movements. The trader pays the router, the router
pays the pool vault, the vault pays the router and the router pays the
trader. A failing ledger step discards the entire proposal including
the history write. With an approved quote and separate accounts,
[CodeRouteApproval](SoraSwap/CodeRouteApproval.lean) proves the exact
debit, minimum credit, unchanged router balances and agreement with
the approved instructions. The indexed result also bounds visits,
checks the bin changes and splits input into deposits and fees.

The [bin quote and replay proof](CODE_BIN.md) extracts `quote_bin`
and its price loop from the same router image. A second calculation
follows the pool's forward cursor. Given matching prices, scales
and links, both calculations agree on visits, fees, reserve changes
and the final debit and payout. Each changed history row in the
audited history can be repriced against its pre-payment snapshot.

## Administration

[CodeRouteControlEval](SoraSwap/CodeRouteControlEval.lean) requires
host admission as an admin. Only the owner can resume. Either the
owner or guardian can pause. [CodeRouteAuthority](SoraSwap/CodeRouteAuthority.lean)
proves that any sequence without an admitted owner resume preserves a
pause and blocks all three swap writers and the direct quote when they
read the resulting flag.

Only the owner may change nested permissions. The router checks that
the supplied JSON has name `CanTransferAsset`, calls the pool's
`execution_account` at 1944 and submits the **entire supplied JSON**
for that account. The model treats accepted changes as assignments
keyed by the exact account and payload. It proves preservation of
unrelated rights. Other JSON fields, permission scope, the correctness
of the returned account and native grant semantics need separate checks.

## Public data and signing keys

The swap record is public. [CodeRouteRecordHistory](SoraSwap/CodeRouteRecordHistory.lean)
proves the seven ordered writes, one counter advance, the event and
preservation of previous rows. [CodeRouteMirrorHistory](SoraSwap/CodeRouteMirrorHistory.lean)
proves the return value of the two readers after a series of records.

| Observation | Visible information |
| --- | --- |
| Event payload | Record ID, input and output quantities, minimum and direction |
| Stored and mirrored row | Trader account, direction, input and output quantities, minimum and block height |
| Missing trader field | Error 14, `SwapHistoryMissing` |
| Other missing columns on an existing row | Zero defaults |

[CodeRoutePosted](SoraSwap/CodeRoutePosted.lean) computes the record ID
from the opening head and the number of earlier committed router
payments. A reverted payment or a direct pool swap consumes no ID.
[CodeRouteRelease](SoraSwap/CodeRouteRelease.lean) links that final
readback to the signed ticket, the earliest releasing browser profile
and both signature attestations in an accepted history. With the
shared-key audit and a coherent directory, the observer cannot derive
the charged seed or arbitrary signatures. Later accepted payments
cannot reuse the request or signed message under the same verification key.

The converse starts with a query to the final mirror.
[CodeRouteInterval](SoraSwap/CodeRouteInterval.lean) proves that all
answers outside the newly written range remain unchanged, including
negative indices and partially populated old rows. The opening
freshness condition requires only that no trader cells exist above
the old head. The writer preserves this condition. Without it a
preexisting row above the head can still be readable.

[CodeRouteOrigin](SoraSwap/CodeRouteOrigin.lean) counts successful
nonempty router calls. [CodeRouteAttribution](SoraSwap/CodeRouteAttribution.lean)
proves that every changed reply in an audited history has a unique
source, even for identical swap amounts. Under opening freshness this
covers every successful read above the old head. The source includes
the invocation position, settled ledger, route, approval, quote,
request, earliest profile and delivery. The six returned words agree
with the trader, direction, debit, credit, requested minimum and
supplied height. The balance equations apply immediately around the
identified call. The proof uses the full audited history to identify
the signer. The row by itself carries no signature.

[CodeRoutePrivacy](SoraSwap/CodeRoutePrivacy.lean) allows changes in
prior records, scratch, other host answers and pool internals while the
specified account, asset, head and quote observations stay fixed.
Ledger admission is an additional visible decision.
[CodeRoutePublication](SoraSwap/CodeRoutePublication.lean) transfers
a passing credential and private-text scan to the modeled UTF-8
concatenation of journal fields, history writes, events, the final head
and every newly readable row. It includes checks across field
boundaries and after escape decoding. With stable credential readings
and the specified key export, the proof excludes the emitted key file
and DER encoding from both views. The scan requires actual coverage
of the signing credentials and selected private text.

## Reproduction and limits

Run `make verify-lean-bytecode` from the repository root for the
compiled bundle. The library and axiom audit can be checked separately
with `cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean`.
[CodeRouteExamples](SoraSwap/CodeRouteExamples.lean) uses a synthetic
venue to exercise an accepted quote, a minimum above the quote, refusal
of the third transfer, retry and readback of row 42.

The image proofs use the stated instruction and host models. They
assume isolated frame and heap memory, faithful host reads and return
values, stable identities and snapshots, representable arithmetic,
initialized scalar state, fresh history slots and atomic commit.
The interval theorem takes an opening state and a supplied height for
each posted payment. It does not authenticate chain history.
The [pool proof](CODE_POOL.md) supplies the quote and swap answers
under its stated snapshot and cursor assumptions. The remaining pool
instruction intervals, deployed instance bindings, host enforcement,
cryptographic implementations, process memory, timing and unmodeled
network or log output remain outside these theorems.
