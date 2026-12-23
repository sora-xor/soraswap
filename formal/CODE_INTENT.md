<!-- SPDX-License-Identifier: Apache-2.0 -->
# Intent settlement from the signed request to the ledger

The [intent settlement router](../contracts/intents/settlement_router.ko)
holds the maker's input until a successful fill or cancellation. Lean
checks the following behavior against the local image and the host
model described below.

| Entry | Word | Effect on success |
| --- | ---: | --- |
| `hajimari` | 1178 | Store distinct custody and fee accounts. |
| `open_intent` | 1783 | Deposit the maker's positive input into custody and register a fresh ID. |
| `cancel_intent` | 195 | Return all of the open deposit to the authenticated maker. |
| `fill_intent` | 485 | Check price, slot, solver and scale. Deliver output, pay the solver, then pay the fee account. Record the fill. |
| `intent_state` | 1297 | Return the ten public fields listed below. |
| `router_config` | 2168 | Return both accounts. |
| `main` | 1705 | Return one. |

## Payment rules

Opening requires distinct assets, a positive minimum, a fee between
0 and 10,000 basis points inclusive, a deadline at or after the current
height and a nonnegative nonce. The ID must be unused. The nonce is
stored and disclosed. **Single completion is enforced by the ID and
the stored status.** The proof makes no claim of nonce uniqueness.

A fill needs at least the stated minimum, and the deadline slot is
inclusive. The solver cannot be custody, even when the entire deposit
goes to fees. If the maker is the solver, the output still passes the
minimum and precision checks and is recorded. No output transfer is
necessary in this case.

For input amount `q`, fee rate `b` and positive input tick `t` in the
model's units of 10⁻²⁸, the fee is `floor(q × b / (10000 × t)) × t`.
The solver receives `q − fee`. [Rounding proofs](SoraSwap/CodeIntentScale.lean)
bound the floor error by one tick, preserve tick alignment and prove
the two input legs sum to the deposit. For example, 260 units at
3,333 basis points with tick 10 pay 180 to the solver and 80 to
the fee account. A zero leg generates no packet. A missing definition
aborts the corresponding precision check. A registered asset with no
scale uses 28 decimal places.

## From instructions to state

1. The [source checker](../scripts/check_code_sources.py) generates
   `intentPrograms` from the compiled bundle. The
   [image certificate](SoraSwap/CodeIntentImage.lean) requires at least
   one matching image and checks every matching file, its entry
   addresses, access masks and roles. The [ABI](SoraSwap/CodeIntentABI.lean)
   covers callable shapes, 15 fields, literals and the 16 declared
   errors. The [instruction blocks](SoraSwap/CodeIntentBlocks.lean)
   cover words 1 through 2194, including five helpers. The interpreter
   starts at a named method. The host selects the entry and supplies
   the frame.
2. The [machine](SoraSwap/CodeIntentMachine.lean),
   [step function](SoraSwap/CodeIntentStep.lean) and
   [services](SoraSwap/CodeIntentServices.lean) track registers, memory,
   nested calls, returned cells, queries and proposed effects. The
   [trace theorem](SoraSwap/CodeIntentTrace.lean) uses kernel reduction
   for all 129 [symbolic paths](SoraSwap/CodeIntentSpec.lean). These
   include missing fields, aborts and some combinations that a
   well-formed, freshly deployed router cannot reach.
3. [Selection](SoraSwap/CodeIntentSelect.lean) uses the typed call,
   selected row, slot and definition registry. The [guard proof](SoraSwap/CodeIntentGuards.lean)
   establishes that every observed answer agrees with that frame.
   [Replay](SoraSwap/CodeIntentReplay.lean) allows all other replies
   to vary. [Execution](SoraSwap/CodeIntentExecution.lean) therefore
   gives the selected trace when the interpreter runs on the frame
   host, with no path supplied to the interpreter.
4. The [decoder](SoraSwap/CodeIntentDecode.lean) requires a successful
   return and matches the ordered keyed writes, value schemas and
   transfer packets. The only transfer site is word 1768, opcode 44,
   scope zero. The [proposal proof](SoraSwap/CodeIntentPlan.lean)
   checks the exact source, destination, asset and quantity of each
   nonzero leg. [Posting](SoraSwap/CodeIntentPosting.lean) and
   [commit](SoraSwap/CodeIntentCommit.lean) connect these packets to
   the [ledger](SoraSwap/Ledger.lean). A denied payment discards the
   complete proposal, including any earlier successful legs and all
   row updates. The [journal proof](SoraSwap/CodeIntentJournal.lean)
   reconstructs the committed packets from the resulting row.

## Histories and recovery

[Deployment](SoraSwap/CodeIntentDeployment.lean) starts with an empty
book, distinct routing accounts and the original ledger. Neither
account is rewritten by any other method. The [history](SoraSwap/CodeIntentHistory.lean)
and [compiled batch](SoraSwap/CodeIntentBatch.lean) proofs compare
every attempted call, including failures, with the router projection
in [EscrowExecution](SoraSwap/EscrowExecution.lean). With consistent
registered scales and the appropriate initial invariants, they preserve
supply, backing and the excess of custody balances over outstanding
deposits. The reserve equation uses a duplicate-free set of IDs
covering all attempts. Each user's balance equation accounts for
debits and credits separately, including accounts with multiple roles.

[Partial registries](SoraSwap/CodeIntentPartial.lean) only need to agree
with configured ticks for definitions they return. Successful calls
replay in order from the same initial state. Opening queries only the
input definition. Filling queries both. [Recovery](SoraSwap/CodeIntentRecovery.lean)
allows availability to change on every attempt. From an empty book and
a backed ledger, an open deposit can be cancelled exactly when the
caller is its maker, has AssetOps permission and receives the required
ledger grant. This applies after expiry and during a definition outage.
The first admitted fill or cancellation closes the ID for every later
call. These are state transition guarantees. They do not ensure that
a transaction will be included or granted.

## User data and keys

**Public data.** The [read proof](SoraSwap/CodeIntentRead.lean) gives
the ten returned values in order. They are registration, status,
input amount, minimum output, fee rate, deadline, nonce, solver
presence, output amount and fee. The state view omits the two asset
IDs, maker and solver identities, opening and fill slots and balances.
Configuration exposes both routing accounts. Equality of these public
results characterizes equality of all adaptive view-only sessions.

**Signed calls.** The [signed request proof](SoraSwap/CodeIntentSigned.lean)
binds the decoded ID and arguments to the actor, route, approved body
and retained offer. The [approval proof](SoraSwap/CodeIntentApproval.lean)
connects each selected journal position to the earliest matching
delivery, signature and exact image proposal, including the surrounding
legs of a multi-payment fill. It assumes a coherent credential
directory, a successful shared history check, the body codec and
the posted-history checks stated in the theorem.

**Host visibility.** The [access bounds](SoraSwap/CodeIntentFootprint.lean)
include abort paths. [Receipts](SoraSwap/CodeIntentReceipt.lean) resolve
the ordered host publications, which can expose accounts, assets, fee
rates and quantities. Two payments can already have been proposed
before a late self-transfer abort in a misconfigured frame. Rollback
does not erase those observations. The [redaction proof](SoraSwap/CodeIntentPrivacy.lean)
shows which record fields suffice to reproduce the host report. For
example, a fill does not require the stored nonce or opening slot.

**Adaptive calls.** [Session scope](SoraSwap/CodeIntentSession.lean)
requires equal occupancy for IDs that can be opened, equal terms and
terminal bits for IDs that can be closed, and equal public rows for
IDs that can be queried. With fixed public inputs, [adaptive responses](SoraSwap/CodeIntentAdaptive.lean)
agree exactly when admission bits do. [Funding](SoraSwap/CodeIntentFunds.lean)
and [isolation](SoraSwap/CodeIntentIsolation.lean) prove agreement
under matching registration and payer balances and compatible
admission decisions at each intermediate ledger. Payers include
custody and possible opening and filling actors. Other balances may
differ. Accounts outside the payer set can only receive credits.
The checked-scale version also requires supplies within capacity.

**Rendered output.** [Release](SoraSwap/CodeIntentRelease.lean)
checks the entire stream, including adjacent chunks, escaped text,
key encodings and binary key material. The [output theorem](SoraSwap/CodeIntentOutput.lean)
allows changes to the credential store, signer population and
protected strings. For related sessions and a fixed renderer, the
scan can change whether output is released. If both succeed, the
bytes agree and satisfy both sets of exclusions.

## Reproduction and limits

Run `make verify-lean` from the repository root. The
[verification runner](../scripts/verify_lean.sh) includes the
[axiom audit](Audit.lean), the [continuity checks](../scripts/check_asset_continuity.py)
and [mutation tests](../tests/test_asset_continuity.py). Focused tests
cover [image binding](../tests/test_code_intent_image.py),
[deployment](../tests/test_code_intent_deployment.py),
[ordered payments](../tests/test_code_intent_commit.py),
[histories and scale](../tests/test_code_intent_history.py),
[sparse registries](../tests/test_code_intent_partial.py),
[recovery](../tests/test_code_intent_recovery.py),
[signed requests](../tests/test_code_intent_signed.py),
[public views](../tests/test_code_intent_read.py),
[receipts](../tests/test_code_intent_release.py),
[adaptive isolation](../tests/test_code_intent_isolation.py) and
[output coverage](../tests/test_code_intent_output.py).

The proofs assume faithful host operations and storage, a fresh
installation, separate intent and escrow books, authenticated callers
and heights, correct name and asset resolution, representable arithmetic,
adequate resources and atomic commit. The output guarantees require
coverage of every emitted byte, relevant credential, sensitive string
and modeled encoding. They do not establish secrecy of public data,
unobserved logs, process memory or side channels. Cryptographic
implementations, the native VM and deployed chain behavior remain
outside this proof.
