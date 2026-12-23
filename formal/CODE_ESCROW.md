<!-- SPDX-License-Identifier: Apache-2.0 -->
# Conditional escrow from initialization to payout

[ConditionalEscrow](../contracts/escrow/conditional_escrow.ko) has one
transfer instruction. The public methods reach it with different
sources and destinations. Lean checks the following behavior against
the local compiled image.

| Entry | Word | Effect on success |
| --- | ---: | --- |
| `hajimari` | 1193 | Store the supplied custody account and request the settlement trigger permission for the deployment authority. |
| `open_escrow` | 1374 | Transfer the positive deposit from the authenticated maker to custody. Store a new offer with a positive condition code and no past deadline. |
| `accept_escrow` | 1 | Require the stored taker as caller. Pay that account from custody for a matching live offer. |
| `native_by_call_settle` | 1305 | Use the event ID and condition. Pay the stored taker even if the trigger caller differs. |
| `cancel_escrow` | 590 | Only the maker may cancel an open offer. Return the principal to the maker. |
| `refund_expired` | 1652 | After a positive deadline, return the principal to the maker regardless of who requested the refund. |
| `escrow_state` | 891 | Return occupancy, amount, expiry, condition, status and the sum of the accepted and refunded slots. |
| `escrow_config` | 873 | Return the fixed custody account. |
| `main` | 1227 | Return one. |

Acceptance is possible at the expiry slot. Refund requires a later
slot. A zero expiry never expires. Custody cannot fund an offer
to itself. An offer naming custody as taker can be funded, but a
positive acceptance would transfer to itself and abort. The maker
can still cancel. A zero leg in a supplied initial state skips the
transfer. From an empty book, successful opens always have positive
amounts.

## What Lean runs

The [source checker](../scripts/check_code_sources.py) generates
`escrowPrograms` and `escrowSetup` on the same compiled subject. The
[image proof](SoraSwap/CodeEscrowImage.lean) requires a matching
file and checks every matching image. It binds the eight public
methods to entry addresses, principal masks and the access table.
[Callable and data checks](SoraSwap/CodeEscrowABI.lean) cover the
three helpers, ten state fields, numeric and schema literals, event
keys and the declared abort table. The [program](SoraSwap/CodeEscrowBlocks.lean)
contains 1,955 instruction words, including scoped transfer at 1290.
The [initializer](SoraSwap/CodeEscrowInit.lean) checks the other 34
function words, the constructor signature and address, and the
framed permission JSON with checksum and digest. The function checks
start at word 1 and do not execute the image preamble.

[Deployment](SoraSwap/CodeEscrowDeployment.lean) decodes the write
and grant arguments. It requires successful storage and grant
decisions together. The stored account comes from the constructor
argument. The recipient of `CanExecuteTrigger` for
`soraswap_escrow_settle` comes from the deployment authority.
No later public path writes the custody field, even provisionally.
`verified` links those facts to later accounting and readback for
every finite list of calls.

The [machine](SoraSwap/CodeEscrowMachine.lean) tracks registers,
stack slots and typed symbolic cells. Its [instruction decoder](SoraSwap/CodeEscrowStep.lean)
and [host services](SoraSwap/CodeEscrowServices.lean) produce an
ordered log and the returned registers or abort. The [trace theorem](SoraSwap/CodeEscrowTrace.lean)
checks all 74 [specified paths](SoraSwap/CodeEscrowSpec.lean) by
kernel reduction, including malformed events, incomplete records and
self-transfers. These are path classes. Amounts, account IDs, slots
and book sizes are unrestricted by the test fixtures.

[Selection](SoraSwap/CodeEscrowSelect.lean) starts from the caller,
arguments, event, custody and the selected row. [Guard evaluation](SoraSwap/CodeEscrowGuards.lean)
computes the replies to reached host queries and checks that the
execution gives the selected trace. [Replay](SoraSwap/CodeEscrowReplay.lean)
allows arbitrary different replies off that trace. The typed book
models absent or complete records. Partial-field abort traces are
checked separately.

## Payments and history

The [decoder](SoraSwap/CodeEscrowDecode.lean) checks the complete
write sequence, return, transfer PC, operation and scope, then decodes
the operands. For a checked image, the [proposal theorem](SoraSwap/CodeEscrowPlan.lean)
proves that the recipient and amount match the offer rules.
[Commit](SoraSwap/CodeEscrowCommit.lean)
also checks AssetOps, ID correlation and ledger admission. On a
failed call the book and ledger stay together at their previous state.
An attempted positive self-payment on exit shows why this matters.
Two writes are already in the trace when the helper aborts.

[Journal reconstruction](SoraSwap/CodeEscrowJournal.lean) ties the
committed offer and result to the transfer list and return quantity.
[History](SoraSwap/CodeEscrowHistory.lean) preserves attempts in order,
including one decision per rejection. Removing the rejected attempts
gives the same final state. [Batch execution](SoraSwap/CodeEscrowBatch.lean)
relates the compiled calls to that history.

* Each ID admits at most one open and one exit. Replaying a closed ID
  fails even with a different caller, event or admission rule.
* From a fresh book with a backed ledger, asset supply stays fixed.
  For each asset, closing custody balance equals starting custody
  balance plus open principal. The finite sum can use any list without
  duplicates containing all accepted IDs. With prior obligations, the
  corresponding equality preserves the original custody surplus.
* For each noncustody wallet, final balance plus deposits equals
  initial balance plus credits reconstructed from accepted payments.
* [Recovery](SoraSwap/CodeEscrowRecovery.lean) characterizes cancellation
  and refund on every reachable book starting from a backed ledger.
  The maker of an open offer can cancel with AssetOps and the exact
  repayment grant, including when custody is the taker. If both cancellation
  and refund are admitted from the same state after expiry, their
  ledger results agree. Each blocks the other, and the status records
  which exit won. This gives a payable next call without guaranteeing
  eventual inclusion.
* The optional [scale check](SoraSwap/CodeEscrowScale.lean) preserves
  the entire ordinary batch result, including its decisions, exactly
  when every accepted transfer fits its asset scale. It assumes fixed
  scales and a safe starting ledger. Stored amounts need valid initial
  rows, and finite reserve bounds require covered obligations.

## Signatures and trigger arguments

[Signed calls](SoraSwap/CodeEscrowSigned.lean) bind the authority,
contract, route and ABI fields to the request and browser preparation.
[CodeEscrowApproval.atRow](SoraSwap/CodeEscrowApproval.lean) locates any payment
in a checked journal, including the earliest matching browser delivery.
It recovers the actual escrow invocation, committed row, return and
payment and relates them to the final offer. It requires a ready initial
book, a coherent credential directory, the checked body codec, a
successful shared signer audit and a successful posted-history scan.

The signed trigger method has no ID or condition arguments. The
[compact payload check](SoraSwap/CodeEscrowEvent.lean) covers the
UTF-8 argument object used by [the smoke script](../scripts/smoke_escrow.sh).
It requires exactly `escrow_id` then `condition_code` as canonical
string leaves. With a fixed manager that recognizes the name,
successful selection determines a unique ID. The theorem for an
approved trigger requires the decoded bytes to agree with the
authenticated event. This local format check
does not authenticate delivery, prove host JSON behavior or generate
native completion evidence.

## User data and keys

The [readback proof](SoraSwap/CodeEscrowRead.lean) decodes all six
state fields. An absent row returns six zeros. **The condition code is
public.** The view omits the maker, taker, asset, opening slot and
caller. The [footprint](SoraSwap/CodeEscrowFootprint.lean) bounds
lookups, writes and publications separately for each path. A
[receipt](SoraSwap/CodeEscrowReceipt.lean) includes symbolic trace,
ordered concrete publications and proposed transfers and return.
Trigger extraction publishes the supplied JSON to the host, including
any extra information it contains.

[Row privacy](SoraSwap/CodeEscrowPrivacy.lean) proves which fields
can be hidden from this receipt. For instance, a duplicate open needs
only occupancy, an acceptance can omit the maker, and a refund can
omit the taker and condition. The host trace and the public query
result are distinct observations. No storage confidentiality is assumed.

The [session relation](SoraSwap/CodeEscrowSession.lean) separates
keys probed for creation, exits and views. For a trigger the exit
scope includes the actual event lookup, even if journal correlation
will fail. [Adaptive callers](SoraSwap/CodeEscrowAdaptive.lean) can
branch on any previous reply. For the same plan, image
and configuration under scoped agreement, two sessions give identical
replies exactly when their writer admission bits agree.
[Transfer funding](SoraSwap/CodeEscrowFunds.lean) and
[isolation](SoraSwap/CodeEscrowIsolation.lean) remove this last
condition for a public admission rule. Asset registration must agree,
as must balances for custody and every potential depositor. Other
balances and supplies may vary. With scale checking both supplies
must remain within capacity. The contract does not enforce these
comparison conditions as an access policy.

[Release](SoraSwap/CodeEscrowRelease.lean) checks the entire rendered
stream, including adjacent chunks, for the approved signer, earliest
delivery, active signers and listed idle profiles. The proof covers
the modeled key encodings, raw and escape-decoded bytes, and supplied
sensitive strings and codecs. [Output equivalence](SoraSwap/CodeEscrowOutput.lean)
allows credentials and protected lists to differ. For the same renderer
and surrounding chunks, two successful scans under the stated
agreement produce identical bytes protected for both populations.
Whether a scan rejects is itself observable.

## Reproduction and limits

Run `make verify-lean` for the model and regression checks. Use
`make verify-lean-bytecode` to rebuild and check local image evidence.
The [continuity check](../scripts/check_asset_continuity.py) pins
definitions and theorem statements. The executable tests cover
[image binding](../tests/test_code_escrow_image.py),
[constructor mutations](../tests/test_code_escrow_init.py),
[deployment](../tests/test_code_escrow_deployment.py),
[host answers](../tests/test_code_escrow_guards.py),
[commit and rollback](../tests/test_code_escrow_commit.py),
[histories](../tests/test_code_escrow_history.py),
[competing exits](../tests/test_code_escrow_recovery.py),
[scale](../tests/test_code_escrow_scale.py),
[signed requests](../tests/test_code_escrow_signed.py),
[trigger bytes and receipts](../tests/test_code_escrow_release.py),
[adaptive sessions](../tests/test_code_escrow_adaptive.py) and
[credential changes](../tests/test_code_escrow_output.py).

The results assume fresh installation, separate escrow and intent
books, faithful storage and host services, canonical name and asset
resolution, authenticated callers, permissions, slots and events,
representable arithmetic, adequate resources and atomic commits.
The output results require complete observation and coverage of
the actual emitted bytes and sensitive inputs. Unmodeled encodings,
logs, process memory, side channels, cryptographic implementation
security and deployed chain behavior remain outside these proofs.
