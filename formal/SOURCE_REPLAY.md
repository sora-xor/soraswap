# Replaying asset operations from signed requests

A reviewer who knows the opening principal ledger, the ordered committed
requests and the source evidence can recompute every nonempty batch. The
reviewer can also compute an individual wallet statement. These are Lean
models. They do not send transactions, publish statements or handle live
keys.

[Committed payment recovery](BRANCH_RECOVERY.md) handles all 87 writers
when the chosen source path is unavailable and every listed call posted
a nonempty batch. It checks the additional product inputs for 18 of them.

## What the reviewer needs

| Input | Purpose |
| --- | --- |
| Request list | Each item contains the credential index and the complete canonical request, including the submitted bytes, network, clock and nonce. The execution audit supplies commit order. |
| Directory and identifiers | Map the credential to an account, resolve the submitted address to a deployment, and resolve account and asset identifiers. |
| Source inventory | The current writer ABI, paths, helper arguments, and amount rules. [The generator](../scripts/check_asset_access.py) specializes the theorems to this checkout. |
| Execution evidence | The chosen source path per ticket, storage reads, scale and other calculation inputs. Supply pool, hub or paid tick snapshots for the methods that use them. |
| Opening ledger | Policies, balances and supplies for replay. For the wallet report alone, only the opening balance of the selected wallet and asset is needed once the committed requests are known. |

[SourceBatch.predict](SoraSwap/SourceBatch.lean) reads the submitted body,
validates the ticket and checks membership of its entire path. It builds
the operations and checks their alignment with that path. The function
takes neither the typed approvals nor the proposed instructions as inputs.

If the chosen path is unavailable, [payment recovery](SITE_RECOVERY.md)
enumerates the distinct successful predictions under the remaining
inputs. It can reconstruct a unique payment or check the maximum debit
across alternatives. [Replay without paths](SITE_RECOVERY.md#replaying-committed-requests)
checks all surviving batches in ledger order. The original audit supplies
the order and ties those requests to committed calls.

* [SourceWrite](SoraSwap/SourceWrite.lean) follows helper arguments and
  resolves account and asset operands. It builds single-use registration,
  transfer, mint and burn instructions. A quantity comes from a signed
  argument, an indexed read, a formula or a local calculation.
* DLMM swaps and n3x operations use their whole ordered quotes. A paid
  TWAMM tick uses the indexed preparation with the manager and pre-tick
  state. [HookEvidence](SoraSwap/HookEvidence.lean) checks the corresponding
  posted transition. Its `replay` theorem connects the input to a chronological
  scan when the supplied capture agrees with the pre-state at each tick.
  [The example](SoraSwap/HookEvidenceExamples.lean) reproduces four operations
  and rejects both a missing capture and the state after the trade.

The interval uses one shared resolver for identifiers and the unindexed
`accountAt`, `assetAt`, `mapAt` and `scale` lookups. A change in those values
can require a new interval. Only `observed` and `amountAt` provide storage
observations indexed by ticket, address and operation position.

## What a successful prediction establishes

The generated [validPrediction](SoraSwap/SourceValidity.lean) theorem
applies even without an approval book or ledger history. For the reviewed
inventory, a successful prediction has a unique valid ticket for that
credential and request. Re-encoding its arguments recovers the submitted
payload field and its argument names are unique. Exactly one public rule
matches the root. The operation kinds follow the selected source path in
order and obey the entry's static permissions, length bound and supply
operation limits. Each instruction has a corresponding site, helper chain
and operand checks. A valid ticket here is a well-formed request under the
directory and ABI. An independent signer check is still required.

The [counted prediction](PATH_COUNTS.md#from-a-quote-to-a-journal)
adds exact path lengths and ordering constraints for every writer. It
derives two transfers for direct swaps, four for routed swaps and four
per completed TWAMM route. Abstract path membership alone gives
weaker bounds.

## Correctness and authorization

The generated `sourceReplay` theorem instantiates
[SourceCertificate](SoraSwap/SourceCertificate.lean) for all 87 public
writers. It assumes the typed [effect audit](EFFECT_AUDIT.md), standard
body decoder, path and operand reviews, relevant quote reviews and paid
tick checks. The theorem applies at every cut of the history.

1. [SourceAudit](SoraSwap/SourceAudit.lean) proves the calculated operations
   match each committed batch. Replacing the permit lookup by the independent
   calculation preserves acceptance of that audited history.
2. [SourceReplay](SoraSwap/SourceReplay.lean) recovers the names, request tags
   and instructions in commit order and the final principal ledger. The
   request list contains no duplicates. Failed calls and empty successes
   contribute no operations. Two reviewed histories with the same inputs,
   opening ledger and committed request list agree on both outputs.
3. [SourceBudget](SoraSwap/SourceBudget.lean) accounts for every wallet’s
   gross debits and credits, supply, registrations and mint policy. For any
   per-action natural number measure, the estimate over distinct browser
   requests equals the committed total plus the estimate for the remainder.
   An unquoted request contributes zero to the estimator. An accepted
   committed batch always has a successful quote. State-dependent estimates
   can change when the supplied evidence changes.

The original audit establishes authorization. Offline ledger replay
retains the funding and policy checks and assumes grants for the replayed
operations. Predictions alone cannot authorize a payment. The reviewer
still needs reliable evidence for the chosen branches, resolver values,
quotes and commit history. The theorem does not infer branch truth from
path membership, authenticate a storage snapshot, or prove that the host
executed a particular compiled image. See [product state continuity](EFFECT_AUDIT.md#state-continuity)
and [native replay](ASSET_COVERAGE.md#native-principal-replay).

The [contract image theorem](IMAGE_EVIDENCE.md) extends a successful replay with the literal file selected for the signed request, the server's reported image bytes, and an address path through each imported call. It identifies the exact invocation whose operations contribute to a wallet statement.

The joint application and native proofs take a finite
[local release check](IMAGE_EVIDENCE.md#checking-the-local-releases) for
each committed request. Lean proves the result is unchanged when the
file reviewer receives [distinct image notices](IMAGE_EVIDENCE.md#what-the-file-reviewer-learns)
with no account, payload or signature fields. With fixed snapshots the
sorted output reveals exactly which contract addresses and methods had
successful nonempty principal invocations. The full signer and ledger
audits are still required for authorization.

## Wallet statements and key protection

[SourceDirectory](SoraSwap/SourceDirectory.lean) retains the profiles and
address resolutions needed for selected requests. [SourceReads](SoraSwap/SourceReads.lean)
and [SourceScope](SoraSwap/SourceScope.lean) restrict indexed observations
to the ticket's address and positions within its path when its credential
and complete request are selected. All field names and map keys at those
positions remain available. The projection drops other paths and tick
captures and allows arbitrary defaults for unused pool and hub quotes.
Predictions, including failures, stay identical.

The generated `scopedReplay` theorem uses [SourcePrivate](SoraSwap/SourcePrivate.lean)
to perform each calculation with just that request's projection. Combining
these results preserves the complete replay and accounting identities.
This is a logical projection. The full selected request, shared identifier
resolvers, unindexed storage, map lookups and scale information remain
sensitive. The proof does not establish memory erasure or process isolation.

[SourceStatement](SoraSwap/SourceStatement.lean) reduces each private
calculation to a pair of amounts for one wallet and asset. Its report
fails on a missing calculation or an unfunded aggregate. On an accepted
history it reports exactly the gross debit, gross credit and closing
balance. Two accepted histories, even with different signer populations,
produce identical reports **if and only if** the opening balance and the
two gross amounts agree. Thus a recipient can also infer the opening
balance. Timing, intermediate results, lists of requests and the failure
behavior of a service are outside this output comparison.

The generated `protectedStatement` theorem in
[SourceProtection](SoraSwap/SourceProtection.lean) also requires the
shared-key audit and consistent public keys across active profiles sharing
a seed. Every private contribution comes from a funded committed call
with the same request and exact amounts. For the signing credentials of
committed requests in the selected prefix, [symbolic key protection](PRIVACY.md#symbolic-signature-and-key-security)
covers every event cutoff of the full audited history. Merely receiving a
payment gives no such guarantee for the recipient's keys. This concerns
what the modeled observer can derive. It does not establish the security
of the cryptographic implementations, endpoint or operating system.

## Native ledger events

For replay after removing the path and per-request product frames,
see [native payment recovery](NATIVE_BRANCH_RECOVERY.md). The original
audit supplies the independent evidence needed to extract the choices.

[Position matching](IMAGE_EVIDENCE.md#how-a-receipt-reaches-the-native-ledger)
gives a unique corresponding native event for each successful operation
and vice versa under the principal relevance filter. Even identical
payment values occupy distinct positions. Each match uses the application
grant and the same pre-state and post-state as the corresponding native
replay boundaries.

The generated [nativeSourceReplay](NativeSourceReplay.lean) theorem connects
the application result to a constrained [native receipt](NativeShared.lean).
[NativeSourceReview](NativeSourceReview.lean) recovers the alignment and
quote reviews and the application audit over the selected approvals.
An owner-restricted approval supplies the same operations as its underlying
typed approval. This implication goes only from the stronger check to
the weaker one.

For a successful receipt, the theorem assumes a valid opening product
state, coherent signer directory, standard decoder, matching opening
ledgers, scale safety and budget, the modeled native execution chain and
the paid tick checks. It retains product continuity and the supplied
wallet limits. Every invocation prefix has the protected statement proof.

[NativeSourceTrace](NativeSourceTrace.lean) also checks every cut of the
physical event trace, including cuts inside a batch. Count the principal
events before the cut. The corresponding prefix of reconstructed operations
maps to those events in order. Running that prefix and replaying the full
native event prefix give matching visible specifications, supplies and
balances in the fixed layout. The intermediate states are unique. Starting
from a backed principal ledger preserves backing at the cut. Both suffixes
reach the corresponding closing ledgers.

The complete native replay retains account events and zero-quantity
movements. The principal comparison uses the [relevance filter](NativePhysicalTrace.lean).
An intermediate cut expresses ledger accounting during replay. It need
not be a separately committed transaction.

The [image replay](IMAGE_EVIDENCE.md#how-a-receipt-reaches-the-native-ledger)
also locates each operation of a signed call in the complete native trace.
For each position it proves both single steps and the matching ledger
states on either side. This additionally requires the image and import
checks for the same resolution and invocation history.

The generated [nativeSourceExample](NativeSourceExample.lean) exercises
the result on a signed cover reserve payment. The payer sends its one
unit and closes with zero. The reserve receives one unit, supply stays
at one, and the relevant native trace contains exactly the matching
transfer. The example uses synthetic browser and native inputs. The
theorem concerns the Lean handler model and assumes a faithful capture.

## Checked examples

| Generated theorem | What the example exercises |
| --- | --- |
| [replayedDeposit](SoraSwap/SourceExamples.lean) | A signed DLMM deposit and a history with an extra release from another profile recover the same principal ledger. |
| [replayedHub](SoraSwap/SourceExamples.lean) | Three n3x requests issue and destroy 36 units each. The fee wallet receives three KUSD. |
| [replayedIntent](SoraSwap/EscrowWriter.lean) | A signed intent opening supplies the offer used by a later self-fill. Merging the two payments or changing the fee split while keeping their total fails. |
| [intentStatement](SoraSwap/SourceStatementExamples.lean) | The maker pays and receives 11 units. Gross amounts distinguish the round trip from an empty history. A bystander and the unused output asset see unchanged statements. |
| [replayedSale](SoraSwap/SourceIssuance.lean) | A synthetic request registers a single-use definition, mints ten units and pays one to treasury. The factory holds nine. A denied transfer rolls back issuance. After success, later batches cannot reopen issuance or increase supply. This example checks request decoding and ledger policy without a browser-signature premise. |

All fixtures use synthetic data. The sale and tick examples exercise
individual calculation and state checks. [The signed escrow examples](WRITER_RECEIPTS.md#escrow-and-intents)
also account for the distinction between a fill's signed ceiling and
its actual debit.
