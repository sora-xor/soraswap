# Signed asset receipts and wallet limits

## From a journal row to a browser preparation

The application proof in [check_asset_access.py](../scripts/check_asset_access.py)
generates `writerReceipts` for the current 370 public roots, 87 principal
writers and 168 expanded write sites. It checks the ABI, helper bindings
and amount inventory in Lean. It also checks the axiom dependencies of
all generated theorems, including [independent replay](SOURCE_REPLAY.md)
and wallet statements. The [deposit example](SoraSwap/WriterExample.lean)
and the [n3x example](SoraSwap/N3xWriter.lean) use the same generated
source tables as the general proofs.

Start with an arbitrary occurrence in the committed journal. A row's
position is important when several transfers look alike. Under the
[typed effect audit](EFFECT_AUDIT.md#typed-approvals) and the standard
body decoder, [WriterReceipt.atRow](SoraSwap/WriterReceipt.lean)
recovers all of the following.

* The invocation, request tag and exact offsets within the call and journal.
  The theorem derives the tag even when the original history type permits
  untagged calls. Empty successes and rolled-back batches produce no rows.
* The state immediately before and after the instruction, the grant at
  that state, the funded debit, credit and supply equations and the frame
  for every other asset. The rest of the batch must also succeed.
* The deployed address, ABI signature and arguments read directly from
  the submitted HTTP bytes. [WriterBody](SoraSwap/WriterBody.lean) uses
  the signing directory and generated ABI to read them independently of
  the approval book. [WriterAudit](SoraSwap/WriterAudit.lean) matches
  them to a preceding browser preparation for the same credential and
  request. The audit rules out knowledge of that key in the modeled
  event history.

[WriterAmounts](SoraSwap/WriterAmounts.lean) adds checks on the chosen
source path and the two quote families. Under these checks
`writerReceipts` gives the actual approval line, source location,
helper chain, account and asset provenance and one of five explanations
for the amount.

| [Source class](AMOUNTS.md) | Sites | Evidence for this row |
| --- | ---: | --- |
| Registration | 1 | The action registers a single-use definition. |
| Direct field | 52 | Following the helper arguments to the public parameter yields the exact canonical quantity in the submitted bytes. |
| DLMM quote | 24 | The priced trade generates the entire ordered batch. |
| n3x quote | 7 | The priced hub plan generates the entire ordered batch. |
| Product calculation | 84 | A state read, a formula, a local computation or a complete TWAMM route accounts for the instruction. |

The class counts describe static sites. An execution can skip a branch or
visit a site multiple times. The state reads, snapshots, directory and
chosen paths require independent evidence. A path through the source
projection alone cannot establish the truth of a branch guard. Use the
[product history checks](EFFECT_AUDIT.md#state-continuity) for continuity
between snapshots. The application theorem concerns the modeled journal.
Native execution has [separate requirements](ASSET_COVERAGE.md#native-principal-replay).

## One position through native settlement

[The signing proof](C10PrincipalCustody.lean) fixes the browser invocation
of a successful principal publication. Its journal can contain several
operations. At each cut it recovers the ticket, decoded request, spending
authorization, source site, compiled service and first signing session.
The first release may come from a different profile using the same seed.
[The signature theorem](C10PrincipalChain.lean) links that session to the
ticket profile's delivery by the signature and exact local transaction
bytes. It allows distinct browser events and repeated payments.

For each position in the authorized operation list, `Tied` obtains the
ordered guest visits from the actual call tree. The visit and the host
event refer to the same site. The packet gives the operand values and
their checked byte representations. `Placed` matches the corresponding
queue instruction, price and native call. Each controller check uses
the state obtained by replaying exactly the calls up to that boundary.
The native operation and the retained principal event agree with the
signed operation. The full ledger log may include maintenance events.

[The rejection proof](C10PrincipalRollback.lean) starts with reviewed
attempted operations and a staged host queue. It locates the failing
handler after a successful prefix and recovers the attempted row, its
signing evidence, compiled service and gas quote. Every prefix through
the successful calls runs without error. Every longer prefix reaches the
same error at the same position. Substituting any remaining
suffix preserves the same failure, empty committed call list and original
native store. The signed journal still describes the attempt. The model
separates a handler error from a translation failure and from fees
assessed elsewhere.

These are implications for checked inputs. They require faithful guest,
queue, native and signing observations. The [privacy checks](PRIVACY.md#reconstructing-secrets-from-separate-outputs)
derive signer consistency from the selected credentials and check the
shared signing history locally.

## Signing profiles that share a secret

[WriterKey.atRow](SoraSwap/WriterKey.lean) adds the shared-key audit to the
receipt. Active profiles with the same seed must agree on its public key.
The converse is unnecessary. The audit compares the observed releases
and key exposures across profiles. For a posted row, the modeled observer
can neither recover the seed nor sign arbitrary messages at any event
cutoff.

[WriterCertified](SoraSwap/WriterCertified.lean) combines the source and
amount checks with the signing proof. The generated `protectedReceipts`
theorem uses the same journal position, ledger states, invocation, approval
and request for all these conclusions.

[WriterDisclosure](SoraSwap/WriterDisclosure.lean) identifies that
delivery’s authority, contract, method, public key and exact encoded
arguments. At inspection depth two or more, the payload tree contains
precisely the classified arguments and none of the reserved credential
field names. The values are visible. This result would still hold if a
user placed private text in an allowed argument. With a common JSON
encoder, fixing the visible fields and both signatures fixes the complete
HTTP body and headers, even across signer populations. This result applies
to the modeled successful submission and excludes preliminary traffic.

The proof identifies the first browser submission that made the HTTP
signature available, even when a different profile submitted it. The
request must match in full. Decoding the earlier preparation in the charged
profile’s directory gives the approved call. Both signing attestations
refer to that profile’s seed and verification key, one for the transaction
digest and one for the canonical HTTP message.

In [one example](SoraSwap/WriterKeyExamples.lean) the row leads to the
configuration and [output guarantee](PRIVACY.md#signing-profiles-and-posted-rows).
In [another](SoraSwap/WriterAliases.lean) profiles 1 and 0 submit the same
request in that order. The posting names 0. The first release must be from
1. This is an ordering property of the supplied log. It cannot detect
unrecorded signing.

## File evidence for a journal entry

The generated `custodyReceipts` theorem applies
[WriterCustody](SoraSwap/WriterCustody.lean) to the same writer table and
journal occurrence as `protectedReceipts`. For each browser send the host
supplies the corresponding transaction and HTTP descriptor logs, indexed
by the exact earlier events and the releasing profile. Under the staging
and allocation assumptions, the theorem identifies the earliest release
and proves that both signatures use the charged key. Verification inputs
come from the new verification stage even when a descriptor number was
just used for a private key.

[FirstCustody](SoraSwap/FirstCustody.lean) fixes the occurrence when
several sends have the same delivery value. It proves that the exact
prefix indexing the log is the threshold for observing the signature.
That prefix is unique both before the invocation and in the full
history. A repeated delivery cannot replace it, even if two logs have
identical contents. The result applies to source receipts and to the
current C10 site and capture proofs with the shared-profile checks.

A separate CLI export is optional. For a matching export with consistent
configuration reads and a checked writer history, the theorem links the
charged key to the bytes written, access checks at every cut and cleanup
when the identity checks and OS calls succeed. The output exclusion
requires the credential scanner to pass on the matching inputs. See the
[key file conditions](PRIVACY.md#key-files-throughout-staging-and-cleanup)
and [descriptor conditions](PRIVACY.md#signing-and-verification-descriptors).

[ManifestReceipt.journal](SoraSwap/ManifestReceipt.lean) preserves the
row's wallet and supply equations, the approval and its exact signing
event. If the trader API publisher uses a matching export of that
credential and reaches the visibility wait after a modeled POST, the
same seed signs the registration draft, quote request and final payload.
The [manifest fee limits](PRIVACY.md#manifest-signing-and-fee-limits)
belong to that separate transaction. They do not debit the row's
principal ledger in this proof. [FeeDelivery.guarded](SoraSwap/FeeDelivery.lean)
uses the same receipt to check a separate [registration trace](TRANSACTION_FEES.md)
with the storage, gas and Nexus movements.

The generated `custodyDeposit` example applies the source proof to the
DLMM quote transfer using [synthetic logs](SoraSwap/CustodyExamples.lean).
The same fixture exercises an export with two writes, an intervening
foreign open, read and write attempt, and later removal. It uses the
existing synthetic browser and ledger fixture. Running this example
requires no live account or signing keys.

For the [current C10 images](CODE_C10.md#signing-files-and-c10-events),
`custodySites` and `custodyEvents` are built from `imageCoverage`.
The separate [compiledCustody](SoraSwap/CodeCustody.lean) theorem and
`compiledCustodyDeposit` instance in the source check take a
`CodeOrigins.Result` premise. The source check alone does not supply
that evidence or certify a runtime capture.

## Wallet spending over a history

[WalletBounds](SoraSwap/WalletBounds.lean) measures each asset at the
two ends of each atomic invocation. It sums every decrease as spending
and every increase as a receipt. A later refund cannot cancel a previous
charge in these sums. Intermediate router movements within an invocation
cancel at its boundary. A deposit of both assets consumes one request.

There are two different ways to count observed browser submissions.

* [BodyBook](SoraSwap/BodyBook.lean) counts each credential and body
  once. Exceeding this allowance in a timed, checked pool history
  requires two distinct charged calls with the same credential and body,
  or an earlier key exposure, hash collision or other signing route
  associated with a charged call. [DlmmBudget.excess](SoraSwap/DlmmBudget.lean)
  identifies the relevant invocation prefixes.
* [RequestBook](SoraSwap/RequestBook.lean) counts complete requests.
  A new clock value or nonce can create another allowance for identical
  bytes. An accepted effect audit enforces distinct signing messages
  among posted calls. The charged messages form an ordered subsequence.
  Every corresponding complete request occurs in an earlier browser send.
  This argument needs no assumption of hash injectivity.

Both counts use observations, so a request may have been refused, never
posted or still pending. Neither count represents funds available to
spend. [BudgetRemainder](SoraSwap/BudgetRemainder.lean) partitions the
complete requests by whether the wallet was charged. Its equations hold
for an accepted effect audit with the respective checked product history.

### DLMM pool and router

The [cash proof](SoraSwap/DlmmCash.lean) covers the six swap and five
liquidity methods for one pool. Its [decoder](SoraSwap/DlmmTerms.lean)
checks the deployment, authority and direction. `seed_launchpad_liquidity`
takes the signed `amount_in` and `min_out` as two deposits. Removal and
fee collection can pay the owner and cannot debit the owner's wallet.
A [change to an external wallet](SoraSwap/DlmmWallet.lean), including an
incoming payment, identifies a supporting request for that wallet.

[DlmmAudit.every](SoraSwap/DlmmAudit.lean) proves the following at every
cut for either asset and every wallet other than the pool vault. It
requires a valid opening state, successful mixed liquidity and swap replay
and an accepted effect audit. All values use ledger units of 10⁻²⁸.

    opening + receipts = closing + spending
    spending ≤ observed request allowance
    sum of signed output minima of executed swaps ≤ receipts
    opening + sum of those minima ≤ closing + observed request allowance

The per-call settlement proves the minimum for each trade individually.
Extra receipts from other calls cannot justify underpayment. For the
complete request count the allowance equals spending plus the uncharged
allowance plus the unfilled portion of charged inputs. A positive unfilled
portion [locates a partial generic pool swap](SoraSwap/DlmmPartial.lean)
with both balance changes, a strictly smaller positive input and an
output meeting the signed minimum. Fixed-direction swaps and all router
swaps require full input.

| Kernel example | Result |
| --- | --- |
| [Browser seed](SoraSwap/DlmmAuditExamples.lean) | Six quote units move into bin 5. Moving the browser send after the call fails the audit even with identical final batches and request book. |
| [Generated signedDeposit](SoraSwap/WriterExample.lean) | The selected instruction is the quote leg through the liquidity helper. Substituting the base leg or sending five units fails alignment. |
| [Mixed liquidity and swap](SoraSwap/DlmmBudgetExamples.lean) | A seed, swap, refusal and full withdrawal leave both opening balances intact. The history still accounts for 1.25 base and six quote spent. This example uses tagged calls without browser observations. |
| [Unused and partial amounts](SoraSwap/BudgetRemainderExamples.lean) | Before the seed all six units are uncharged. Afterwards none are. A separate one-bin quote and ledger calculation spends 1.18 of 1.25 base for 1.9 quote, leaving 0.07 unfilled. |

### n3x hub

[PostedBook](SoraSwap/PostedBook.lean) sums the individual ledger debits
and credits of a selected set of public calls. It records the remaining
calls separately. A debit still counts if the same invocation also credits
that asset to the same wallet. A failed batch contributes nothing.

[N3xAudit.every](SoraSwap/N3xAudit.lean) applies this calculation at
every cut of an accepted [hub replay](EFFECT_AUDIT.md#n3x-reserve-book)
and effect audit. For every asset and every wallet except the vault,

    observed request allowance = hub debits + allowance outside the posted hub requests
    hub credits = sum of payouts calculated for posted hub requests
    closing + hub debits + other debits = opening + hub credits + other credits

The allowance counts each credential and complete request once. For each
posted hub request it uses the externally resolved wallet, the deployment
and the submitted amounts. An unposted request can contribute to the
allowance without being executable. The reserve check does not authorize
other products to spend. Their effects still appear on the last line.

* [N3xTerms](SoraSwap/N3xTerms.lean) sums every matching collateral
  leg for deposits and charges the signed token quantity for burns. A
  fee claim charges no external wallet. A reduction in an external
  balance requires a deposit or burn by that wallet.
* [WriterBody.restore](SoraSwap/WriterBody.lean) reconstructs the complete
  ticket for the expected reserve snapshot from the request and directory.
  The replay requires that snapshot to equal the book reached at that
  position. Redemptions use that book and fee claims pay its accumulated
  fees to the signed recipient.
* [N3xCash](SoraSwap/N3xCash.lean) proves the gross equations even if
  asset definitions overlap. When the token differs from all collateral
  assets, each net decrease equals the corresponding gross debit, and
  each net increase equals the gross credit.

The [three signed calls](SoraSwap/N3xAuditExamples.lean) use distinct
nonces. The [calculation](SoraSwap/N3xAuditResults.lean) checks the
following amounts in whole tokens. It accounts for the full 36 minted
and burned despite a final token balance of zero.

| Wallet | USDT | USDC | KUSD | n3x |
| --- | ---: | ---: | ---: | ---: |
| User on deposit | −10 | −10 | −20 | +36 |
| User on redemption | +9 | +9 | +17 | −36 |
| Recipient on fee claim | +1 | +1 | +3 | 0 |

The generated `protectedHub` proof checks [all eleven journal rows](SoraSwap/N3xWriter.lean)
against the actual source paths and bindings. [N3xKeyExamples](SoraSwap/N3xKeyExamples.lean)
identifies the first matching delivery for each row’s request and connects
the two signing operations to the same modeled configuration and export.

### Farm

[FarmAudit](SoraSwap/FarmAudit.lean) uses the signed farm name and amount
decoder and the checked farm replay. For every non-treasury wallet and
asset, spending is exactly the sum of the applicable stake and reward
top-up quantities. The observed full request allowance equals spending
plus the uncharged allowance. This holds even when principal and reward
use the same asset. [The example](SoraSwap/FarmAuditExamples.lean) admits a
denied retry and rejects a second successful posting of the same request.
The [reward reserve conditions](FARM.md#exact-coverage-over-a-history)
still apply.

### Escrow and intents

[EscrowAudit.every](SoraSwap/EscrowAudit.lean) checks every history prefix
for a single fixed conditional escrow or intent router. It assumes a
backed opening ledger, valid stored offers at their opening slots, owners
distinct from custody and coverage of all outstanding principal. The
[product replay](EFFECT_AUDIT.md#state-continuity) and effect audit must
succeed. The wallet equations apply to every account other than the
venue's custody wallet.

[EscrowTerms](SoraSwap/EscrowTerms.lean) reads a ceiling from the submitted
body. Opening an escrow or intent charges the stated principal in the
input asset. A fill names an output quantity and an ID. Without the offer,
the ceiling conservatively counts that quantity for each possible output
asset. The immutable offer supplies the actual asset and maker. A solver
who is also the maker has no output debit. Acceptance, trigger, cancellation
and refund can release custody funds without charging the external caller.

[EscrowCash](SoraSwap/EscrowCash.lean) rebuilds the ordered legs from
the approved request and stored terms. It counts distinct browser requests
by credential and complete request. For each wallet and asset the sum of
signed ceilings equals actual gross debits plus unused headroom on
committed requests and the ceilings of requests absent from the committed
list. A self-fill with zero output debit still counts as committed. Using
the offer removes the headroom term. Credits also reconcile, including when
solver and fee recipient share an account. The trigger event, grants and
venue identity remain independent inputs.

In the [signed example](SoraSwap/EscrowAuditExamples.lean) one browser
profile opens an intent for 11 units and fills it for four. The solver
receives 10 input units plus a one-unit fee. The [results](SoraSwap/EscrowAuditResults.lean)
show why four signed output units can produce zero output debit. They
also cover a separate solver, a rolled-back payment, a conditional trigger
and a rejected repeat fill despite sufficient ledger funds. The generated
[statement](SOURCE_REPLAY.md#wallet-statements-and-key-protection) uses
the same two signed calls.

## Evidence boundary

The examples use synthetic host responses, digest inputs and signer
outputs. The proofs assume faithful observations, correct directory
resolution, admission decisions and the specified product inputs. They
give conditional statements about principal transfers, issuance and
registration. They do not cover transaction fees, unobserved events,
compromised hosts, network delivery or the correctness of a running node.
The browser and CLI [privacy proofs](PRIVACY.md) specify their observers,
file assumptions and the limits of the key and storage guarantees.
