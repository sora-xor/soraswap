# Named farm calls from initialization

[FarmCalls](SoraSwap/FarmCalls.lean) runs the five mutating entry points in
[farm.ko](../contracts/farms/farm.ko) from an opening ledger and block
height. The position store, reward index, stake, budget and payment history
start empty. Requests supply the method arguments, caller, height and ledger
admission function. The runner derives each intermediate state.

## How the calls compose

| Method | Transition |
| --- | --- |
| `sync_slot` | Advance to the supplied height under the current stake, rate and budget. Reject a rewind. |
| `fund_rewards` | Synchronize under the old budget, transfer the positive tick-aligned top-up and add it to the remaining budget. |
| `stake` | Synchronize and look up the position. Check its owner or register a new name at the current index. Accrue on the old stake, transfer the deposit and reset debt on the larger stake. |
| `unstake` | Check ownership, positivity and height. Synchronize, check sufficient stake, accrue on the old stake, return the withdrawal and reset debt on the remainder. |
| `claim` | Check ownership and height, synchronize and accrue, then round the accrued balance down to reward ticks. Pay only a positive amount and leave the remainder in the position. |

The model stages the computed state and publishes it only on success.
A failed guard or transfer returns `none`. The `refused` theorem shows
that this preserves the whole snapshot and that an arbitrary suffix of
requests has the same result with or without the refusal. This includes
an attempted registration or claim that reached the ledger.

## Proved properties

* `registered` identifies the caller as the owner after a successful stake.
  `traced` proves position names are unique after every request sequence.
  `permanent` preserves the owner and slot of every previously reachable
  name under any suffix. Slots count from the end because new positions
  are prepended. Withdrawing all stake keeps the registration.
* `nonOwner` rejects all three named actions by any other account, even
  if the ledger policy would allow the transfer.
* `successful` derives the [journal](FARM_JOURNAL.md) steps of one call.
  `history` includes failed requests. `traced` starts from initialization
  and constructs the [custody](FARM.md) history and the ordered trace for
  the runner's actual payments. No history or transfer list is supplied.
* `checked` uses the approved bundle and the four transfer roots to
  recover the exact committed journal, per-call grants, asset attribution,
  wallet and treasury balances, supply, policy and backing. It includes
  exact principal custody for distinct assets and the conditional
  [rounding bounds](FARM.md#rounding-and-scope) for stake and reward
  protection. A standalone sync has no principal row.

## Correspondence and limits

This is a hand-modeled projection using the reviewed arithmetic in
[Staking](SoraSwap/Staking.lean) and [FarmLedger](SoraSwap/FarmLedger.lean).
The [source check](../scripts/check_farm_ledger.py) matches the storage
declarations, mutating entry signatures and roles, complete mutating
bodies and their helpers against reviewed tokens. It extracts the nine
arithmetic assignments and checks the Lean definitions for name lookup,
dispatch, staged updates and rollback. A shared list of four transfer
routes supplies the contract call patterns and the expected journal names
and directions. [Mutation tests](../tests/test_farm_ledger.py) exercise
both sides of these checks. The remaining correspondence between Kotodama tokens and the
operational projection is a manual argument. The runner represents the
final effect of one atomic call. It omits views, the redundant
`LastAccrualSlot` mirror and intermediate persisted writes. The proof assumes
a fixed configuration, faithful identity and name equality, correct
block heights, successful reward definition lookup with a stable numeric
scale, representable arithmetic and faithful decimal conversion. The host
authenticates callers, enforces roles and transferable amounts, supplies
the actual admission decisions and rolls back failed calls. Other ledger
activity, including fees, is outside this history. The result concerns the
model and does not verify compiled execution.

[The kernel example](../tests/test_farm_calls.py) runs all five methods.
Funding arrives after the first stake. Four reward units accrue before
the second staker joins, then the two users share the remaining six.
A refused claim leaves the last slot unprocessed. A full withdrawal
checkpoints the reward and the owner can still collect seven units.
The second user collects three. The example checks the exact seven
payments, closing balances and non-owner refusal after any further calls.

## Source order and rollback

[FarmArithmetic](SoraSwap/FarmArithmetic.lean) keeps the signed differences
in `accrue_position`, including the test for positive earnings, the two
carry paths and the sole-staker reset. For `sync_slot_impl` it keeps
the rewind guard, the same-height return and the budget cap. The source
checker extracts the reward scale, the index and carry debt subtractions,
elapsed height, scaled emission, remainder and index addition as well as
the nine position and treasury assignments. Lean proves equivalence to
the index model on reachable books, including signed debt arithmetic.

[FarmProgram](SoraSwap/FarmProgram.lean) runs the five methods with those
helpers in source order. For a stake it synchronizes before checking an
existing owner. An unstake or claim checks ownership first. A denied
transfer discards all staged changes. The model distinguishes the seven
guard failures for missing positions, owners, slots, amounts, insufficient
stake and zero rewards, plus self-transfer and host denial. The denial
case includes a top-up misaligned to the reward tick. The assumptions on
conversions and reward lookup exclude their two source errors. Error
labels describe these branches without specifying runtime error encoding.

[FarmRefinement.call](SoraSwap/FarmRefinement.lean) proves equality of
success and rejection with `FarmCalls.attempt` and gives the return value
on success. A sync returns the actual capped emission. Funding returns
the top-up. The other mutations have no return value. The proof of
`replay` lifts this result to entire histories. The [exact reserve
test](FARM.md#exact-coverage-over-a-history) therefore applies to every
prefix in the source-order model. The theorem `applied` also recovers
this call and reserve coverage from a posted payment at a ready snapshot.

[Kernel examples](SoraSwap/FarmProgramExamples.lean) check all nine
modeled failures and the priority of ownership and slot guards. A refused
registration creates no name, and a denied claim leaves the slot and
the book untouched. They also compute all seven payments in a history
where stake and rewards share an asset.

The [differential test](../tests/test_farm_replay.py) independently tracks
a rational reward index in Python. It compares 32 deterministic histories
of 80 requests with the executable Lean model, checking both ledgers,
all six position names and the farm counters after each request. It also
compares the monitor to an exhaustive minimum over each full history
and over a suffix that starts after 20 requests. The cases combine two
asset configurations, four reward ticks and four emission rates. These
finite comparisons supplement the proofs.

## Signed intervals between slot syncs

[FarmPosted](SoraSwap/FarmPosted.lean) connects the four payment methods
to the [joint receipt check](EFFECT_AUDIT.md#farm-positions-and-reserves).
A standalone `sync_slot` ends this interval even though it has no
payment. The local replay uses the position name and amount from the
approved ticket where applicable, the independently supplied height,
and the actor resolved from the signing account. It computes a candidate
payment with the prior payment log cleared. `reauthorize` and `linked`
restore the original ledger grants and history in the proof, so the
replay needs no copy of old admission functions.

The opening snapshot requires a custody history with matching payment
trace, unique names and a covered reward reserve. The initial snapshot
satisfies those conditions. Below the farm scale bound on cumulative
resizes, the existing reward theorem implies the reserve check.
[FarmOpening](SoraSwap/FarmOpening.lean) also derives all three opening
conditions from the [alternative rounding bounds](FARM.md#other-ways-to-establish-reserve-coverage),
including unlimited resizes on one position and an elapsed-height check
for every prefix. The checker tests coverage directly after every posted payment, including
beyond that bound. It may reject a ledger-valid transfer that would
leave insufficient reserves. The proof gives the wallet, supply and
reserve equations at every prefix.

The [example](SoraSwap/FarmPostedExamples.lean) uses one asset for both
stake and rewards. A new grant can authorize the same transfer again
after the first payout. The [capture test](NativeContinuityExamples.lean)
rejects the repeated claim at the same height because the farm already
checkpointed that position.

## The spending bound for one wallet

[FarmBudget](SoraSwap/FarmBudget.lean) applies the
[signed spending bound](SIGNED_BUDGET.md) to this exact payment sequence.
Choose a non-treasury wallet, a signer, an asset and a decoder of signed
requests into farm methods and amounts. Retain the actual order of
successful transfers and their admission policies. Associate any tags
with the original calls and preserve the order of observations, including
releases from failed attempts. The [timing premise](TIMED_HISTORY.md)
applies to each present tag. Other users' payments can be untagged.

For that wallet, a stake draws on the signed principal amount and a
reward top-up draws on the signed reward amount. The asset checks are
independent, so the same coin may serve both roles. A claim or withdrawal
only debits the treasury. The proof derives that a payment by someone
else cannot count as an outgoing payment for this wallet.

If the wallet loses more of the asset than the sum of its browser request
limits, `over` gives at least one explanation.

* A stake or reward top-up by the wallet has no tag, or the decoded
  method or amount differs. The mismatch may concern either farm asset.
* Two positive charges for the selected asset have the same signing message.
* At one positive charge, the first source of the signature was key
  exposure, a body collision or a signed call from another route.

A second theorem, `quiet`, requires no amount decoder or replay policy.
Suppose the selected key has no HTTP sending event and no exposure in
the history. Any decrease in the wallet's balance then requires a
particular untagged, positive stake or reward top-up by that wallet in
the affected asset. Detached signatures, passwords and activity by other
keys remain unrestricted. The conclusion identifies a gap in the signing
evidence. A transfer through another authorized channel can also have
no tag for the selected key.

The spending theorem does not assume all deposits had correct tags. The missing
or incorrect evidence is itself a possible conclusion. It assumes that the
tagged history projects to the farm's successful payment calls in order.
The actual payload decoder, association between signer and wallet,
signature verification and delivery to the farm are trusted. The theorem
does not establish the signed position name.

[The fixture](../tests/test_farm_calls.py) projects seven payments with no
tags and no observations. The six-unit net loss of stake by the second
wallet forces a missing tag even though that wallet also received a reward.
Lean identifies a positive untagged stake, excluding the other asset's top-up.
The test separately rejects changes to either the decoded method or amount.

A second control uses a synthetic four-unit stake request with a matching
tag and an ideal key exposure. Lean proves the submitted fields satisfy
the [body codec](BODY_CODEC.md) schema and recovers the method and
payload from the encoded bytes. The amount decoder assigns the fixture
payload four units. This rules out the mismatch branch for the only charge.
Lean identifies the earlier exposure as the reason the payment could
proceed without a browser release. A decoder returning three units gives
a mismatch. Moving the exposure after the call violates the timing premise.

## Binding a signed position name to its payment

[FarmTicket](SoraSwap/FarmTicket.lean) proves a separate result under the
stronger signed-interval premises. Its `decode` function starts with HTTP
body bytes and a signer index. It resolves the authority and contract
address, selects the farm method by entrypoint and reads the arguments
using that method's declared payload schema. It reads neither the policy's
approval list nor any payment. The approval and replay checks separately
validate the request envelope, target and transfer.

`checked` covers each successful, nonempty ledger invocation in a replay
from a ready snapshot. It requires an accepted farm scan, the ordered
`MultiSigner.Timed` history and the [body decoder](BODY_CODEC.md) for each
signer. For the tag at that occurrence, the decoded caller and action
are the ones executed with the original grant. Each named action leaves
its caller as owner at the same slot through the interval's end. The
amounts in stake, withdrawal and top-up requests match their exact journal
payments and satisfy `FarmBudget.Matches` with the concrete `price` decoder.
A claim signs only a position name. Its payout follows from the position,
height and reward tick in `FarmPosted.Applied.claimed`.

The proof finds a preceding browser delivery with the identical request
and matching preparation, or identifies the first alternative source of
the signing message in the earlier observations. The alternatives are key
exposure, a body-hash collision or signing the exact call through another
route. `distinct` shows that two different names decoded under one policy
and signer require different bodies. Equal signing messages for them
would require a hash collision on those bodies. The proof assumes faithful
tag association, observations, identifier resolution and ideal signing.
Replay prevention and verification of deployed execution remain separate.

The [kernel examples](SoraSwap/FarmTicketExamples.lean) run a synthetic
browser stake for `alpha` with simulated host replies and signing tools.
They derive the browser branch and a two-unit payment. If another user
already owns `alpha`, the ledger alone accepts the transfer but the farm
replay rejects it. A pair of requests differing only in position name
(`alpha` and `beta`) has the same ledger invocation and decoded price.
Their bodies differ. Equal signing messages would require a collision.

## Integrity of a registered position

[FarmRecord](SoraSwap/FarmRecord.lean) protects the stored owner, stake,
reward debt, carry debt, accrued balance and claimed total as one record.
For all five methods, `frame` proves that a call naming another position
cannot change those fields. This also holds when one account owns both
names. Failed calls roll back. The shared index may still advance, so
uncheckpointed rewards need not stay constant.

For an existing position whose closing record differs from its opening
record, `changed` identifies a committed invocation in the posted
interval. [PostedChange.witness](SoraSwap/PostedChange.lean) recovers
a prefix with the original record, the actual ledger grant, a nonempty
successful operation, the step that changes the record and the remaining
replay. The farm proof then identifies the owner's signing key, the
decoded request naming that position, the exact operational transition
and the covered state just after it. It gives the same alternatives to
browser delivery as the [signed position proof](#binding-a-signed-position-name-to-its-payment).

The theorem `quiet` rules out a change if none of the keys resolving
to that owner sent a request or had an exposure before an invocation.
It covers claims and withdrawals, even though they bring assets into
the user's wallet. The [example](SoraSwap/FarmRecordExamples.lean)
starts with two registered positions. A signed stake on `alpha` raises
the total from three units to five. The second owner's entire `beta`
record remains unchanged.

## Wallet losses across signing keys

[FarmDebit.charged](SoraSwap/FarmDebit.lean) starts from a decrease in
a non-treasury wallet's balance at any invocation in a checked interval.
The proof identifies the actor, approval, payment, recorded key, actual
HTTP body and its signing history. It derives the ledger success and
the authorized amount from the invocation and the two balances. The
proof reconstructs the [source-order call](#source-order-and-rollback)
and its covered closing state. For a stake it also identifies the exact
position name, owner and slot. For a top-up it identifies the reward
asset. These alternatives remain distinct when the asset IDs are equal.

The theorem `net_loss` finds such a debit when only the net loss over
the interval is known. The theorem `quiet` rules out a net loss in
any asset if none of the keys resolving to the wallet has an exposure
or sending event before an invocation. Other users may still be active.
[The example](SoraSwap/FarmDebitExamples.lean) recovers the browser stake
from a decrease from six to four units. It applies `quiet` to another
account in the same history.

[FarmAllowance](SoraSwap/FarmAllowance.lean) derives a spending bound for
the selected wallet and asset across all keys. Its input is the observed
history, including browser deliveries and ledger invocations. Each
distinct pair of signing key and body bytes contributes at most once.
The calculation checks the contract address, key's account and decoded
actor. It counts a stake in principal or a top-up in the reward asset.
Withdrawals, claims and unrelated requests contribute zero. The allowance
can include unused submissions. A matching browser delivery for a
particular charge must precede that charge.

If the opening balance exceeds the closing balance plus the allowance,
`excess` gives at least one of the following witnesses.

* Two distinct invocations reduced this balance using the same signing
  key and HTTP body. Failed or zero-debit retries cannot count.
* For a particular balance decrease, the first signing source was an
  exposure of the corresponding key, a body-hash collision or another
  signing route for that same request. This source precedes the debit.

The [complete request audit](WRITER_RECEIPTS.md#farm) adds an independent
check on reuse of the same signing message. It derives the spending
limit at every prefix, before offsetting any receipts. Uncharged
requests account for the exact difference between the allowance and
the amount spent.

[The retry example](SoraSwap/FarmAllowanceExamples.lean) models one
browser delivery for two units and changes only the ledger admission
decision on the second attempt. One success and a denial leave four of
six units. Two successes leave two. Lean rules out other signing sources
in both histories and identifies repeated charging in the latter.
This exercises the theorem under supplied admission decisions. Host
replay protection remains external.

These results use a successful posted scan from a ready opening, faithful
chronology and tags, the modeled field decoder, identity and address
resolution, ideal signature evidence and atomic ledger execution. The
interval covers farm principal movements only. Fees and independent
ledger activity are excluded.
