<!-- SPDX-License-Identifier: Apache-2.0 -->
# Referral payments and member data

The [registry](../contracts/referral/registry.ko) holds reward assets
in one treasury. Lean relates all eight compiled methods to the
[referral accounting model](SoraSwap/ReferralExecution.lean). The
main accounting result is that the opening treasury balance plus
all pending rewards equals the current treasury balance, after any
finite sequence of modeled attempts.

| Entry | Word | Successful effect |
| --- | ---: | --- |
| `hajimari` | 904 | Store the reward asset, treasury, positive claim threshold and two valid share rates. |
| `bind_member` | 408 | Bind a fresh name to the caller with zero counters. |
| `bind_member_with_parent` | 473 | Bind a fresh name to the caller, referring to a distinct, already bound parent. |
| `accrue` | 1 | Transfer the full amount from the caller to the treasury. Credit the selected member and any parent. |
| `claim` | 578 | Transfer the full pending amount from the treasury to the authenticated owner. Update the paid amount and claim count. |
| `mirror_member` | 1135 | Return the 13 public values described below. |
| `registry_config` | 1718 | Return asset, treasury, threshold and both rates. |
| `main` | 1126 | Return one. |

## Payment and storage rules

[Deployment](SoraSwap/CodeReferralDeployment.lean) checks the signed
integer arguments before conversion to natural numbers. Each rate is
in the inclusive range 0 to 10,000 basis points and they sum to 10,000.
A successful install requires acceptance of all five scalar stores.
It starts an empty book without changing balances. Later methods leave
these slots unchanged.

Binding requires entry permission. The first binding fixes the owner
and any parent. An unbound row is blank, so leaving its parent slot
untouched during a plain binding cannot inherit an old parent. A new
link always points to an older registration, ruling out cycles. The
distinctness test compares member names. The same account may own
multiple names.

Both payments require AssetOps permission and ledger admission.
An accrual needs a bound name, a positive amount, a successful reward
definition lookup, an amount aligned to the reward precision and a
payer distinct from the treasury. A present definition with no explicit
scale uses 28 decimal places. With no parent, the member receives the
entire credit. Otherwise, the direct share rounds down to a whole
reward tick and the parent receives the exact remainder. A zero share
leaves that row unchanged. [Scale](SoraSwap/CodeReferralScale.lean)
proves the two rounding bounds and, given a scale-safe opening ledger,
the representability of payments and outstanding liabilities.

For example, a deposit of five ticks at a 65% direct rate gives the
member three ticks and the parent two. A three-tick threshold lets
the member claim immediately. The parent must wait for more credit.
A claim clears pending rewards and increases total paid and the count.
A treasury-owned name can accrue rewards but cannot claim them because
the payment would be a self-transfer. Backing alone does not guarantee
payment to every name.

[History](SoraSwap/CodeReferralHistory.lean) proves per-member totals
and records the parent and pending amount at each successful call.
[Batch](SoraSwap/CodeReferralBatch.lean) proves that the actual compiled
attempts produce the same final book, ledger, decision list and ordered
packets as the model. It proves supply preservation, the balance
equation for every asset and account, and the reward balance change for
each non-treasury user. Between two successful claims for the same
name, the owner is fixed and new earnings must cover the second payout
and all intervening payouts. Removing rejected attempts preserves the
final state and committed packets.

## Shared treasury

[Reserve](SoraSwap/CodeReferralReserve.lean) also treats any finite
number of independent books with the same treasury, reward asset and
precision. Thresholds and share rates may differ. Solvency means that
the treasury covers the **sum** of the books’ pending rewards. Checking
each book against the whole balance separately would count the same
funds more than once.

Starting from a solvent state, a successful registry call leaves the
other books and the unreserved balance unchanged. For an admitted
external ledger batch, the resulting state is solvent exactly when

```text
treasury debits ≤ prior unreserved balance + treasury credits
```

The amounts in this equation concern the reward asset. The `step`
model applies the condition at the atomic batch boundary. The
`protect` policy checks each external operation against the current
ledger, in addition to the original admission rule. It can refuse
a debit that would temporarily spend reserves even if a later credit
would restore them. Reversing the two operations can change the
decision. These are sufficient policies for the host. The proof does
not establish their enforcement on a live network.

## What Lean executes

The [source checker](../scripts/check_code_sources.py) emits
`referralPrograms`. [Image](SoraSwap/CodeReferralImage.lean) requires
a matching registry and checks each matching file against the
[ABI](SoraSwap/CodeReferralABI.lean) and [instruction sections](SoraSwap/CodeReferralBlocks.lean).
The checks cover eight public entries, four helpers, eleven state
fields, constants, fourteen errors and the declared access roles.
The checked sections span words 1 through 1771. Word zero is outside
the sections. The size check is a lower bound of 1,772 words.

The [machine](SoraSwap/CodeReferralMachine.lean),
[services](SoraSwap/CodeReferralServices.lean) and
[instruction step](SoraSwap/CodeReferralStep.lean) interpret register,
stack, branch, call and host operations with a 1,200-step budget.
[Trace](SoraSwap/CodeReferralTrace.lean) checks the ordered results
of all 42 [symbolic cases](SoraSwap/CodeReferralSpec.lean) in the
kernel. The case set includes combinations unreachable from a sound
book. [Replay](SoraSwap/CodeReferralReplay.lean) proves that agreeing
on the host requests actually made suffices to recover the same
execution. [Selection](SoraSwap/CodeReferralSelect.lean) and
[guards](SoraSwap/CodeReferralGuards.lean) connect a concrete call
frame and host replies to a case.

[Decoding](SoraSwap/CodeReferralDecode.lean) checks the ordered writes
and a possible scoped transfer at word 1703, opcode 44, scope zero.
[Execution](SoraSwap/CodeReferralExecution.lean) resolves the symbolic
amounts, accounts and keys. [Plan](SoraSwap/CodeReferralPlan.lean)
reconstructs the book and payment. [Commit](SoraSwap/CodeReferralCommit.lean)
proves single-call equivalence on well-formed rows at the configured
precision. No state changes survive rejected proposals or failed ledger
admission in this atomic model.

## User data and keys

[Views](SoraSwap/CodeReferralRead.lean) return no explicit member
owner or parent name. The member view returns the bound flag, threshold,
two rates, member pending, earned, paid and claim count, a parent flag
and the four parent counters. A missing row gives zero counters.
These public statistics can be correlated across queries.

[Footprint](SoraSwap/CodeReferralFootprint.lean) bounds reads, writes,
published arguments and asset queries. An aborted contract path has
no writes and no transfer packet. [Receipts](SoraSwap/CodeReferralReceipt.lean)
include arguments already published to the host. A failed owner check
can publish the caller and the stored owner. A ledger denial can
follow a successful proposal. [Privacy](SoraSwap/CodeReferralPrivacy.lean)
proves which projected book fields suffice to determine the symbolic
trace, published values and proposed transfers. This observation
excludes internal storage contents and the actual public view values,
which have their own view proof.

[Sessions](SoraSwap/CodeReferralSession.lean) allow owner identities
outside the claim scope to vary while fixing links, presence flags,
claim-visible owners and counters. [Adaptive calls](SoraSwap/CodeReferralAdaptive.lean)
can branch on previous responses. Under these conditions, the sequences
of replies agree exactly when the admission bits agree. [Funds](SoraSwap/CodeReferralFunds.lean)
gives sufficient conditions for equal responses. The two sessions must
agree on reward registration, reward balances of possible payers including
the treasury, and admission for the relevant transfers. Other balances
can differ.

The [signed call proof](SoraSwap/CodeReferralSigned.lean) reconstructs
the member and accrual amount from a canonical request. The host supplies
definition availability. Claim amounts come from the pre-call book.
[Approval](SoraSwap/CodeReferralApproval.lean) ties each signed payment
to a matching image invocation and the originating browser preparation.
[Journal](SoraSwap/CodeReferralJournal.lean) replays the entire successful
posted scan in order with the original ledger policies. This signed
scan covers accruals and claims **between binding changes**. The broader
batch theorem includes binding changes. Browser provenance additionally
requires a coherent signing directory, a complete accepted timeline,
the specified body decoder and the signed-request assumptions.

[Release](SoraSwap/CodeReferralRelease.lean) checks the complete stream
including surrounding chunks. The exclusions apply to covered signing
keys and supplied sensitive strings in the raw and escape-decoded
bytes, with the modeled encodings. [Output](SoraSwap/CodeReferralOutput.lean)
proves that two related sessions with the same renderer have identical
bytes if both pass, and that both sets of exclusions hold on those
bytes. Passing or failing the release check remains observable.

## Scope and checks

The proof assumes a fresh installation, a stable reward definition
and precision, correct name and account resolution, authenticated
roles and callers, faithful typed storage, representable arithmetic
including cumulative counters, adequate resources and atomic commits.
The single-book treasury equation excludes unrelated withdrawals or
deposits. The shared model requires all outstanding books to be included
and external operations to satisfy the reserve condition. The output results require coverage of all relevant bytes,
encodings, signer profiles and sensitive values. The proofs do not
establish security of unobserved logs, memory, side channels, native
cryptographic implementations, the native VM or a deployed chain.

Run `make verify-lean` for the repository proof suite. Focused checks
from the repository root are available with
`python3 -B -m unittest discover -s tests -p 'test_code_referral_*.py'`.
The tests exercise [image binding](../tests/test_code_referral_image.py),
[deployment](../tests/test_code_referral_deployment.py),
[histories and scale](../tests/test_code_referral_history.py),
[compiled batches](../tests/test_code_referral_batch.py),
[shared reserves](../tests/test_code_referral_reserve.py),
[public reads](../tests/test_code_referral_read.py),
[signed requests](../tests/test_code_referral_signed.py),
[approval and replay](../tests/test_code_referral_approval.py),
[adaptive privacy](../tests/test_code_referral_privacy.py) and
[stream coverage](../tests/test_code_referral_output.py).
