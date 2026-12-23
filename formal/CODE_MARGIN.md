<!-- SPDX-License-Identifier: Apache-2.0 -->
# Portfolio margin, collateral and user data

The [portfolio margin contract](../contracts/margin/portfolio_margin.ko)
has three routes to the collateral transfer at word 2182. The Lean
model checks the instruction paths, the typed writes and the committed
ledger effects of all thirteen entrypoints. The conclusions depend on
the host and signing assumptions below.

| Entry | Word | Role | Successful effect |
| --- | ---: | --- | --- |
| `register_market` | 2503 | Admin | Bind a fresh market to the caller, asset, vault, risk weight and liquidation threshold. Both risk parameters must be positive and at most 10,000 basis points. |
| `set_liquidation_penalty` | 2813 | Admin | The controller sets the penalty between 0 and 2,000 basis points. The default is 500. |
| `deposit_collateral` | 645 | AssetOps | Create a fresh account or check its owner and market. Move positive collateral from the owner to a distinct vault and update health. |
| `withdraw_collateral` | 2878 | AssetOps | Pay the owner from the stored market's vault if the amount is positive, covered and leaves health at or above the threshold. |
| `approve_exposure` | 275 | AssetOps | The owner sets an absolute ceiling at least as high as current exposure. |
| `lock_exposure` | 1720 | Entry | The controller increases exposure by a positive amount within that ceiling and refreshes health. |
| `release_exposure` | 2676 | Entry | The controller releases a positive amount up to current exposure and refreshes health. |
| `liquidate_account` | 1033 | AssetOps | Below the threshold, look up precision, return the seizure amount and pay any positive seizure to the controller. Clear exposure, restore full health and increment the count. Approval survives. |
| `main` | 1898 | Anyone | Return 1. |
| `market_state` | 1974 | Anyone | Report presence, weight and threshold. |
| `liquidation_penalty_bps` | 1701 | Anyone | Report the penalty or its default. |
| `exposure_approval` | 976 | Anyone | Return the approval or zero. |
| `account_health` | 1 | Anyone | Return presence, collateral, exposure, health and liquidation count. |

## What the file proves

[CodeMarginBlocks](SoraSwap/CodeMarginBlocks.lean),
[CodeMarginABI](SoraSwap/CodeMarginABI.lean) and
[CodeMarginImage](SoraSwap/CodeMarginImage.lean) bind the directory,
entry masks, roles, argument types, literals, storage schemas, error
table and 3,165 instruction words in thirteen entries and ten helpers.
The generated `marginPrograms` theorem in the
[source checker](../scripts/check_code_sources.py) requires a matching
file and checks every margin file supplied.

[CodeMarginMachine](SoraSwap/CodeMarginMachine.lean),
[CodeMarginServices](SoraSwap/CodeMarginServices.lean) and
[CodeMarginStep](SoraSwap/CodeMarginStep.lean) execute the supported
instructions with symbolic registers, stack, memory and host events.
The optimized account-key comparison used for staged reads is proved
equivalent to equality on all symbolic cells by `sameKey_iff`.
[CodeMarginTrace](SoraSwap/CodeMarginTrace.lean) uses kernel reduction
to compare each run against [CodeMarginSpec](SoraSwap/CodeMarginSpec.lean).
[CodeMarginReplay](SoraSwap/CodeMarginReplay.lean) allows different
hosts that agree on the observed questions.
[CodeMarginQuestions](SoraSwap/CodeMarginQuestions.lean),
[CodeMarginSelect](SoraSwap/CodeMarginSelect.lean) and
[CodeMarginGuards](SoraSwap/CodeMarginGuards.lean) compute the answers
from input values and stored records.

[CodeMarginPaths](SoraSwap/CodeMarginPaths.lean) supplies witnesses
for 82 symbolic outcomes. With a valid market, 81 have witnesses.
With consistent starting accounts, 76 remain. Zero exposure cannot
fail the post-withdrawal health check, an existing owner cannot be
the vault, and the four uncapped branches with implicit precision
are excluded. A witness for a single invocation need not be reachable
from an empty registry.

## From writes to balances

[CodeMarginDecode](SoraSwap/CodeMarginDecode.lean) parses the ordered
writes, payment packet and return register.
[CodeMarginExecution](SoraSwap/CodeMarginExecution.lean) resolves
their operands. [CodeMarginPlan](SoraSwap/CodeMarginPlan.lean) and
[CodeMarginPosting](SoraSwap/CodeMarginPosting.lean) relate the result
to [MarginExecution](SoraSwap/MarginExecution.lean). For nonzero
exposure, each selected health calculation gives the exact rational
floor. Zero exposure gives 10,000 basis points. Liquidation rounds
the exposure plus penalty down to the asset tick before capping it at
available collateral. With a valid configuration and a consistent
unhealthy position, the result is all the aligned collateral, including
when the rounded charge equals that collateral. A zero seizure still
closes the exposure. If
controller and vault coincide, the positive self-transfer leaves the
wallet unchanged and releases the corresponding collateral reserve.

[CodeMarginRuntime](SoraSwap/CodeMarginRuntime.lean) runs the checked
file against independent replies. [CodeMarginCommit](SoraSwap/CodeMarginCommit.lean)
installs the update only after permission and ledger admission.
[CodeMarginStorage](SoraSwap/CodeMarginStorage.lean) folds the raw
typed writes in order, including account initialization and recalculation
from newly written values. [CodeMarginPersist](SoraSwap/CodeMarginPersist.lean)
ties that fold and the payment to the same invocation. A fresh self-deposit
can stage six writes and an unsafe withdrawal two before aborting.
The host must discard them.

[CodeMarginBook](SoraSwap/CodeMarginBook.lean) and
[CodeMarginRouting](SoraSwap/CodeMarginRouting.lean) use one global
namespace for accounts. [CodeMarginRegistry](SoraSwap/CodeMarginRegistry.lean)
and [CodeMarginMulti](SoraSwap/CodeMarginMulti.lean) preserve market
bindings, occupied keys and ownership through interleaved commands.
[CodeMarginProject](SoraSwap/CodeMarginProject.lean) projects a successful
call to its own market. Other markets retain their local rows and
observe the same ledger. [CodeMarginPortfolio](SoraSwap/CodeMarginPortfolio.lean)
and [CodeMarginGlobal](SoraSwap/CodeMarginGlobal.lean) prove ordered
replay, unchanged supply, preservation of ledger backing and exact
wallet equations for every asset and account across the global run.

[CodeMarginHistory](SoraSwap/CodeMarginHistory.lean) and
[CodeMarginBatch](SoraSwap/CodeMarginBatch.lean) additionally prove
single-market custody and prevent repeat liquidation until another
successful lock. [CodeMarginScale](SoraSwap/CodeMarginScale.lean)
checks collateral precision without imposing the same grid on exposure.
[CodeMarginReserve](SoraSwap/CodeMarginReserve.lean) gives the budget
condition for keeping a market and specified outside reserves funded
when other batches use the ledger. The optional guard in this model
is an additional assumption for protected runs. Ledger conservation
alone cannot guarantee that shared vault balances cover every claim.

## User data and keys

[CodeMarginRead](SoraSwap/CodeMarginRead.lean) proves that changing
identities and other hidden fields while preserving the public values
leaves the numerical answers unchanged, including adaptive reads.
The host can additionally distinguish the presence of optional records,
including an explicit zero approval or a stored default penalty.

[CodeMarginFootprint](SoraSwap/CodeMarginFootprint.lean) bounds the
storage keys, writes, asset queries, publications and payment count.
[CodeMarginPublic](SoraSwap/CodeMarginPublic.lean) resolves published
amounts and account identities. Supplied and stored market names are
represented by symbolic slots. [CodeMarginReceipt](SoraSwap/CodeMarginReceipt.lean)
includes pre-abort publications. Even a rejected owner check can
publish the stored owner and caller to the host.
[CodeMarginMask](SoraSwap/CodeMarginMask.lean) and
[CodeMarginPrivacy](SoraSwap/CodeMarginPrivacy.lean) give sufficient
account fields for this observation. The projection covers the symbolic
trace, resolved publications, payment proposal and liquidation return.
It does not claim confidentiality of storage from the host.

[CodeMarginScope](SoraSwap/CodeMarginScope.lean),
[CodeMarginSession](SoraSwap/CodeMarginSession.lean) and
[CodeMarginAdaptive](SoraSwap/CodeMarginAdaptive.lean) compare sessions
with the same market configuration, penalty, public account data and
fixed presence flags. Owners must agree on keys in scope for deposits,
withdrawals or approval changes. For the same adaptive plan,
response histories agree exactly when the writer admission bits agree.
[CodeMarginFunds](SoraSwap/CodeMarginFunds.lean) proves equality given
agreement on asset presence, debit balances and admission for transfers
from designated payers in related states. Those payers include the
vault and every possible depositor on any branch. Other balances and
owner identities outside the scope may differ.

[CodeMarginSigned](SoraSwap/CodeMarginSigned.lean) decodes the route
and account key. Deposits and withdrawals sign an amount, and deposits
also name the market. A liquidation signs the account key and derives
the amount from stored state. For the three payment routes,
[CodeMarginApproval](SoraSwap/CodeMarginApproval.lean) and
[CodeMarginJournal](SoraSwap/CodeMarginJournal.lean) connect a successful
posted scan to checked calls in one registered market and replay the
exact positive-payment rows. This covers uninterrupted segments.
A zero seizure or another intervening change without a payment, such
as a new exposure approval, is absent from the journal. To include its
effects, the next segment needs an authenticated opening state after
that change.

[CodeMarginRelease](SoraSwap/CodeMarginRelease.lean) couples the receipt
to the approved signer and the earliest matching request.
[CodeMarginOutput](SoraSwap/CodeMarginOutput.lean) compares two
credential stores, signer populations and protected records. Under
the stated agreement conditions, common renderer and same surrounding
chunks, both successful session releases have identical bytes and satisfy
both sets of exclusions. The decision to withhold output remains visible.
Checks cover participating signers and explicitly listed idle profiles.
They inspect the raw stream and its escape-decoded form for modeled key
representations and nonempty text tokens, including the covered JSON,
URL and base64 forms.

## Assumptions and checks

The model assumes faithful host arithmetic within representable bounds,
canonical records, stable precision, correct names, lookups, caller
authentication and roles, sufficient resources and atomic rollback.
Single-market custody starts from a sound state with precision enforced.
The signing results assume the stated codec, coherent directory, complete
accepted signing history and modeled signature verification. The release
results require complete coverage of the emitted bytes, codecs, sensitive
values and signer profiles. Native VM equivalence, cryptographic hardness,
machine memory, timing, unmodeled logs and live deployment behavior
remain outside these proofs.

Run `make verify-lean` for the repository suite or
`python3 -B -m unittest discover -s tests -p 'test_code_margin_*.py'`
for the focused regressions. They cover
[image binding](../tests/test_code_margin_image.py),
[path witnesses](../tests/test_code_margin_paths.py),
[commit and rollback](../tests/test_code_margin_commit.py),
[multiple markets](../tests/test_code_margin_multi.py),
[ordered writes](../tests/test_code_margin_storage.py),
[history](../tests/test_code_margin_history.py),
[precision](../tests/test_code_margin_scale.py),
[reserves](../tests/test_code_margin_reserve.py),
[public reads](../tests/test_code_margin_read.py),
[signed requests](../tests/test_code_margin_signed.py),
[approval](../tests/test_code_margin_approval.py),
[posted journals](../tests/test_code_margin_journal.py),
[host publications](../tests/test_code_margin_privacy.py) and
[rendered output](../tests/test_code_margin_output.py).
