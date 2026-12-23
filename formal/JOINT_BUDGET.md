# Spending limits across credentials

[JointBudget.lean](SoraSwap/JointBudget.lean) partitions one
[shared journal](MULTI_SIGNER.md) by credential for a fixed asset and
ledger account. The account can be a user account or a contract account.
A tag identifies the signing credential associated with the invocation.
It does not establish ownership of every debited account.

## What the kernel checks

For any list of distinct credential IDs, `balance` proves

```text
closing balance + sum of selected charges + other debits
  = opening balance + incoming value
```

A charge counts outgoing principal from one successful invocation, aggregated
over its instructions. A self-transfer contributes zero. Rejected batches
contribute nothing. Other debits include untagged operations and operations
tagged with an unselected key. Every incoming amount counts, including
refunds and transfers from other users. The empty selection assigns every
debit to the other category. Distinctness prevents counting a key twice.

Give each key a book covering its observed browser releases and a function
from requests to limits in ledger units. `capped` bounds the selected
charges by the sum of those limits in the absence of exceptions. A book
may count a repeated release just once. Additional copies loosen the bound.

`excess` proves the converse diagnostic. Replace selected charges in the
left side above with the sum of the limits. If the left side is now strictly
smaller, at least one selected key has an exception.

* Two successful positive charges for that key use the same signing message.
* A successful charge exceeds the limit for its request.
* At the charged invocation, the earliest source of the signature was a key
  exposure, a body hash collision or another signing route.

The last two cases locate a charged call in the original mixed history and
retain its preceding events. The first case identifies two occurrences in
one key's charge list. Signing the same bytes under different keys alone
does not constitute reuse.

`scripts/check_asset_access.py` instantiates `JointBudget.checked` on the
generated plan. Along with the spending result it supplies the attribution
and per-instruction grant evidence of `MultiSigner.Recorded` for mapped
calls satisfying the signature timing condition.

## One budget for profiles sharing a key

[SharedBudget](SoraSwap/SharedBudget.lean) uses a separate **gross**
allowance for one verification key, asset and account. Transfers out
and burns count. A self-transfer consumes its whole amount and credits
the same amount back. A committed mint or registration consumes no
allowance. The request book counts each listed request once, regardless
of order or repetition. `check` compares every selected approval that
compiles and has a positive charge to the supplied allowance for its
exact request.

For a history accepted by [SharedSafety](SoraSwap/SharedSafety.lean),
`bound` and `loss` apply at every call boundary. Debits tagged with
a different public key appear separately in the balance equation.
The [protected-account check](EFFECT_AUDIT.md#payments-across-signer-profiles)
proves those other debits are zero for the selected balance. It also
bounds the gross debit at each cut of the native event trace.

[Lean examples](SoraSwap/SharedBudgetExamples.lean) exercise two profiles,
a repeated request, an insufficient limit and a charge split across
separately accepted intervals. The combined history rejects reuse.
Two independent interval results alone cannot justify a cumulative limit.

For [consecutive intervals](EFFECT_AUDIT.md#consecutive-audit-intervals),
`SharedSeries.Funded.append` combines the approved lists under one
amount function. The whole-history check counts repeated requests
once and rejects repeated charges. The series maximum limits the
sum of the distinct allowances, so even an unused allowance can put
the series over its maximum.

In the [numeric cursor](PRIVACY.md#what-the-numeric-cursor-reveals),
`reserved` is the sum of the allowances for distinct listed requests.
[NativeLabels.fresh_eq](NativeLabels.lean) shows that testing prior
identifiers and removing duplicates within the current packet selects
exactly the same requests as the full cursor. The amount function and
the dictionary must stay consistent across intervals. The aggregate
can change even when no funds move.

## Covering every protected debit

[NativePortfolio](NativePortfolio.lean) takes a nonempty list of wallet
policies. Each specifies the public verification key, asset, account
index, amount per request and maximum. A policy selects one balance
through the common ledger layout. All policies share the same packet
history and request lists. The first policy uses the numeric checker.
The remaining policies check their own limits and owner bindings on
those same packets. The common record replay runs once.

[NativeDebitCover](NativeDebitCover.lean) checks the resulting events.
Each listed balance must belong to a protected account. No two policies
may select the same native balance. Every protected transfer or burn
source must be listed, even for zero amounts. The balance key includes
the account, asset definition and balance scope. Idle protected balances
are allowed. The transfer recipient need not have a policy just to
receive a credit.

For each asset definition and every prefix of the physical event list,
[NativePortfolioProof](NativePortfolioProof.lean) proves the following.

* Gross protected debits equal the sum of the individual listed
  balances' gross debits in that asset. Self-transfers count in full.
  Credits do not offset payments.
* That sum is bounded by the sum of those policies' reserved amounts,
  which is at most the sum of their maxima. Different asset definitions
  stay separate.
* The full single-wallet report holds for every listed balance. Every
  protected source has a unique policy. Permuting the policies leaves
  the decision and ordered records unchanged.

The [example](NativePortfolioExample.lean) covers a funded payment and
a second asset with zero allowance on the same account. The idle policy
passes its individual check. Submitting it alone to the portfolio check
fails because it leaves the actual payer uncovered. Listing the payer
twice also fails. Both orderings of the complete pair pass.

The caller supplies the protected-account predicate. A balance outside
that set has no portfolio limit. The proof assumes an authentic history
and the common settings described in the [series audit](EFFECT_AUDIT.md#consecutive-audit-intervals).
It concerns principal transfers and burns. Network fees, price changes
and changes in the value of collateral are outside this measure.

## Assumptions and test

The host supplies the credential directory, ordering, call tags, grants
and mapping to the asset plan. The [signature model](SIGNER_TIMELINE.md)
and [request interpretation](SIGNED_BUDGET.md) apply. The theorem neither
derives request limits from JSON nor enforces replay prevention. It makes
no assertion about unobserved calls or whether a deployed host supplied
correct evidence.

Run `python3 -m unittest discover -s tests -p test_joint_budget.py`.
The fixture gives two keys separate grants on the same account, rejects a
third attempted payment and refunds both successful payments. The closing
balance equals the opening balance. Selecting one key puts the second
payment outside its limit. Selecting both proves an exception even after
the refund.
