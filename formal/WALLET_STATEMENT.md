# What one wallet statement reveals

A [released payment record](OPERATIONS.md#what-one-released-record-reveals)
lets a reader reconstruct both parties' balances around a transfer. A
wallet that only needs its own balance and spending history can retain
less. [NativeWalletStatement.release](NativeWalletStatement.lean) is a
local Lean function that returns just the ordered pairs of debit and
credit amounts for one balance. The original records remain sensitive.

## A signed example

In [nativeWalletExample](NativeWalletExample.lean) a test account pays
one unit to `cover.policy_manager.fund_reserve`. The account has a second,
idle asset under the same public key. One unit is 10²⁸ ledger units.
The table uses whole units for readability.

| Selection and evidence | Statement | Reading at zero rows with opening 1 | Reading after one row with opening 1 |
| --- | --- | --- | --- |
| Payer, approved | `[(1, 0)]` | Balance 1, spent 0 | Balance 0, spent 1 |
| Idle asset, approved | `[]` | Balance 1, spent 0 | Outside the statement |
| Unlisted vault or wrong public key | Withheld | No reading | No reading |
| Missing file input or detected seed echo | Withheld | No reading | No reading |

Readings use the opening supplied by the reader. The hypothetical
opening of 1 for the idle asset illustrates how the query works. The
statement itself contains no opening. The payer's closing query fails
if the proposed opening is even one ledger unit short.

The example checks all four inline spellings and both file endings from
the [signed request example](NativeRequestExample.lean). It checks a
seed echo at every file split, duplicate enrollment and three incorrect
offers for the payer. An empty list, a repeated debit and a credit in
place of the debit all fail comparison.

The same example checks a group of statements for each asset. The
payer's asset requires exactly one statement with that debit. The idle
asset requires one empty statement, written `[[]]`. A third asset with
no enrolled plan requires zero statements, written `[]`. A refused
request fails the group check even in the last case.

## Who gets a statement in the model

[Selection](NativeWalletSelection.lean) requires exactly one enrolled
plan matching the full Iroha balance key, including account, asset
definition and scope. The account must be protected and match the
modeled owner of the supplied public key. The plan must have that exact
public key. These conditions check the selected plan. A public key
does not authenticate a reader. The [signed reader](STATEMENT_READER.md)
adds a separate one-use challenge for the specific balance and review.
The following rules describe the underlying wallet projection.

* A failed selection or a refused [request audit](DIGESTS.md) returns
  `none`. The statement gives no reason. A failing output scan suppresses
  the statement. Appending more observations cannot rescue a failed
  digest check on an earlier observation.
* A successful selection and release produce `some rows`. Permuting the
  enrolled plans preserves the result, including refusal. An empty list
  means the selected wallet had no nonzero movements.
* The generated [nativeWalletStatement](NativeWalletCoverage.lean)
  theorem covers every plan in a nonempty accepted series, including idle
  plans. Every positive debit from a protected account identifies exactly
  one plan for the source balance and a row in that plan's statement.
  A credit alone does not require the recipient to be enrolled.

The [image and state audit](IMAGE_EVIDENCE.md#showing-one-wallet)
offers the same ordered amount projection after additional checks of
the deployment, state history and calculated amounts. The generated
`walletImages` theorem ties each accepted row to the operation and
signer evidence at its exact position in the full journal. The stronger
[`controlledImages` theorem](IMAGE_EVIDENCE.md#deriving-payment-inputs)
derives the external payment inputs and the TWAMM tick state from the
same product replay. It preserves the wallet output and its disclosure
criterion on histories accepted by both checks. The generated
`readerImages` theorem combines that audit with the reader's grant,
including for a wallet with no debits in the interval.

## What a row certifies

[The projection](NativeWalletMovements.lean) takes positive outgoing
transfers and burns as debits, and positive incoming transfers and mints
as credits. A positive self-transfer of `q` contributes a single `(q, q)` row.
Its debit must be funded before its credit. Other events with no movement
on this balance contribute no row. The approved principal history
excludes unmatched retirements and relocations.

For a fixed accepted history, [each row](NativeWalletLine.lean) identifies
one physical event, one ordered [operation receipt](OPERATIONS.md),
the states on both sides and the readings recoverable from the original
record. Repeated amounts keep their distinct positions. The row
satisfies both equations

```text
balance after + debit = balance before + credit
spent after           = spent before + debit
```

For each positive debit, [the signer proof](NativeWalletAuthority.lean)
ties the exact plan key to the recorded signer read at the earliest
matching delivery. It checks the authority, request membership, verified
digests and signature evidence. The [argument check](ARGUMENT_DIGESTS.md)
uses the payload on that same request and the stable digest from that
delivery. The [argument record](IDENTIFIERS.md) and [executable
comparison](CALL_FRAMES.md) use the same approved ticket. Their
certificates are proof witnesses. The [transaction comparison](CALL_PAYLOAD.md)
also links successful checks to the inner signature and fee limits.
The artifact and payload bytes stay out of the statement.
The **whole invocation's gross debit**
on this balance fits the limit for that request. Cumulative gross
debits fit the reservation for the series and the plan maximum.
The proof does not identify a unique profile among profiles sharing
a key or attribute an incoming payment to a recipient signature.

[The comparison](NativeWalletCheck.lean) consumes proposed rows in order
as it reads the approved intervals. It skips movements of other balances.
The scan succeeds only when it finishes with no rows left. For fixed
inputs it accepts exactly the released list. Changing an amount, omitting
or inserting a row, or reordering rows to form a different list fails.
Even the empty offer fails on a withheld statement. A different history
can produce the same list. The offer alone cannot authenticate a history.

## What the queries disclose

[WalletRows.answer](SoraSwap/WalletRows.lean) takes a proposed opening
and a count of local rows already processed. It returns a balance and
cumulative gross spend exactly when the statement is present, the count
is in range and every debit through that point is funded. A later credit
cannot repair an earlier shortfall.

With the actual opening amount, [the boundary proof](NativeWalletCuts.lean)
matches the native ledger and the principal ledger at **every** physical
cut. Count only the preceding rows for this wallet. Several physical cuts
can give that same count. Their balance amounts and gross spending agree.
Every count from zero through the statement length occurs. This says
nothing about physical storage presence or the state of other accounts.

**All the readings together disclose the ordered rows.** At a single
opening sufficient for the entire list, subtract consecutive spending
values to recover the debit. Add that debit to the new balance and
subtract the previous balance to recover the credit. The opening query
distinguishes a withheld statement from an empty one. The first
out-of-range query gives the end of the list. The plan maximum suffices
as a hypothetical opening for this reconstruction, even when it differs
from the actual opening.

`WalletRows.exact` proves this equivalence for two statements at a
common sufficient opening. `universal` gives the equivalence over all
openings without a coverage assumption. Any representation answering
all these queries exactly must distinguish different statements.
[The controls](SoraSwap/WalletRowsExamples.lean) show why a single
underfunded opening can hide a suffix, why a final answer loses order
and why balance alone misses the size of a self-transfer.

For just the final balance, a [funding pair](FUNDING.md) suffices.
[NativeWalletDisclosure](NativeWalletDisclosure.lean) proves that
summarizing the rows gives the same pair for the same selected plan and
underlying records. The two release procedures have separate input checks.

## When only balance readings are needed

[NativeWalletBalances](NativeWalletBalances.lean) retains one funding
pair for each prefix, starting with the empty prefix. The pair gives
the least opening needed so far and the balance left at that opening.
For an approved idle wallet the movement list is `[]` and the prefix
summary is `[(0, 0)]`. Both results are withheld if either selection
or the request audit fails. Prefix summaries answer balance queries
without returning cumulative spend. They can limit what the answers
disclose even when the summaries use more storage.

The pairs are exactly what all balance queries reveal. The first
successful opening at each index gives the corresponding pair. For a
verified plan, querying through the plan maximum suffices. This is an
information bound. The proof does not require iterating through the
range in an implementation.

**Removing gross spend still reveals the size of every ordinary debit
and credit.** If two projected histories give identical balance answers
at all openings and positions, they have the same number of rows.
At any position where amounts differ, both rows must be self-transfers
covered by the preceding surplus. Here the surplus is the balance left
at the minimum opening for that prefix. Substituting one such
self-transfer for another preserves all the answers, even with later
rows. The index still advances.

For example, one wallet receives seven units and then transfers either
two or seven to itself. Both synthetic Iroha ledger replays succeed.
Every balance query agrees. Starting at zero, the last reading with
spending enabled gives `(7, 2)` or `(7, 7)`. This example concerns
ledger replay and makes no assumption of signed approval.

## Reconciling the portfolio

For a nonempty accepted series the generated [nativeWalletPortfolio](NativeWalletPortfolio.lean)
theorem puts all enrolled balances at **one common replay state** at
every physical cut. Each wallet uses its own local row count. Its balance
agrees with both ledger models and with the reading that also includes
spending.

[NativeWalletTotals](NativeWalletTotals.lean) groups the plans by asset
definition. The keys in each group are distinct. At every physical cut,
adding the wallets' spending readings gives exactly that asset's
protected outgoing transfers and burns so far. A self-transfer counts
once. The total stays within the sum of the reservations, which stays
within the sum of the plan maxima. No units from different asset
definitions are added together.

The sum exists at arbitrary proposed openings exactly when every plan
in the group can fund its prefix. Both the actual openings and the
individual maxima work. Permuting the plans preserves this sum.
The proof computes each wallet's local row count from the same
physical prefix. The statements contain no shared cut markers.

For the final total, the checker requires exactly one list per plan
in group order. Once checked, the lists alone determine the total.
Reading a whole group requires access to those statements. The proof
gives no permission to disclose one user's rows to another.

## What stays private under this projection

Both views reveal whether selection and the audit together succeeded.
Neither has fields for identifiers, keys, signatures, opening snapshots,
timing, signer evidence or failure reasons. Two withheld results agree
regardless of the reason. On success the views have different meanings.

* `NativeWalletStatement.release` agrees exactly when the ordered debit
  and credit pairs agree. This reveals amounts, direction, order,
  length and self-transfers.
* `NativeWalletPortfolio.balances` agrees exactly when the prefix funding
  pairs agree. As the two replays above show, this can hide the size
  of some self-transfers.

The generated [nativeWalletTwins](NativeWalletTwins.lean) theorem exhibits
three records passing local inspection for the reserve path. Each gives
the payer the same one-unit debit. Two differ in recipient and payer
opening. A third fixes both while changing the recipient's opening.
No function of these payer rows can always recover the full record,
recipient or either opening over that domain. These are locally
inspected examples. They carry no claim of signed admission. Additional
information can still identify a transfer or a counterparty.

## Scope and reproduction

Run `make verify-lean` from the repository root. The gate instantiates
the wallet and reader examples with the checked contract bundle and route
table, checks the Lean modules and runs the regression tests.

The signed-history result assumes linked observations, corresponding
credential inputs, the reviewed body decoder, a matching opening ledger,
scale safety, a modeled execution and a successful private request audit.
It inherits the [history assumptions](OPERATIONS.md#assumptions-and-reproduction)
and [disclosure limits](PRIVACY.md#assumptions-and-coverage-limits).
The proof adds no deployed wallet endpoint, storage policy or access control.
It neither erases the original records nor proves secrecy against
inference, running software behavior, cryptographic hardness or the
external SCCP settlement binding.
