# Signed requests and aggregate principal loss

[SignedBudget](SoraSwap/SignedBudget.lean) checks a limit for each signed
request against the complete principal history. Fix one signer, one wallet
and one asset. They can be chosen independently. The limit is a function
of the parsed HTTP request, expressed in that asset's ledger units.

## Bound

For each successful tagged invocation, add all the outgoing amounts for
the selected wallet and asset. Count each instruction's debit less its
credit, floored at zero. Two transfers in one batch therefore consume the
same request limit. A self transfer costs zero. A failed batch contributes
nothing even if the first transfer passed. The theorem `balance` reconciles
this list of charges with the final balance and all other flows.

Let the request list contain every estimated browser submission observed
for the signer. It can contain just one copy of each distinct request.
Under [the timing and routing assumptions](TIMED_HISTORY.md), if

    opening balance > closing balance + untagged outgoing amounts
                      + sum of the request limits

then `excess` proves at least one of the following.

* Two **different positive committed charges** have identical canonical
  signing messages. A failed attempt followed by one successful retry
  cannot witness this case.
* A particular successful batch spends more than its request limit.
* At a particular successful batch, the first event supplying its HTTP
  signature was exposure of that key, a request with a different body
  and the same digest and signing message, or a signed call from another
  route. The event is in the prefix preceding the debit. A subsequent
  exposure alone cannot witness this case.

The proof takes a matching request out of the list for each charge.
Distinct signing messages ensure that no later charge needs that request
again. The [generated bundle theorem](../scripts/check_asset_access.py)
also supplies the contract attribution and grant at each journal position.

## Scope

The amount function can reject unsupported requests by assigning zero.
Interpreting a payload, mapping the account, choosing its units and
enforcing limits or replay protection are external obligations. The
theorem makes no assumption that these controls succeed. It gives
necessary explanations for excess loss. Their presence alone does not
imply a loss. Unused requests and repeated copies in the list can make
the bound loose. The result inherits ideal signatures, faithful tags,
a complete observation history and atomic ledger execution. Fees and
unmodeled ledger activity are excluded.

[The kernel fixture](../tests/test_timed_history.py) uses the same
one-unit cover funding request with two opening balances. With one unit,
only one retry commits. With two units, two payments commit against the
same message and exceed the one-request limit. In a separate synthetic
batch two transfers consume a single two-unit charge. With only one
unit available the whole batch rolls back.

[FarmBudget](FARM_CALLS.md#the-spending-bound-for-one-wallet) specializes
the bound to the complete farm payment history. It accounts for other
wallets and identifies missing or mismatched evidence on deposits.
[FarmAllowance](FARM_CALLS.md#wallet-losses-across-signing-keys) uses
the stronger posted scan to derive a single spending bound across all
keys for one wallet. It decodes the actual browser bodies and counts
each distinct key and body pair once.

The [complete request bounds](WRITER_RECEIPTS.md#wallet-spending-over-a-history)
use the effect audit's signing-message check. They distinguish fresh
timestamps and nonces and reconcile uncharged requests separately for
each wallet. For farms and DLMM the quantities come from the submitted
fields. For the [n3x hub](WRITER_RECEIPTS.md#n3x-hub) the signed fields
determine the gross debits. The credits also use the checked reserve book.

For [escrow and intents](WRITER_RECEIPTS.md#escrow-and-intents), a fill's
signed amount alone can overstate its debit. The offer fixes the output
asset and whether the solver pays the maker. For all writers, a separate
[source-based accounting identity](SOURCE_REPLAY.md#correctness-and-authorization)
uses complete requests and supplied state and quote evidence. It gives
an exact retrospective reconciliation, without promising a price for a
future execution.
