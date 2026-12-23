# How much must be available before a payment?

For a fixed sequence of principal operations, Lean computes the smallest
opening amount needed in each balance and in each asset's total supply.
The calculation uses the order of the debits. Sending 3 twice and then
receiving 3 requires 6 at the beginning. Sending 3, receiving 3 and
sending 3 again requires only 3. Both sequences have the same net change.
A transfer to oneself also needs the amount available before the transfer.

## Reading the result

[FundingPlan](SoraSwap/FundingPlan.lean) represents one balance or supply
by a pair `(need, left)`. Starting with exactly `need` leaves `left`.
Any extra opening amount carries through unchanged. For a prefix
`(a, b)` followed by a suffix `(c, d)`, the combined pair is

```text
(a + max(0, c - b), d + max(0, b - c))
```

The operation is associative and agrees with concatenation. For every
possible starting amount, coverage is equivalent to passing **every**
debit test. Each test compares prior debits plus the current debit with
the opening amount plus strictly earlier credits.

[FundingPeak](SoraSwap/FundingPeak.lean) identifies a witness when
`need > 0`. At `need - 1` it finds the unique first unaffordable debit
for that balance or supply. At `need`, the amount immediately before this
debit equals the entire debit. The proof identifies its position even if
the same operation occurs repeatedly. Another balance can have its own
witness at a different position. This calculation holds the trace fixed.
Changing the starting state can also change permissions or the trace.

## What the ledger checks

[FundingLedger](SoraSwap/FundingLedger.lean) proves that testing the
finite list of possible debit sources is equivalent to checking every
account balance and every supply. A burn consumes both an account
balance and supply. A mint credits both. Registration changes policy.

[FundingAdmission](SoraSwap/FundingAdmission.lean) proves an equivalence
with `Ledger.run` for **any** list of operations. Success requires both
amount coverage and the following checks at each successive state.

* The supplied authorization predicate approves the operation.
* A transfer or burn uses a registered asset and positive amount.
* A mint has a positive amount and an available issuance permission.
* A new one-time registration starts from an absent policy and zero supply.

On success the computed policy, balances and supplies determine the
whole closing ledger. On refusal `Ledger.commit` returns the opening
ledger. [Examples](SoraSwap/FundingExamples.lean) include an issue,
transfer and burn cycle. Trying a second mint after the burn fails even
though the amount check passes, and the whole batch rolls back.

## From the contract inventory to a receipt

The generated theorem `fundingHistory` uses the same reviewed entrypoint
and route tables as the asset audit. [FundingHistory](SoraSwap/FundingHistory.lean)
covers every invocation in a mapped history, including failed attempts,
from the ledger after its actual prefix. It proves the funding and
closing equations for the committed journal and attributes each positive
threshold to a specific journal entry and operation. The certified
transfer-only paths preserve every supply and policy. These include all
seven [delegated public writers](ASSET_COVERAGE.md#seven-entrypoints-with-delegated-writes).

[NativeFundingPeak](NativeFundingPeak.lean) computes the pair directly
from the recorded Iroha events. Zero movements and account metadata
contribute no amount. They still occupy their original positions.
For each mapped balance and supply, `nativeFundingReport` proves that
the physical pair agrees with the committed journal and computes the
actual closing quantity from the opening quantity. Every positive
threshold has a relevant physical event with a certified origin.

[NativeDelegatedPost](NativeDelegatedPost.lean) splits a certified series
at **each** interval. It retains the matching record index, both certified
sides, and the ledger after the prefix. For a successfully posted,
nonempty call in the corresponding product window it also retains the
product scan before the call, the transition and a successful suffix.

For every successful invocation, `Located` fixes both the prefix and
suffix of its principal events in the compact record. `segment` selects
any part of that payment list by offset. A failed invocation contributes
an empty segment, with the suffix starting from the same ledger as the
failed call. Given the layout, record, ledger boundaries and neighbouring
calls, [NativeOperationOrder.unique](NativeOperationOrder.lean) proves
that no different operation list fits that segment.

For every tick in a certified TWAMM interval, the visibility check supplies
success and a nonempty payment. The [settlement receipt](SoraSwap/TickSettlement.lean)
is computed from the recovered fills. It retains the exact funding threshold,
the intermediate admission checks under both the invocation and market
policies, and the resulting ledger. Counting fills from zero,
`slice` retrieves the four mapped
events of fill `i` after the principal events of earlier calls plus
`4 × i` events. This index counts principal events only. The compact
record can also contain auxiliary events.

| Matched window | Additional consequences |
| --- | --- |
| Swaps, including swaps within liquidity histories | [SwapPostconditions](SoraSwap/SwapPostconditions.lean) identifies exact input used and output paid for all six routes. The minimum output holds and full-fill routes use the entire order. Funding requires precisely the input used at the trader and the output paid at the vault. A routed swap requires zero opening funds at the router and restores its balances. |
| Direct seeding and sale activation | [SeedPostconditions](SoraSwap/SeedPostconditions.lean) accounts for both deposits from the factory to the vault, the optional quote inventory top-up and the base remainder paid to the treasury. For factory sales the base deposit plus that remainder equals the opening amount raised for the sale. |
| TWAMM tick | [TwammPostconditions](SoraSwap/TwammPostconditions.lean) accounts for each executed route in order and sums the hook custody and vault changes. Reads and price quotes create no principal movements. [Reconciliation](TWAMM_ONLINE.md#recovering-payments-from-the-published-book) derives those transfers from the opening scan and published rows and checks the totals over every registered order. Four movements per processed slice and at most 64 slices give a bound of 256, within the structural route bound of 512. |

These product conclusions require the specified product history and
opening state. A window that checks a different product does not by
itself establish them. The claims about supply and exact amounts concern
the principal ledger. Fees, other host effects and deployment identity
remain separate checks.

## Private authorization

The generated `privateFundingReport` uses the same signed history,
ordered signer observations and wallet plans as the
[private payment audit](EFFECT_AUDIT.md#which-signer-read-authorized-a-payment).
For every plan and positive requirement, the proof relates the **same
physical debit** to the authorized delivery and its signer read. Payer
ownership and spending limits apply to protected sources with a positive
debit. The [signed example](NativeFundingExample.lean) establishes a
nonempty case using the generated cover funding entry, two plans and
a published test key pair. The payer needs one whole unit, the vault needs zero and
supply is unchanged.

[NativeEdVerify](NativeEdVerify.lean) adds a concrete
[key and signature check](ED25519.md) at that same physical debit.
[NativeRequest](NativeRequest.lean) preserves this witness while
requiring agreement of the local payload, the submitted bytes and
both [recomputed digests](DIGESTS.md).
The payer's required opening amount and the order of the recorded
operations are unchanged. The stronger example verifies the two
signatures over the synthetic payment messages and accepts either
supported file ending.

For each positive minimum, [nativeSignedOperations](OPERATIONS.md#which-transitions-can-commit)
identifies a receipt at the same critical debit. The proof connects the
immediate balances and supply at that row with the opening and closing
readings through the recorded prefix and suffix.

[NativeFundingReport.same_trace](NativeFundingReport.lean) proves that
the same layout and ordered events give the same amounts. The amount
calculation needs no signing key or private observation. An amount can
still reveal financial activity. This proof adds no output to a client.
The private audit assumes authentic, complete observations and receipts,
the reviewed decoder, correct layout and scaling, a valid execution and
the [credential assumptions](PRIVACY.md#payment-records-and-disclosure).

A [single-wallet view](PRIVACY.md#what-a-single-wallet-needs-to-retain)
keeps just the funding pair for a selected plan on a successful combined
curl and payment audit. Lean characterizes its disclosure by all possible
opening-amount queries and proves that the wallet's limit bounds the
range needed for that characterization.

The [ordered statement](WALLET_STATEMENT.md#what-the-queries-disclose)
also answers queries after any number of wallet movements. Folding
the rows gives the same minimum and remainder on the same records.
The last balance and cumulative spend alone can lose the order of
the movements.

## Reproduction

Run `make verify-lean` at the repository root. It builds the application
and native modules, audits axiom dependencies, rebuilds the claims from
the contract inventory and checks the [imported pool guarantees](ASSET_COVERAGE.md#imported-pool-guarantees).
The continuity tests change the debit rules, order, witness positions,
authorization, product equations and native linkage to ensure that
weakened statements fail review. No live keys or network deployment are
needed.
