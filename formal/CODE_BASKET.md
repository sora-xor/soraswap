# N3x quote and settlement proofs

The local bytecode gate produces `basketPrograms`, a proof that a single
loaded N3x hub satisfies [CodeBasketTable.Checked](SoraSwap/CodeBasketTable.lean).
It includes the four writer sites that consume quote results, the private
call traces, the field and literal checks, and the extracted programs.
[CodeBasketPrograms.refinement](SoraSwap/CodeBasketPrograms.lean) takes that
witness and a mapping from asset definitions to scales. For **every**
modeled input and opening book, the extracted program either rejects or
gives exactly the ordered state writes, ordered ledger operations and
result of [N3xExecution.prepare](SoraSwap/N3xExecution.lean). An empty
successful quote and a rejected settlement are distinguishable.

## Coverage

PCs are instruction indices from the start of the local image's code section.

| Entry | PC | Result checked by Lean |
| --- | ---: | --- |
| `quote_mint` | 2664 | Net issuance after per-leg fees, precision, cap and basket target tests |
| `quote_redeem` | 2690 | Sum of net redemptions |
| `quote_redemption_assets` | 2724 | Three net payouts in USDT, USDC, KUSD order |
| `deposit_and_mint` | 805 | Up to three transfers into the vault, one mint and eight state writes |
| `burn_and_redeem` | 183 | One burn, up to three payouts and eight state writes |
| `claim_fees` | 580 | Owner and recipient checks, three reserve clears, up to three payouts |
| `set_target_tolerance_bps` | 3074 | Initialized owner, signed input in 0 through 10,000, one tolerance write |

[CodeQuoteMachine](SoraSwap/CodeQuoteMachine.lean) follows both sides of
symbolic branches and the taken edge of known branches. It checks stack
allocation, aligned argument and result tables, the saved registers and
the return count. An unknown instruction, unmatched call, unrecognized
branch or exhausted extraction budget fails the check. An explicit abort
is a recognized path. The [quote table](SoraSwap/CodeQuoteTable.lean) checks
14 bodies, including the three views, the private calculations at 2038
and 2821 and their helpers. The [caller extractor](SoraSwap/CodeBasketMachine.lean)
checks six more bodies, including the owner and external-account guards.
It accepts a zero skip only when the positive branch transfers the tested
amount and both branches have the same remaining effects. It checks
single-word storage packing, rejects a second write to the same key and
rejects a fresh read of a key already written in this invocation.

[CodeQuoteLiterals](SoraSwap/CodeQuoteLiterals.lean) and
[CodeBasketFields](SoraSwap/CodeBasketFields.lean) bind the state key
and schema literals to all 22 hub fields, check numeric constants and
associate each public method with its directory entry and asset effect
mask. The mask distinguishes tracked asset instructions and dispatch.
The separate event lists specify the state writes.

## From quantities to committed operations

[CodeQuoteViews](SoraSwap/CodeQuoteViews.lean) proves equality of optional
results for the three public views and the complete private return tables.
The mint table carries issuance followed by three fees. The redemption
table carries three payouts followed by three fees. The model uses
nonnegative quantities counted in units of 10⁻²⁸. A missing optional scale
on a readable definition defaults to 28. An unreadable definition rejects
the quote. The target check compares the largest absolute deviation to
tolerance and, where necessary, the previous relative deviation.

[CodeQuoteCalls](SoraSwap/CodeQuoteCalls.lean) follows caller activations
through argument setup, result copies and selection. [CodeQuoteBinding](SoraSwap/CodeQuoteBinding.lean)
fixes the selected words and dependencies. [CodeQuoteDelivery](SoraSwap/CodeQuoteDelivery.lean)
relates positive amounts to a ledger operation and the published frame.
That last step assumes the ABI reads correctly interpret the return words,
canonical identities, the authority capture and preservation through
publication. The [stateful interpreter](SoraSwap/CodeBasketEval.lean)
independently derives the whole ordered batch, including skipped legs and
repeated asset IDs. The ordered comparison distinguishes equal payments
at different positions.

[CodeBasketSafety](SoraSwap/CodeBasketSafety.lean) proves the exact written
key set without duplicates and equality of every projected storage
location after commit. All other locations retain their opening values.
On a denied operation after any successful prefix, the modeled transaction
discards the entire batch and all pending writes, including fee reserve
clears. A successful claim exhausts the reserves. A second claim without
intervening accrual fails. The invariant connects backing, token supply,
vault balances, tolerance and the sum of paid and outstanding fees.
Leg custody is ghost state. Any initial surplus is part of the ledger
invariant.

[CodeBasketHistory](SoraSwap/CodeBasketHistory.lean) extends the existing
approved history model. It checks the book at every prefix, the request
and signer evidence for each posted N3x payment, and the exact compiled
receipt and successor ledger. It assumes a valid opening state, a stable
hub configuration, successful effect and continuity audits and isolated
unrelated batches. The history covers successful nonempty batches.
The single-call theorems separately cover refusals and tolerance changes.

In `exampleHistory`, the synthetic opening book accepts deposits of
10, 10 and 20 units. The hub mints 36. Burning 36 pays 35, and the owner
then claims 5. Lean checks the intermediate ledgers, all three receipts
and consumption of the reviewed requests for arbitrary starting scratch
words and sufficient evaluation depth.

## Data and key boundary

* [CodeQuotePrivacy](SoraSwap/CodeQuotePrivacy.lean) proves equality of
  both private tables and all three views, including fees and rejection,
  across matching quote parameters. When unavailable, the views reveal
  only rejection. Authority, signing material, custody, fee reserves and
  unrelated scratch words can vary.
* [CodeBasketPrivacy](SoraSwap/CodeBasketPrivacy.lean) proves that the
  staged receipt is fixed by the operation, public configuration, account,
  permission and availability flags, and book values excluding ghost
  custody. Final visibility also depends on ledger admission. Accounts,
  amounts and storage changes are observable.
* [CodeBasketApproval](SoraSwap/CodeBasketApproval.lean) uses a unique
  approval for the key and request, a reviewed hub snapshot and an
  authenticated browser release. It identifies the prepared payload,
  the two modeled signature attestations, the exact approved operations
  and the receipt on success. A releasing profile may share a key with
  the charged profile.
* [CodeBasketProtection](SoraSwap/CodeBasketProtection.lean) transfers
  a successful credential and private-text scan of the approved plan to
  the same disclosure of a committed receipt. It covers concatenated
  canonical ledger fields, decimal state index and value strings and the
  numeric result, including matches spanning field boundaries and the
  modeled escape decoding. The scan must cover the signing seed and
  specified nonempty private strings. This theorem supplies no blanket
  confidentiality claim for arbitrary output encodings.

The proof boundary includes the instruction decoder, the modeled register,
memory and host behavior, well-formed typed inputs, an authenticated
context, stable state reads, account resolution and atomic ledger and
storage semantics. The host scale interpretation assumes legal scales up
to 28, exact representable intermediates, and the specified floor and
decimal conversions. Equality of optional results collapses abort reasons.
Resource failures, malformed host data, timing, error metadata, arbitrary
logs, secret handling outside these projections, cryptographic hardness
and the identity of any deployed image are outside these results. These
proofs cover an already configured hub. They do not establish end-to-end
correctness of the whole DEX or of the Iroha runtime.

## Checking the proofs

Run `make verify-lean` for the general library, dependency audit and
synthetic tests. Run `make verify-lean-bytecode` to compile local artifacts
and check the [generated image proof](../scripts/check_code_sources.py).
The tests include instruction changes, rounding and rejection boundaries,
misordered fields, altered call tables and altered zero branches.
The reviewed definitions and theorem statements are pinned by the
[continuity check](../scripts/check_asset_continuity.py). No signing key
or deployment is needed.
