<!-- SPDX-License-Identifier: Apache-2.0 -->
# Private transfer helpers from compiled images

[CodeMoveBatch.realized](SoraSwap/CodeMoveBatch.lean) proves that executing
the checked helper programs, decoding their payment packets and running
the ledger gives the same result as the source model for any ordered
list of calls. A call can send one transfer, skip it or abort. Sending
still requires ledger admission. A failed batch commits no prefix.

The scope is all 15 private transfers selected by
[CodeHelper.helper](SoraSwap/CodeHelper.lean) in the reviewed write
catalog. The router's `route_swap_impl` has a
[separate proof](CODE_ROUTER.md). The [source correspondence](CODE_ORIGINS.md)
covers the wider set of principal instructions.

## Programs and guards

[CodeMoveSpec](SoraSwap/CodeMoveSpec.lean) ties the helper names, declared
parameters and operand expressions to the catalog. The table gives
zero-based word PCs in each owner's executable section. Each body
includes both endpoints and any continuation after the return. The
abort column gives the start of a separate six-word handler. Error
numbers are local to the named contract.

| Owner and helper | Body PCs | Transfer PC | Abort PC | Error |
| --- | --- | --- | --- | --- |
| `batch_amm.epoch_auction.move_asset_if_needed` | 2545–2613 | 2599 | 32 | SelfTransfer 36 |
| `bridge.sccp_bridge.move_asset_if_needed` | 3209–3277 | 3263 | 88 | SelfTransfer 28 |
| `dlmm.dlmm_pool.move_asset_if_needed` | 4766–4834 | 4820 | 107 | CustodySelfTransfer 44 |
| `dlmm_hooks.hook_manager.move_asset_if_needed` | 1774–1842 | 1828 | 36 | CustodySelfTransfer 30 |
| `escrow.conditional_escrow.move_asset_if_needed` | 1236–1304 | 1290 | 438 | SelfTransfer 15 |
| `farms.farm.move_asset_if_needed` | 1602–1670 | 1656 | 613 | SelfTransfer 10 |
| `intents.settlement_router.move_asset` | 1714–1782 | 1768 | 154 | SelfTransfer 16 |
| `launchpad.sale_factory.move_asset_if_needed` | 7699–7767 | 7753 | 1091 | SelfTransfer 44 |
| `referral.registry.move_asset_if_needed` | 1649–1717 | 1703 | 210 | SelfTransfer 14 |
| `options.factory.move_settlement_asset` | 5279–5350 | 5337 | 671 | InvalidAuthoritySeparation 42 |
| `cover.policy_manager.move_asset` | 2002–2068 | 2055 | 37 | SelfTransfer 42 |
| `operators.registry.move_asset` | 1314–1377 | 1363 | 246 | SelfTransfer 19 |
| `launchpad.liquidity_executor.move_seed` | 466–530 | 508 | — | None |
| `margin.portfolio_margin.move_market_collateral` | 2095–2225 | 2182 | 381 | IncompleteMarketConfiguration 15 |
| `perps.perps_engine.move_asset_if_needed` | 9134–9251 | 9220 | 651 | InvalidAmount 1627965731 |

- The first nine share a 69-word program. They skip zero, reject
  positive self-transfers and otherwise send the supplied asset.
  Options applies the same guards and reads its settlement asset.
- Cover and operators reject equal accounts even at zero. They send
  zero for distinct accounts, which the ledger refuses. Cover reads
  its settlement asset. Operators uses the caller's asset.
- The seed helper skips zero and equal accounts.
- Margin checks for both the collateral asset and the vault at the
  supplied market key, then fetches the collateral asset. Any missing
  result aborts. The caller supplies both accounts. Vault presence
  alone establishes no relationship between them and the vault.
- Perps skips nonpositive signed amounts and equal accounts. A positive
  transfer between distinct accounts requires successful conversion.
  Under `Host.Sound`, each whole unit converts to 10²⁸ ledger units.

[CodeMoveConversion](SoraSwap/CodeMoveConversion.lean) specializes
the perps case to canonical integer envelopes. With successful host
services, each positive integer in the signed 512-bit domain has an
exact scale-zero quantity envelope. The payment uses its magnitude
times 10²⁸, regardless of the asset tick. The conversion helper checks
the reserved registers and requests status mode. A failure returns
zero in r10 and a nonzero status in r11. The
[numeric source check](../scripts/check_exact_pips.py) pins the reviewed
conversion handler, controls, register writes and syscall identifiers.
That check detects source drift. The Lean theorem concerns the numeric
model and assumes faithful host execution.

## From words to balances

The generated `movePrograms` certificate in the
[source checker](../scripts/check_code_sources.py) requires every owner
and checks every matching file. [CodeMoveBlocks](SoraSwap/CodeMoveBlocks.lean)
counts 1,138 body words, each body containing one `0x6000002c` transfer.
Fourteen handlers add 84 words. [CodeMoveImage](SoraSwap/CodeMoveImage.lean)
checks these slices, callable signatures, frames, state references
and selected literals. [CodeMoveError](SoraSwap/CodeMoveError.lean)
checks the error literal's framing, checksum and hash, matches its bytes
to the CNTR declaration and requires a unique matching variant and code.
[CodeMoveCatalog](SoraSwap/CodeMoveCatalog.lean) connects the transfer
positions to the physical writes and source cards.

[CodeMoveMachine](SoraSwap/CodeMoveMachine.lean) separates the argument
table, saved frame, temporary allocation and result.
[CodeMoveStep](SoraSwap/CodeMoveStep.lean) follows branches with a
144-instruction bound. It checks the restored return frame or the
abort registers. [CodeMoveServices](SoraSwap/CodeMoveServices.lean)
models comparisons, storage reads, conversion, allocation and ordered
publications. [CodeMovePaths](SoraSwap/CodeMovePaths.lean) checks the
[complete event sequence](SoraSwap/CodeMoveTrace.lean) by kernel
reduction for all 64 combinations of six decisions per helper, including
inconsistent presence and fetch answers.

[CodeMoveDecode](SoraSwap/CodeMoveDecode.lean) decodes the observed
source, destination, asset, quantity and zero scope at the transfer PC.
An abort, an extra transfer or a malformed packet fails. A normal return
without a transfer yields an empty operation list.
[CodeMoveLedger](SoraSwap/CodeMoveLedger.lean) checks authorization,
asset existence, positive quantity and funding at each intermediate
state. Even a margin self-transfer requires the full debit and leaves
the ledger unchanged. Each closing balance plus gross debits equals
the opening balance plus gross credits. Supply and issuance policy stay
fixed. An initially backed ledger remains backed.

For a [scale-safe opening ledger](SoraSwap/LedgerScale.lean),
[CodeMoveScale.precise](SoraSwap/CodeMoveScale.lean) characterizes
success with checked storage as ordinary success plus divisibility of
every sent amount by its asset tick. An unaligned payment rolls back
the full batch.

## Storage behind a payment

[CodeMoveStorage](SoraSwap/CodeMoveStorage.lean) reconstructs scoped
paths from the instance address, field and typed market key. Two
market names with the same encoded path in one map must agree. It
decodes stored KRV1 records and resolves asset identifiers. A failed
decode or an unknown asset cannot authorize a payment through a default
asset ID.

[CodeMoveSnapshot.exact_check](SoraSwap/CodeMoveSnapshot.lean)
characterizes the **replay of a positive journal row**. Cover and options
need the exact configured settlement asset. Margin needs a matching
collateral record and a present vault key at the given market. The
helper tests the vault's presence only. It does not decode its account
or verify that it controls the transfer. This snapshot is stable
between the two collateral reads. The general program proof also
covers a fetch failing after both presence checks.

[CodeMoveOpening](SoraSwap/CodeMoveOpening.lean) checks a supplied
journal prefix followed by these reads and a payment marker against
an independently trusted state commitment. It accounts for prior
writes and deletes. The required opening paths are exact and unique.
The argument assumes the supplied store fits the count field and the
checked hash inputs have no conflict. It does not authenticate the root,
instance address, resolver or provenance of the prefix.

[CodeMoveFootprint](SoraSwap/CodeMoveFootprint.lean) proves that these
reads match the decoded lookup order, including the repeated collateral
read. Replacing the snapshot with the staged store preserves the receipt.
For fixed call arguments, changes to unobserved state and the contents
of a present vault leave the modeled receipt and payment unchanged
when the relevant decoded fields and conversion agree. This result
covers the helper's use of the replies. A raw journal or an opening
can itself contain private data and needs separate protection.

## Attribution and disclosure

[CodeMoveAttribution.at_row](SoraSwap/CodeMoveAttribution.lean) takes
an arbitrary committed journal position under the source review, image,
origin, signer and permission checks. It retains the same invocation,
approval, writer receipt, operation index and physical site. For a
helper site, [CodeMoveJournal](SoraSwap/CodeMoveJournal.lean) recovers
the accounts, asset and quantity from the approved bindings. The row
alone cannot identify a market key or signed integer. For each candidate
input, `Compatible` gives the exact condition on host answers for replay
of that positive payment. Compatible replay recovers its ledger step.

[CodeMoveReceipt](SoraSwap/CodeMoveReceipt.lean) includes account
comparisons, lookup keys, conversions, allocations, published operands,
writes and abort details. [CodeMoveHistory](SoraSwap/CodeMoveHistory.lean)
stops at the first abort or ledger refusal, retaining that call's receipt
even on rollback. A missing image or invalid receipt can fail capture.
Changing unrelated host records or hidden balances preserves reports,
success and visible closing balances when the observed wallets include
all sent sources, the required reads agree and grants depend only on
the visible state.

[CodeMoveRelease](SoraSwap/CodeMoveRelease.lean) checks the concatenated
rendering with all supplied earlier and later chunks. A token can span
fields or receipts. Successful release requires coverage of used and
listed idle signers and supplied private text. Protection covers the
raw and escape-decoded streams under the supplied codecs.
[CodeMoveSafety](SoraSwap/CodeMoveSafety.lean) includes the charged and
earliest releasing profiles. Under the stable key read and publication
premises it also excludes the written key export and signing key DER.

These are conditional proofs of the modeled helper executions and
rendered bytes. They assume faithful caller arguments, host services,
authorization and atomic settlement. They do not establish which branch
a deployed VM took, authenticate a live deployment, verify cryptographic
primitives, force clients to scan output, or cover timing, memory erasure
or omitted logs. Public payment fields remain observable.

## Reproduction

Run `make verify-lean` for the library, axiom audit and regression
suites. Run `make verify-lean-bytecode` to check the local compiled
images. Focused synthetic tests cover [guards, scale and balances](../tests/test_code_move_ledger.py),
[image and error mutations](../tests/test_code_move_image.py),
[execution and receipts](../tests/test_code_move_execution.py),
[typed storage](../tests/test_code_move_storage.py) and
[attribution and release](../tests/test_code_move_release.py).
[Continuity tests](../tests/test_asset_continuity.py) exercise changes
to reviewed definitions and theorem statements.
