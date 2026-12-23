# Perpetuals payout amounts

[AmountPerps](SoraSwap/AmountPerps.lean) selects seven transfer sites in
[the perpetuals engine](../contracts/perps/perps_engine.ko). The four
deposits and two withdrawals that forward a signed whole-unit amount use
[AmountFormula](SoraSwap/AmountFormula.lean). The selector inspects the
public root, the path through `settle_collateral`, and the expression
passed to that helper. This distinguishes payments that share the same
final `checked_quantity(amount)` expression.

| Public call | Transfer amount | Product model |
| --- | --- | --- |
| `claim_funding_owed` | Paid portion of a funding debt | [PerpsFunding](SoraSwap/PerpsFunding.lean) |
| `close_position` | Owner payout capped by margin and free surplus | [PerpsFunding](SoraSwap/PerpsFunding.lean) |
| `modify_position` | Profit on a reduction, then any margin withdrawal | [PositionMargin](SoraSwap/PositionMargin.lean) |
| `run_liquidation_pass` | Keeper reward, then the owner's residual | [Liquidation](SoraSwap/Liquidation.lean) |
| `native_lifecycle_tick` | Owner residual with no keeper reward | [Liquidation](SoraSwap/Liquidation.lean) |

## Inputs and timing

The caller supplies the typed arguments and [indexed observations](AMOUNT_READS.md)
for the ticket, address and payment position. Use the state **before funding
settlement for the selected position**, after applicable market updates.
A claim of outstanding funding uses the balances before withdrawing the
receipt. When a modification or liquidation pays twice, both observations
must describe the same opening state for that calculation. The next candidate
in a pass must use the state left by earlier candidates. The model assumes
these observations are authentic and consistent.

The position ID comes from the signed argument or from `scan.position_id`
for a liquidation. The market ID comes from the position map. A manual pass
checks it against the signed market. A native tick checks it against the
market selected by `PerpsLifecycleMarketCursor` and `PerpsNextMarketId`.
Both use the block height supplied as `context::block_height()`, the
queue slot, position status, applicable maintenance terms and mark.
The [combined audit](IMAGE_EVIDENCE.md#deriving-payment-inputs) uses the
manager clock and derives the position ID for each transfer from the
liquidation pass, including the two payments of a single position.

The checker reads pool cash, reserved margin, total funding balances and
the selected market's funding balance. It requires backing for the reserved
and earmarked amounts. For open positions it reads size, entry price, locked
margin, funding owed, the two funding indices and the current market mark.
The calculation derives pending funding and trading gains using signed
floor rounding. In particular, a fractional loss rounds down to a more
negative whole number. The caller supplies no payout, profit or equity
observation.

## What acceptance establishes

`compute_iff` relates success to the selected snapshot and payment equation,
with one whole unit encoded as 10²⁸ ledger units. `pool_read` and
`position_read` expose the source fields and backing checks.

- `claim_paid` bounds payment by debt and available market funds plus surplus.
  Payment and unpaid debt sum to the original claim.
- `close_paid` gives the smaller of nonnegative equity and the budget after
  funding settlement. The pool cash decreases by the payment.
- `adjusted` derives the exact realized profit payment and the withdrawal
  from the signed margin change. It reconciles the pool's cash with both
  payments and any deposit.
- `liquidated` recomputes the keeper reward and bounds the residual plus
  unpaid funding by equity remaining after that reward. Keeper and owner
  payments together account for the decrease in pool cash.

The enclosing operation check must require a positive payment, match the
contract context and compare the computed amount with the ledger entry.
The quantity proofs rely on representable arithmetic, correct record
selection and the supplied market data. They do not authenticate the
oracle, prove the whole pass was scanned in the right order or establish
every admission guard. [PerpsPosted](SoraSwap/PerpsPosted.lean) addresses
the ordered product history under its own assumptions.

[Kernel examples](SoraSwap/AmountPerpsExamples.lean) check the seven
selectors, rejection of unrelated legs, partial funding payments, capped
closes, adjustments and both liquidation paths on synthetic inputs.
Run `cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.AmountPerpsExamples`
to check the module and examples.
