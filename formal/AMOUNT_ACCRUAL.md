# Farm rewards, margin seizure and vested sale claims

[AmountAccrual](SoraSwap/AmountAccrual.lean) selects the amount expression
in three public entrypoints. The link to the ledger write uses the generated
[call bindings](SoraSwap/AssetBindings.lean). The selector requires the
expression to originate in the public frame. The checker receives the typed
arguments, indexed state reads, external observations and transferred asset
scale through [AmountFormula.Inputs](SoraSwap/AmountFormula.lean).

| Entrypoint | Signed field | Calculation |
| --- | --- | --- |
| [Farm claim](../contracts/farms/farm.ko) | `position` | Round accrued rewards down to the reward asset's precision |
| [Margin liquidation](../contracts/margin/portfolio_margin.ko) | `account_key` | Round exposure plus penalty down, then cap by available collateral |
| [Allocation claim](../contracts/launchpad/sale_factory.ko) | `allocation` | Compute the vested quantity at the observed height and subtract prior claims |

The supported scale is at most 28. Quantities are expressed in units of
10⁻²⁸. One tick at asset scale *d* is 10^(28 − *d*) of these units.
A missing observation fails even where the source gives a default for an
observed absent entry. The enclosing payment check must require a positive
amount and the correct contract context.

## Farm claim

The `Accrued[position]` observation is the value **after** synchronization
and position accrual and **before** the transfer. `farm_amount` proves the
calculated amount is a multiple of the tick, never exceeds accrual and
leaves less than one tick. `farm_reward` gives equality with
[FarmCustody.reward](SoraSwap/FarmCustody.lean) when the position and
asset tick match. The [farm replay](SoraSwap/FarmPosted.lean) addresses
the history producing that accrual.

## Margin liquidation

The account key indexes collateral, exposure and the market name. An absent
market name defaults to the account key. The market's penalty is a decimal
rate in basis points. `penalty_iff` checks the 0 to 2,000 range and uses 500
only for observed absence. The formula reads balances before liquidation
writes the new collateral and clears exposure. For tick-aligned collateral,
`margin_amount` applies [Markets.Margin.liquidation](SoraSwap/Markets.lean).
It proves the seizure bound, the remaining collateral equation, and the
alignment of both values. The health and authorization tests require the
[margin replay](SoraSwap/MarginPosted.lean).

## Allocation claim

The allocation determines its sale through `AllocationSale`, with the
source's literal `missing` fallback. The calculation reads the total,
already claimed quantity, sale start and end slots, and the host's
`context::block_height()` integer. It requires a positive window length and
tick-aligned allocation and prior claims. [Launchpad.vested](SoraSwap/Launchpad.lean)
returns zero before the start, the rounded proportional amount during the
window, and the entire allocation at or after the end. `vesting_amount`
proves that an accepted payment is positive and tick-aligned, and that the
previous claims plus this payment equal the vested quantity. This excludes
underflow and a further payment against the same cumulative target once it
has been fully claimed. The [sale replay](SoraSwap/SalePosted.lean) checks
the lifecycle, available inventory and allocation ownership.

Authenticity of the supplied observations, correspondence with deployed
state and successful execution of the relevant branch are separate
obligations. The [kernel examples](SoraSwap/AmountAccrualExamples.lean)
cover selectors, scale differences, default and fractional penalties, caps,
missing evidence, endpoints and repeated claims. Run
`cd formal && LEAN_NUM_THREADS=2 lake build SoraSwap.AmountAccrualExamples`
to check the modules.
