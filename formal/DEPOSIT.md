# DLMM deposits

[DepositHistory.lean](SoraSwap/DepositHistory.lean) models a deposit against
the result of any [liquidity history](SoraSwap/LiquidityHistory.lean).
It reads the existing position, computes the mint and runs both transfers.
The caller of the theorem supplies no position rows, price, fee amounts,
mint amount or intermediate ledger as independent correctness assumptions.

## From a request to an owned position

The three public routes in [dlmm_pool.ko](../contracts/dlmm/dlmm_pool.ko)
share `add_position_liquidity_impl`. An ordinary order specifies a minimum
share amount. `seed` fixes this minimum at zero. `launchpad` also selects the
reserved slot and initial bin and interprets the ABI argument `min_out` as
the **quote deposit**. The route check requires the configured executor and
two positive amounts for launchpad deposits.

`preview` calls the existing price index and reads the resulting cached
price. It takes the active bin from the pool state and the two asset ticks
from configuration. It recovers both asset rows from the same slot counted
from the end of each position list. Only the next free slot can create a
zero-share row. Older rows stay at their existing slot numbers. `quoted`
derives the row and owner witnesses, route checks and successful application
of [Liquidity.Projection.accept](SoraSwap/Liquidity.lean) from the preview result.

`execute` attempts the positive base and quote transfers in order. `commit`
returns the original state and zero minted shares on failure. Theorems in
`SoraSwap.DepositHistory` give the following guarantees.

| Theorem | Guarantee |
| --- | --- |
| `succeeds` | A particular share amount can be returned exactly when the preview quotes that amount and `Funded` holds. Each positive leg needs an existing asset, enough opening balance and host authorization at the ledger where that leg actually executes. The provider and vault must differ. |
| `rejected` | For a tracked bin, the original state and zero result occur exactly on failed preview or failed funding. This includes failure of the second transfer after the first was admitted. |
| `correct` | A successful deposit in a tracked bin extends the reachable history. The same receipt proves the route binding, positive mint, minimum, exact gross provider debits and vault credits, unchanged supplies, and the other account and asset balances. |
| `Receipt.exact` | In each asset book the owner's share increase equals the returned quantity. At least one of the two provider balances strictly decreases. |

The receipt ties the selected price and admission terms to the original
reserves and share supply. On each side the reserve increases by the amount
less its composition fee, and the entire fee enters the fee pot. The fee
growth increment uses the old share supply. The selected position settles
its old shares at the new checkpoint before receiving the mint. Other
existing positions keep their shares, debt and credit, with nondecreasing
bin growth. They can earn fees on this deposit.

## Early exits in the price and index loops

[DepositLoops.lean](SoraSwap/DepositLoops.lean) expands every break and
the final exit of a bounded loop. `Loop.unique` proves exactly one exit
is enabled. `agreement` proves that selecting its value and checking the
guarded conditions separately gives the same outcome as ordinary execution.
An early break excludes later checks. A failed check before a selected
exit still rejects the operation.

The 18 price iterations have 19 possible exits. The 64 index iterations
have 65 possible exits. `price_loop` and `index` prove agreement with
[BinPrice](SoraSwap/BinPrice.lean) and [BinIndex](SoraSwap/BinIndex.lean)
for any iteration budget. The contract clears the target bin’s old links
before looking for its neighbors. `scan_erased` proves that every forward
lookup occurs strictly below the insertion key, so this early deletion
preserves the scan result. `same_cache` covers the complete cache and
both link directions. `admission` characterizes success even at capacity.
`DepositHistory.merged_execution` carries the equality through both
transfers and position updates, including rejection. These theorems
cover pure arithmetic and stable reads. The separate [bytecode
comparison](BYTECODE.md) must still check the compiler's actual output.

## Scope and checks

Assume correct contract-to-model mapping of every name to its bin, slot and
owner, including the reserved ID and the next unused slot for a new name.
The finite tracked key list must cover the target bin. Configuration,
fee rate, cap, asset precision, authority and starting state must faithfully
describe the contract. The model assumes representable arithmetic and
atomic host rollback. The history carries successful state changes.
Preview combines pure guards and proposed changes, so it does not specify
which error the implementation reports first. The proof does not verify
name resolution, the JavaScript client or deployed bytecode.

Run from the repository root.

```sh
(cd formal && lake build SoraSwap.DepositHistory)
python3 -B -m unittest discover -s tests -p 'test_deposit_history.py' -v
```

[The kernel fixture](../tests/test_deposit_history.py) starts from a synthetic
empty pool. A provider deposits 1,000 units of each asset and receives
2,000 shares. A second provider deposits 100 base units, pays a one-unit
composition fee and receives 99 shares. The fixture checks the reserve,
fee pot, share counts and wallet balances. It also checks the launchpad
reservation, a skipped slot and rollback when the host denies the quote
transfer only after the base debit.
