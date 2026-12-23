# DLMM State Layout

Pool scalars:
- initialization and administration: `PoolInitialized`, `PoolOwner`, `AdminRenounced`
- immutable binding: `BaseAsset`, `QuoteAsset`, `VaultAccount`, `LaunchpadExecutorAccount`, `InitializationBin`
- immutable risk configuration: `BinStep`, `ImpactCapBps`, `MinReserveBase`, `MinReserveQuote`, `MaxBinsPerSwap`, `BinLiquidityCap`
- market cursor and fee: `ActiveBin`, `FeePips`
- bounded bin index: `IndexedBinCount`, `FirstIndexedBin`, `InitialPrice`
- range governor: `RangeGovernorEnabled`, `RangeGovernorCadenceSlots`, `RangeGovernorNextSlot`, `RangeGovernorMaxFeePips`, `RangeGovernorTargetActiveBin`, `RangeGovernorMaxActiveBinDrift`, `RangeGovernorLastSlot`, `RangeGovernorLastAction`

## Pool maps

- `BinPrice` stores the validated scale-28 geometric price. Presence is the membership test for the bounded index. `IndexedBinCount` is at most 64, and at most 63 while `InitializationBin` is not a member. A final share burn unlinks the bin and releases its slot. Fee pots, growth and position credits survive retirement. A retired active bin keeps its neighbor links and its last price in `InitialPrice` until trading resumes.
- `PreviousIndexedBin` and `NextIndexedBin` link initialized ids in ascending order. Before the initial active id is indexed, its links locate its nearest neighbors. An absent link denotes the corresponding book edge.
- `BinReserveBase` and `BinReserveQuote` hold tradable inventory. `BinShareSupply` holds the issued shares.
- `BinFeePotBase` and `BinFeePotQuote` each hold a pair of fee balance and cumulative per-share growth. An absent pot has zero balance and growth.
- `Positions` maps each position name to its owner, bin id, shares, base and quote growth snapshots, and base and quote credits. Shares are zero or at least 10^-12. A closed position retains its identity and its uncollected credit.

`mirror_bin` returns base reserve, quote reserve, supply, base growth, quote growth, base pot and quote pot, in that order. For each asset the book accounts for custody as the sum of reserve and fee pot across all indexed bins. Direct unsolicited transfers to the custody account are outside this accounting.

`RangeGovernorLastAction` is a bit mask. Bit 0 records a fee clamp, bit 1 an executed move, and bit 2 a blocked move. A move needs an indexed target and zero payable quote in every crossed bin when moving down, or zero payable base when moving up. The interval includes the previous active bin and excludes the target.

The reserved `launchpad_executor` position is created at initialization, owned by `LaunchpadExecutorAccount`, and fixed to `InitializationBin`. Direct liquidity entrypoints cannot claim that name. The typed launchpad method can update only that position and accepts calls only from the pinned executor subject.

Router scalars:
- `RouterInitialized`
- `RouterOwner`
- `RouterGuardian`
- `RouterPaused`
- `BaseAsset`
- `QuoteAsset`
- `DefaultFeePips`
- `RouterContractAccount`
- `PoolContract`
- `SwapHistoryHead`

Router history maps:
- `SwapHistoryTrader`
- `SwapHistoryInputIsBase`
- `SwapHistoryAmountIn`
- `SwapHistoryAmountOut`
- `SwapHistoryMinOut`
- `SwapHistorySlot`

`RouterContractAccount` is always `context::seiyaku_subject()` captured by `hajimari(...)`; it is not supplied by the deployer. `PoolContract`, both assets, fee configuration, and guardian are immutable. The pause bit is the only router administration state.

`mirror_state()` returns the pool tuple:
1. initialized
2. active bin
3. fee pips
4. bin step
5. active-bin base reserve
6. active-bin quote reserve
7. active-bin total liquidity
8. active-bin share supply
9. impact cap bps
10. minimum base reserve
11. minimum quote reserve
12. maximum bins per swap
13. per-bin liquidity cap

Router `mirror_state()` returns `(initialized, default_fee_pips, paused)`. `router_config()` returns `(base_asset, quote_asset, default_fee_pips, router_subject, pool_contract, paused)`. Each successful route appends `(trader, direction, amount_in, amount_out, min_out, block_height)` under the next monotonic record ID.

All configured assets use Global balances; transfers omit the data space argument and exact transfer permissions identify the unscoped source asset. Pool and router custody accounts are fixed before the first stateful operation. The first-release deployment rejects mismatched existing state rather than migrating or rebinding it.
