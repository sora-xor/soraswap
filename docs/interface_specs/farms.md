# Farms Interface

Contract: `contracts/farms/farm.ko`

Public entrypoints:
- `hajimari(stake_asset, reward_asset, treasury, reward_rate)`
- `main() -> int`
- `sync_slot() -> quantity`
- `fund_rewards(amount) -> quantity`
- `stake(position, amount)`
- `unstake(position, amount)`
- `claim(position)`
- `farm_config() -> (AssetDefinitionId, AssetDefinitionId, AccountId, quantity)`
- `farm_state() -> (int, int, int, decimal)`
- `mirror_position(position) -> (int, quantity, quantity, quantity, quantity, quantity, quantity, quantity)`

Notes:
- Farm config is immutable after `hajimari(...)`.
- Stake positions are caller-owned through `authority()`.
- Stake, claim, unstake and `sync_slot()` accrue rewards through the committed block height. A global reward index and each position’s reward debt determine its share of the available budget.
- `fund_rewards` accrues through the committed block height before it adds to the budget, like stake, claim and unstake. A new budget is emitted only for slots after the funding call, never for slots that passed while the budget was empty.
- The treasury account cannot be a funder or a staker. `fund_rewards`, `stake`, `unstake` and `claim` fail with `SelfTransfer` (10) when the caller is the treasury, because the transfer would move nothing while the budget or the stake was still recorded. Deploy the farm with a treasury that no caller signs as.
- Claims round down to the registered reward asset’s scale. Fractional credits below that scale stay on the position and can be claimed after later accruals.
