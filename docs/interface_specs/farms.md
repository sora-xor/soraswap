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
- Claims round down to the registered reward asset’s scale. Fractional credits below that scale stay on the position and can be claimed after later accruals.
