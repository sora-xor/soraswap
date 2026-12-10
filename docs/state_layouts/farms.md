# Farms State Layout

Singleton scalar state:
- `StakeAsset`
- `RewardAsset`
- `Treasury`
- `RewardRate`
- `TotalStaked`
- `RewardBudget`
- `RewardDistributed`
- `CurrentSlot`
- `LastAccrualSlot`
- `GlobalRewardIndex`
- `RewardIndexRemainder`

Per-position maps:
- `PositionOwner`
- `StakeOf`
- `Accrued`
- `RewardDebt`
- `PositionClaimed`

View tuple fields returned by `mirror_position()`:
- `soraswap_farm_position_registered`
- `soraswap_farm_stake`
- `soraswap_farm_accrued`
- `soraswap_farm_claimed`
- `soraswap_farm_total_staked`
- `soraswap_farm_reward_budget`
- `soraswap_farm_reward_distributed`
- `soraswap_farm_reward_rate`

View tuple fields returned by `farm_config()`:
- `soraswap_farm_stake_asset`
- `soraswap_farm_reward_asset`
- `soraswap_farm_treasury`
- `soraswap_farm_config_reward_rate`

View tuple fields returned by `farm_state()`:
- `soraswap_farm_current_slot`
- `soraswap_farm_last_accrual_slot`
- `soraswap_farm_global_reward_index`
- `soraswap_farm_reward_index_remainder`

Notes:
- Emissions no longer accrue directly as `stake * reward_rate` at stake time.
- The farm now tracks slot-synced global emissions, per-position reward debt, and remainder carry so funding exhaustion is deterministic across multi-step accrual, claim, and unstake flows.
- `CurrentSlot` and `LastAccrualSlot` advance on every `sync_slot`, `fund_rewards`, `stake`, `unstake` and `claim`. `RewardBudget` only changes after that sync, so a budget funded after an idle period starts emitting at the funding slot.
- `RewardBudget` and `StakeOf` are only credited after the matching transfer into `Treasury`; a caller equal to `Treasury` is refused with `SelfTransfer`.
- Claims round down to the registered reward asset’s scale. Fractional credits below that scale stay on the position and can be claimed after later accruals.
