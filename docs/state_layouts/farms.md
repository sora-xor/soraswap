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
- `RewardIndexBasis`

Per-position maps:
- `PositionOwner`
- `StakeOf`
- `Accrued`
- `RewardDebt`
- `CarryDebt`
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

`position_reward_debt(position)` reads two existing entries without advancing the slot.

1. `RewardDebt[position]` is the whole index recorded for the position.
2. `CarryDebt[position]` is the position's scaled fractional credit at that checkpoint. Deriving it from the rounded fourth field of `farm_state()` can introduce a second rounding error.

Notes:
- Emissions no longer accrue directly as `stake * reward_rate` at stake time.
- The farm now tracks slot-synced global emissions, per-position reward debt, and remainder carry so funding exhaustion is deterministic across multi-step accrual, claim, and unstake flows.
- `GlobalRewardIndex` and `RewardDebt` use a scale of 10⁹. The fractional part of the index is `RewardIndexRemainder / RewardIndexBasis`. The basis is the total stake at the last emission. It stays fixed through stake changes so a new position cannot round down an existing position’s credit.
- `CarryDebt` records each position’s share of the scaled remainder at its last checkpoint. Accrual adds the current share and subtracts the checkpoint before dividing by 10⁹ and flooring to 28 places. A sole position settles and clears the remaining fraction.
- The fourth value of `farm_state()` is the carry for the **current** total stake. The farm calculates it as `RewardIndexRemainder * TotalStaked / RewardIndexBasis`, floored to 28 places, or zero when there is no remainder. The next emission uses that same amount.
- `CurrentSlot` and `LastAccrualSlot` advance on every `sync_slot`, `fund_rewards`, `stake`, `unstake` and `claim`. `RewardBudget` only changes after that sync, so a budget funded after an idle period starts emitting at the funding slot.
- `RewardBudget` and `StakeOf` are only credited after the matching transfer into `Treasury`; a caller equal to `Treasury` is refused with `SelfTransfer`.
- Claims round down to the registered reward asset’s scale. Fractional credits below that scale stay on the position and can be claimed after later accruals.
