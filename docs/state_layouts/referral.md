# Referral State Layout

Singleton scalar state:
- `RewardAsset`
- `Treasury`
- `ClaimThreshold`
- `DirectShareBps`
- `ParentShareBps`

Per-member maps:
- `MemberOwner`
- `ParentMember`
- `Accrued`
- `TotalAccrued`
- `TotalClaimed`
- `ClaimCount`

View tuple fields returned by `mirror_member()`:
- `soraswap_referral_bound`
- `soraswap_referral_claim_threshold`
- `soraswap_referral_direct_share_bps`
- `soraswap_referral_parent_share_bps`
- `soraswap_referral_accrued`
- `soraswap_referral_total_accrued`
- `soraswap_referral_total_claimed`
- `soraswap_referral_claim_count`
- `soraswap_referral_parent_bound`
- `soraswap_referral_parent_accrued`
- `soraswap_referral_parent_total_accrued`
- `soraswap_referral_parent_total_claimed`
- `soraswap_referral_parent_claim_count`

View tuple fields returned by `registry_config()`:
- `soraswap_referral_reward_asset`
- `soraswap_referral_treasury`
- `soraswap_referral_claim_threshold_config`
- `soraswap_referral_direct_share_bps_config`
- `soraswap_referral_parent_share_bps_config`

Notes:
- `DirectShareBps` and `ParentShareBps` are singleton routing parameters keyed under the `registry` slot and must sum to `10000`.
- `MemberOwner` binds each named member to the caller that created it.
- `ParentMember` links a child member to an upstream member whose owner receives the routed parent-share accrual.
- `mirror_member()` reports the selected member plus its linked parent member, if present, through `/v1/contracts/view`.
- `Accrued` and `TotalAccrued` are only credited after the matching transfer into `Treasury`; a caller equal to `Treasury` is refused with `SelfTransfer`.
- Accruals must fit the registered reward asset’s precision. For a member with a parent, the direct share rounds down to the asset’s smallest unit and the parent receives the remainder. Both claims together account for the full funded amount.
