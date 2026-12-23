# Referral Interface

Contract: `contracts/referral/registry.ko`

Public entrypoints:
- `hajimari(reward_asset, treasury, claim_threshold, direct_share_bps, parent_share_bps)`
- `main() -> int`
- `bind_member(member)`
- `bind_member_with_parent(member, parent_member)`
- `accrue(member, amount)`
- `claim(member)`
- `registry_config() -> (AssetDefinitionId, AccountId, quantity, int, int)`
- `mirror_member(member) -> (int, quantity, int, int, quantity, quantity, quantity, int, int, quantity, quantity, quantity, int)`

Notes:
- Registry config is immutable after `hajimari(...)`.
- Member ownership is bound to `authority()` when the member is created.
- `accrue` now funds the treasury from the caller before crediting child/parent accounting.
- The treasury account cannot accrue or claim. `accrue` and `claim` called by the treasury fail with `SelfTransfer` (14), because the transfer would move nothing while the member credit was recorded or cleared. Use a treasury that no caller signs as. Binding allows a treasury-owned name and other callers can fund rewards for it, including as a parent. Those credits cannot be claimed while the ownership and treasury remain fixed.
- Accruals must fit the registered reward asset’s precision. For a member with a parent, the direct share rounds down to the asset’s smallest unit and the parent receives the remainder. Both claims together account for the full funded amount.
