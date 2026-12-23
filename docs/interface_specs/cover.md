# Cover Interface

Contract: `contracts/cover/policy_manager.ko`

Initialization:

- `hajimari(settlement_asset, cover_account, guardian, oracle_authority, default_required_observations, oracle_stale_slots)`

Control and treasury entrypoints:

- `enter_withdrawal_only()`
- `exit_withdrawal_only()`
- `configure_oracle_authority(oracle_authority)`
- `configure_oracle_stale_slots(stale_slots)`
- `configure_product_terms(min_premium_rate_bps, min_term_slots, max_term_slots, min_breach_duration_slots, min_required_observations, min_payout, min_range_width_bps)`
- `sync_automation(executor, job_id, cadence_slots, backlog_cap, safe_mode)`
- `heartbeat(current_backlog, safe_mode)`
- `configure_trigger_lifecycle(cadence_slots, max_items_per_tick, enabled)`
- `fund_reserve(amount)`
- `withdraw_surplus(recipient, amount)`
- `native_lifecycle_tick()`

Policy entrypoints:

- `register_policy(lower_bound, upper_bound, payout_amount, term_slots, breach_duration_slots, required_observations, covered_notional, premium_paid) -> int`
- `record_observation(policy_id, observed_price, oracle_slot, status_flags, attestation_hash)`
- `route_claim(policy_id) -> quantity`
- `push_claim(policy_id) -> quantity`
- `expire_policy(policy_id)`

Views:

- `main() -> int`
- `manager_config() -> (AssetDefinitionId, AccountId, AccountId, int, int, int, int, int, int)`
- `reserve_state() -> (quantity, quantity, quantity, quantity, quantity)`
- `policy_state(policy_id) -> (int, decimal, decimal, quantity, int, int, quantity, quantity, int, int, int, quantity)`: exists, lower bound, upper bound, payout, breach duration, required observations, covered notional, premium, status, breach elapsed slots, breach observation count, claim payout
- `policy_observation(policy_id) -> (decimal, int, int, int)`
- `policy_schedule(policy_id) -> (int, int, int, int, int)`: registration slot, term slots, breach duration slots, armed flag, place in the live list (`0` once closed)
- `policy_claim_window(policy_id) -> (int, int)`: the slot the policy became claimable and the first slot `push_claim` accepts; both `0` for a policy that never became claimable
- `product_terms() -> (int, int, int, int, int, int, quantity, int)`: configured flag, minimum premium rate in basis points, minimum term, maximum term, minimum breach duration, minimum required observations, minimum payout, minimum range width in basis points
- `next_policy_id() -> int`
- `live_policy_count() -> int`
- `automation_state() -> (int, int, int, int, int, int, int)`
- `trigger_lifecycle_state() -> (int, int, int, int, int, int, int)`

The first release keeps cover custody, reserves, and claims in this self-contained manager. It does not store a shared-risk contract address or delegate claim accounting to another contract.

## Custody

`cover_account` is the dedicated settlement-asset treasury. The manager also records the part of its balance that it received or paid itself (`CoverReserveBalance`). New policies are accepted only when both the recorded balance and the account balance, each plus the incoming premium, fully back all existing reserved payouts plus the new payout. Claims transfer the exact reserved payout directly from that account. Expiry releases the reservation without moving funds.

The ledger applies a transfer only after the whole transaction has run, so a later call in the same transaction still reads the balance from before a claim or a withdrawal. The recorded balance changes at once, which keeps one transaction from counting the same funds twice. `withdraw_surplus` cannot consume reserved payout capital by either measure.

Funds sent to the cover account outside this contract do not back new policies; use `fund_reserve` for that. The owner can still withdraw them with `withdraw_surplus`, but only in a slot in which the manager has not already paid a claim or a surplus withdrawal. Otherwise the call is limited to the recorded surplus and fails with `InsufficientReserve` above it. `reserve_state` returns the account balance, so its surplus includes such funds. No view returns the recorded balance separately, and `register_policy` fails with `InsufficientReserve` when that is too small.

A transfer from an account to itself moves nothing, so every entrypoint that moves the settlement asset refuses it with `SelfTransfer`: the cover account cannot fund the reserve, buy a policy, or receive a surplus withdrawal.

## Product terms

Only the owner sets the product terms with `configure_product_terms`. Until they are set, `register_policy` fails with `TermsNotConfigured`. Each policy keeps the terms it was bought with. The setter rejects with `InvalidPolicyTerms` a premium rate outside 1 to 10,000 basis points, a minimum term below 2, a maximum term below the minimum term, a minimum breach duration below 1 or above the maximum term, a minimum observation count outside 1 to 64, a minimum payout that is not positive, and a minimum range width outside 1 to 10,000 basis points.

The first oracle slot after registration can arm the policy with an in-range observation. A breach can start only in a later slot within the term, so even the shortest policy needs two slots.

`register_policy` checks, in this order:

- risk on: not withdrawal-only, not in safe mode, automation backlog within its cap (`WithdrawalOnly`, `AutomationUnsafe`)
- terms configured (`TermsNotConfigured`)
- `oracle_stale_slots >= 1` (`InvalidOracleStaleSlots`)
- `0 <= lower_bound < upper_bound` (`InvalidBounds`)
- `(upper_bound - lower_bound) * 10,000 >= upper_bound * min_range_width_bps`, so the range is at least that share of its upper bound wide (`RangeTooNarrow`)
- `payout_amount >= min_payout` and the payout is exactly transferable at the settlement asset's precision (`InvalidPayout`)
- `covered_notional > 0` (`InvalidNotional`)
- `min_term_slots <= term_slots <= max_term_slots` (`InvalidTermSlots`)
- `min_breach_duration_slots <= breach_duration_slots <= term_slots` (`InvalidBreachDuration`)
- `min_required_observations <= required_observations <= 64` (`InvalidRequiredObservations`)
- `premium_paid * 10,000 >= payout_amount * min_premium_rate_bps`, so the smallest accepted premium is the rate applied to the payout, rounded up (`InvalidPremium`)
- fewer than 64 live policies (`PolicyLimit`)
- the reserve backs the new payout (`InsufficientReserve`)

The maximum term, and the rule that the breach duration cannot exceed the term, bound how long one policy can hold reserve capital and a place in the live list. The minimum range width keeps the minimum premium from buying a range that the next small price move leaves. At 10,000 basis points only a range that starts at zero is wide enough.

## Oracle stale window

`oracle_stale_slots` is how old an observation may be when it is recorded, and how far apart two observations of one breach may be. A window of zero lets no breach continue, so no policy could be paid:

- `configure_oracle_stale_slots` rejects a window below 1 (`InvalidOracleStaleSlots`).
- `hajimari` still accepts zero. While the stored window is zero, `register_policy` fails with `InvalidOracleStaleSlots`, until the owner sets a window of at least 1.
- While any policy is live, `configure_oracle_stale_slots` rejects a smaller window (`OracleStaleSlotsShrinkWhileLive`), because a smaller window could end a breach in progress. A larger window is accepted at any time. A smaller one is accepted once no policy is live.

`configure_oracle_authority` is accepted while policies are live, so the owner can replace a lost or compromised oracle key at once. The new account must differ from the owner, the guardian, and the cover account. Freshness and per-policy slot order apply to its observations as before.

## Observations

Oracle observations are typed calls made by `oracle_authority`. The submitting account's transaction signature binds the entrypoint and every typed argument, avoiding unverifiable relayed JSON. Observations must be fresh (at most `oracle_stale_slots` old when recorded), monotonic per policy, non-degraded (`status_flags == 0`), and carry a positive attestation hash. The oracle, guardian, treasury, and owner accounts must be distinct.

An observation counts for a policy only if its oracle slot is after the policy's registration slot; an earlier or equal slot fails with `ObservationNotAfterRegistration`.

The manager holds no price of its own, so it cannot check the price when a policy is bought. Instead a policy starts unarmed: observations outside its range are recorded and count for nothing until one observation after registration has been inside the range. A policy bought while its breach condition already holds therefore pays only for a later breach, after the price has returned to the range.

## Term and breach duration

A policy has two separate terms:

- `term_slots`: a breach may start at any oracle slot after registration, up to and including `registration_slot + term_slots`.
- `breach_duration_slots`: the breach must then last this many slots, measured between consecutive observations outside the range that are at most `oracle_stale_slots` apart, and be seen in at least `required_observations` observations. The policy then becomes claimable.

A breach in progress ends when an observation inside the range arrives, or when the gap to the next observation is more than `oracle_stale_slots`. After such a gap, that observation starts a new breach only if it is still inside the term.

A policy does not expire while it can still become claimable. `expire_policy` closes an active policy only when both conditions below hold and fails with `PolicyLive` otherwise; the time trigger applies the same test and skips the policy.

- The chain is more than `oracle_stale_slots` past the end of the term, so no observation that starts a breach inside the term can still be recorded.
- No breach is in progress, or the chain is more than twice `oracle_stale_slots` past the breach's last observation, so no observation can still continue it.

A breach that is in progress at the end of the term therefore keeps the policy open until it reaches the breach duration (claimable) or ends (expirable).

## Claims

A claimable policy keeps its live place and its reservation until it is paid. `route_claim` is the owner's claim and is open from the slot the policy became claimable. For `CLAIM_WINDOW_SLOTS` (7200) slots from then the owner claims alone. From that slot on, `push_claim` lets any caller holding `AssetOps` pay the payout to the policy owner, never to the caller; it closes the policy as claimed (status `3`) and frees its place. Before then `push_claim` fails with `ClaimWindowOpen` (45), and it fails with `PolicyNotClaimable` (22) for a policy that is not claimable. `push_claim` reads no balance, so the caller needs no ledger permission on the cover account; a short balance fails the transfer. The time trigger does not pay claims.

## Live policies

Policy IDs are contract-assigned and never reused. At most 64 policies are live (active or claimable) at once; a policy that is claimed or expired frees its place and keeps its record. Status values are `1` active, `2` claimable, `3` claimed, and `4` expired. The time trigger walks the live list, looks at no more than the configured number of policies and at each live policy at most once per tick, and releases the reserve of every policy it expires. `configure_trigger_lifecycle` accepts 1 to 16 policies per tick (`InvalidMaxItems`), because a larger batch can exhaust the memory of one call and stop every later tick. Visiting 64 live policies takes four due ticks at that maximum. A due tick with a budget at least as large as the initial live count visits every policy in that set, including when expiry moves an entry across the starting position.

## Safe mode and withdrawal-only

Safe mode is the automation executor's health flag. `heartbeat` writes it and accepts only the owner and the executor the owner named in `sync_automation` (`OwnerMismatch` for any other `Entry` holder); the owner can also write it in `sync_automation`. `heartbeat` records any backlog that is not negative (`InvalidBacklog`), also one above the cap, and `sync_automation` accepts a cap below the recorded backlog. `register_policy` then fails with `AutomationUnsafe` until a backlog within the cap is recorded or the owner raises the cap. Safe mode, an automation backlog above its cap, and withdrawal-only each stop new policies and nothing else. Observations, claims, and expiry of existing policies run unchanged, so no emergency state stops a holder's breach from being counted while the term runs.
