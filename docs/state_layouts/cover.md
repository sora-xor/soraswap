# Cover State Layout

Singleton state:

- initialization and authority: `CoverInitialized`, `CoverOwner`, `CoverGuardian`, `CoverOracleAuthority`
- custody and safety: `CoverAccount`, `CoverSettlementAsset`, `CoverWithdrawalOnly`
- reserve accounting: `CoverReservedPayout`, `CoverReserveBalance`, `CoverLastPaidSlot`, `CoverPremiumCollected`, `CoverSettledPayouts`
- oracle policy: `CoverDefaultRequiredObservations`, `CoverOracleStaleSlots`
- product terms: `CoverTermsConfigured`, `CoverMinPremiumRateBps`, `CoverMinTermSlots`, `CoverMaxTermSlots`, `CoverMinBreachDurationSlots`, `CoverMinRequiredObservations`, `CoverMinPayout`, `CoverMinRangeWidthBps`
- automation: `CoverAutomationExecutor`, `CoverObservationJobId`, `CoverAutomationCadence`, `CoverAutomationBacklogCap`, `CoverAutomationBacklog`, `CoverAutomationSafeMode`
- lifecycle: `CoverLifecycleCadenceSlots`, `CoverLifecycleMaxItems`, `CoverLifecycleEnabled`, `CoverLifecycleNextSlot`, `CoverLifecycleCursor`, `CoverLifecycleLastSlot`, `CoverLifecycleLastProcessed`
- append-only policy counter: `CoverNextPolicyId`
- live list length: `CoverLivePolicyCount`

`hajimari` leaves the product terms unset (`CoverTermsConfigured == 0`); only `configure_product_terms` writes them. `CoverDefaultRequiredObservations` is set by `hajimari` and reported by `manager_config()`; no policy rule reads it. `CoverAutomationBacklog` can exceed `CoverAutomationBacklogCap`; no new policy is registered while it does. `CoverLifecycleMaxItems` is at most 16. `CoverOracleStaleSlots` can be `0` only as written by `hajimari`, and no policy is live while it is; once any policy is live it is at least 1 and does not decrease.

Live list:

- `CoverLivePolicyAt`: place `1..CoverLivePolicyCount` to policy ID
- `CoverPolicyLiveIndex`: policy ID to its place, `0` once the policy is closed

The list holds exactly the policies with status `1` (active) or `2` (claimable), at most 64. Registration appends. Closing a policy (claim or expiry) moves the last entry into the freed place, so the list stays dense. `CoverLifecycleCursor` is a place in this list. A tick normalizes its starting position before the first visit. After wrapping below that position, a tail entry at or above it has already been visited. When expiry moves such an entry into the current position, the cursor advances past it. An unvisited replacement stays at the cursor for the next visit. The starting position is local to the tick.

Per-policy maps:

- identity and terms: `CoverPolicyOwner`, `CoverPolicyLowerBound`, `CoverPolicyUpperBound`, `CoverPolicyPayoutAmount`, `CoverPolicyCoveredNotional`, `CoverPolicyPremiumPaid`
- timing and status: `CoverPolicyTermSlots`, `CoverPolicyBreachDurationSlots`, `CoverPolicyRequiredObservations`, `CoverPolicyStatus`, `CoverPolicyRegistrationSlot`
- breach state: `CoverPolicyArmed`, `CoverPolicyBreachStartSlot`, `CoverPolicyBreachElapsedSlots`, `CoverPolicyObservationCount`
- oracle audit state: `CoverPolicyLastOracleSlot`, `CoverPolicyLastObservedPrice`, `CoverPolicyLastAttestationHash`
- settlement: `CoverPolicyClaimPayout`, `CoverPolicyClaimableSlot` (the slot the policy became claimable, `0` until then; `push_claim` opens `CLAIM_WINDOW_SLOTS` later)

`CoverPolicyArmed` is `1` once an observation after registration has been inside the policy's range. `CoverPolicyObservationCount` counts the observations of the breach in progress and is `0` when there is none; while it is positive, `CoverPolicyLastOracleSlot` is the slot of that breach's last observation. Records of closed policies are kept.

Reserve invariants:

- `CoverReserveBalance >= CoverReservedPayout`. Every entrypoint keeps this; the contract declares it as the invariant `reserve_backed`. It holds for an instance first deployed with this code, not for one upgraded in place.
- `ledger::asset::balance(CoverAccount, CoverSettlementAsset) >= CoverReserveBalance` once a transaction's transfers are applied, as long as nothing else spends from the cover account
- `CoverReservedPayout` is the sum of `CoverPolicyPayoutAmount` over the live list
- Each reserved payout fits the settlement asset's precision so a claim can pay it in full.
- as long as nothing moves the settlement asset to or from the cover account outside this contract, its balance is the reserve funded through `fund_reserve`, plus `CoverPremiumCollected`, minus `CoverSettledPayouts`, minus surplus withdrawn

`CoverReserveBalance` is the settlement asset this contract has received, less what it has paid: funding and premiums add to it, claims and surplus withdrawals subtract. Assets sent to the cover account directly are not in it until `withdraw_surplus` counts them. `CoverLastPaidSlot` is the slot of the last claim or surplus withdrawal, `-1` before the first. `withdraw_surplus` counts directly sent assets only when that slot is not the current one, because until the transaction ends the account balance still includes what was paid in it.

Registration checks the first invariant, and the account balance, against the projected post-premium amount before reserving a new payout. Claim and expiry atomically remove exactly one policy's payout from `CoverReservedPayout` and the policy from the live list; only a claim also transfers that amount and increments `CoverSettledPayouts`. A premium is recorded only together with its transfer: a caller that is the cover account itself is refused.

There is no risk-vault contract binding or cross-contract liability key in the first-release layout. `reserve_state()` exposes live balance, reserved payout, surplus, cumulative premiums, and cumulative paid claims.
