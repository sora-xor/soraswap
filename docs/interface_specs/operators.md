# Operators Interface

Contract: `contracts/operators/registry.ko`

Entrypoints:
- `main() -> int`
- `register_operator(service, operator_owner, bond_asset, bond_vault, fee_asset, fee_vault, min_bond)`
- `bond(service, amount)`
- `request_unbond(service, amount)`
- `withdraw_bond(service) -> quantity`
- `set_unbond_delay(slots)`
- `heartbeat(service, slot, health_bps)`
- `accrue_fees(service, amount)`
- `claim_fees(service) -> quantity`
- `operator_state(service) -> (int, quantity, quantity, decimal, int, quantity, int)`
- `unbond_state(service) -> (quantity, int, int)`

Notes:
- Services are labels such as `solver`, `keeper`, `oracle`, `relayer`, or `executor`.
- Bond and fee custody accounts are registered explicitly; heartbeat telemetry does not mutate fee accrual.
- `request_unbond` rejects amounts that exceed the bond asset's precision with `InvalidAssetPrecision` (20). A rejected request leaves the pending amount and its release slot unchanged.
- A newly registered service is jailed until its bond reaches the minimum. Heartbeats require that minimum bond and a strictly increasing slot at or below the current block height. A heartbeat below `5000` health bps jails the service, and a heartbeat at or above `5000` clears the flag.
- `request_unbond(service, amount)` is for the service's operator. The amount leaves the bonded amount at once and stays in the bond vault as pending until its release slot, the request slot plus the unbond delay. A service whose bond falls below its minimum is jailed, so accrued fees are claimed before such a request. One pending amount exists per service: a further request adds to it and restarts the delay for all of it. `withdraw_bond(service)` pays the whole pending amount to the operator from the release slot on; earlier it rejects with `UnbondNotReleased`, and with `NoUnbondPending` when nothing is pending.
- The unbond delay is `DEFAULT_UNBOND_DELAY_SLOTS` (7200) until an `Admin` holder calls `set_unbond_delay(slots)` with 1 to 1000000 slots. A change applies to later requests; a pending request keeps its release slot. `unbond_state(service)` returns the pending amount, its release slot and the current delay.
- For each service the bond vault holds its bonded amount plus its pending amount: a bond adds to both, a request moves an amount from bonded to pending, and a withdrawal pays out exactly the pending amount. A bond, fee accrual or payout whose source and destination are the same account rejects with `SelfTransfer`; the ledger would move nothing while the registry recorded the amount.
- The registry accepts an owner as its own vault at registration. That service cannot bond if the owner is the bond vault. It cannot claim fees if the owner is the fee vault, even when another account funded them.
- For each asset in a shared vault, backing requires the sum of all services' allocations. If a vault funds another service, only its unallocated balance is available for that payment. The registry does not enforce this cross-service condition.
