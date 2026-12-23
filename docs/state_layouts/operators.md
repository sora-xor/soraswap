# Operators State Layout

Operator state is keyed by service label.

Tracked values:
- owner, bond asset, minimum bond, bonded amount
- health bps, last heartbeat slot, accrued fees, jailed flag
- pending unbond amount and its release slot

Each addition to the pending amount must be transferable at the bond asset's precision. Rejected additions leave the bonded amount, pending amount, release slot and jail status unchanged.

Registry settings are keyed by name. `unbond_delay_slots` is absent until an admin sets it and reads as the built-in default of 7200 slots.
