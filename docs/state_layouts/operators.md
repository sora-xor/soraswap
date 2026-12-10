# Operators State Layout

Operator state is keyed by service label.

Tracked values:
- owner, bond asset, minimum bond, bonded amount
- health bps, last heartbeat slot, accrued fees, jailed flag
- pending unbond amount and its release slot

Registry settings are keyed by name. `unbond_delay_slots` is absent until an admin sets it and reads as the built-in default of 7200 slots.
