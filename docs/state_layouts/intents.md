# Intents State Layout

The singleton custody and fee accounts are set at initialization and returned by `router_config()`. They are always two different accounts. Per-intent state is keyed by `intent_id`.

Every open intent's input amount was transferred into the custody account when it was opened: an owner equal to the custody account is refused with `SelfTransfer`.

Fields:
- owner, input/output asset, input amount, minimum output, solver fee, deadline slot, nonce
- status, solver, output amount, fill slot

The fill slot is recorded from contract `block_height()` when a solver fills the intent. The recorded solver always differs from custody, including when the entire input went to the fee account.

Status values: `1=open`, `2=filled`, `3=cancelled`.

`intent_state` returns the actual solver fee as its tenth field. The fee rounds down to the input asset’s registered precision, and the solver receives the remaining escrowed input. Fills must deliver a representable quantity of the output asset.
