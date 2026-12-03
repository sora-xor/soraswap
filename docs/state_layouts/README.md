# State Layouts

These notes capture the tracked state surfaces in the current repo. Perps, options, and cover each document their own first-release custody and accounting state.

Contract maps use `StateMap<K, V>` and read optional values through `get(...).unwrap_or(...)`. Initialization is a runtime lifecycle transition: manually setting an `Initialized` field does not substitute for invoking `hajimari`. Compiler-produced manifests describe the authoritative state schema; every generated artifact must come from the current sources and callee artifacts.

- [`n3x_hub.md`](./n3x_hub.md)
- [`bridge.md`](./bridge.md)
- [`dlmm.md`](./dlmm.md)
- [`batch_amm.md`](./batch_amm.md)
- [`launchpad.md`](./launchpad.md)
- [`referral.md`](./referral.md)
- [`automation.md`](./automation.md)
- [`farms.md`](./farms.md)
- [`perps.md`](./perps.md)
- [`options.md`](./options.md)
- [`cover.md`](./cover.md)
- [`intents.md`](./intents.md)
- [`vaults.md`](./vaults.md)
- [`operators.md`](./operators.md)
- [`margin.md`](./margin.md)
- [`rwa_market.md`](./rwa_market.md)
- [`dlmm_hooks.md`](./dlmm_hooks.md)
- [`conditional_escrow.md`](./conditional_escrow.md)
