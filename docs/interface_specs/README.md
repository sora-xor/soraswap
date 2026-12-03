# Interface Specs

These notes describe the current public entrypoint surface of the SoraSwap contracts. Perps, options, and cover are self-contained first-release contracts with independent custody/accounting and distinct typed-oracle authorization.

Public methods use explicit current Kotodama authorization: `permission Admin;`, `permission AssetOps;`, or `permission Entry;` declares an instance-scoped role, and `authorize(Role)` requires it. Read-only views explicitly use `authorize(anyone)`. Deployment grants lifecycle access to `hajimari` separately, and the deployed contract subject needs its own exact ledger-effect permissions. A caller's role never supplies the subject's transfer or mint authority.

Nested calls import the rebuilt callee `.to` artifact and call a typed method on `Alias::at(address: ...)`. The runtime checks the callee's active code hash against that imported artifact. Build dependency order is pool → router and liquidity executor → hook manager and sale factory, with the factory importing the executor and the hook manager importing the router. All nested effects commit or roll back with the root transaction.

Deployment aliases use the current SNS domain policy. The epoch auction binds under `batch-amm.universal`, and the hook manager under `dlmm-hooks.universal`. Native deployment requires `CanManageAccountAlias` for the exact alias or its parent domain. Bootstrap obtains an owned domain through the native alias setup planner before granting its domain scope; production operators must arrive with their grants provisioned.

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

Bootstrap provisions native `CanTransferAsset` permissions for configured deposit and reward source buckets, and exact mint/burn permissions for the configured user where required. The configured assets use global balances, so contract transfers omit a data-space bucket. Universal execution does not turn a global balance into a data-space-scoped balance. Contract-to-contract input delegation is issued by the source contract itself through its owner-guarded, target-pinned delegation method. Production provisioning receipts contain each subject's exact `required_permissions` array and verify all entries after initialization and delegation complete; self-custody requires no synthetic permission marker.

Rounded financial calculations use explicit scale-28 `mul_div_round`/`div_round` for quantity products and ratios. Outputs, fee credits and shares round down; inventory backing and required reserve-exhaustion inputs round up. Ordinary arithmetic retains the current compiler's exact decimal semantics.

Manifest callbacks execute as the owning contract subject. Bootstrap grants that subject the callback's exact instance role before enabling schedules and records the grant in provisioning evidence. Pool, perps, and hook-manager initialization delegates only `CanModifyTriggerMetadata` for its own periodic trigger to the initializing owner so local smoke can pause and restore it; escrow initialization delegates only `CanExecuteTrigger` for its settlement trigger. The native executor permits these exact owned-trigger tokens and owned-source `CanTransferAsset` tokens only from an active, bound contract subject. Foreign sources, foreign triggers, malformed tokens, role mutations, and definition-wide transfer grants remain forbidden.
