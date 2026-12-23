# Smart Contract Production Audit

Date: 2026-10-24

Scope:
- `contracts/**/*.ko`
- Local compile/test/deploy entrypoint scripts relevant to contract state bootstrap
- Interface and state-layout documentation for changed surfaces

## Executive Summary

The audit did not leave any known Critical or High smart-contract findings open in the local source tree. The main production-readiness gaps found during review were owner/admin paths that could write invalid risk state, options oracle paths that documented stale-slot rejection without enforcing it everywhere, and governed bridge route provenance that could be rewritten by a later proof-authority activation.

Those findings are fixed in source, covered by Kotodama regressions, and reflected in bootstrap/docs. The first-release manifest contains the current 20-contract Kotodama surface. Current local acceptance and retained diagnostic evidence are recorded below.

Current Taira release evidence is blocked before any fresh signed release claim:
- SoraSwap pins Taira to chain `fc56984b-2be7-431d-840e-21514d1883f0`, NetworkId `hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94`, and account-chain discriminant `369`.
- The retained `deployments/testnet/preflight.latest.json` from `20261212T160511Z` is blocked. The observed NetworkId differed from the required value, so no current chain fingerprint was established. The retained chain snapshot targets retired chain `809574f5-fee7-5e69-bfcf-52451e42d50f`, block-1 `2d6b6dacb68b2aca1d0d8e7c9c548da480e061183c7531b3030f0ce6ae519117`; it cannot satisfy the first-release gate or prove current runtime capability.
- At Iroha `0bf8f8a458`, native SCCP releases XOR from its own escrow. The signed bridge gate also requires a governed binding that settles each message exactly once across that escrow and the SoraSwap vault.
- A new chain snapshot and complete evidence sequence must be generated after the upgraded runtime is live. There is no compatibility or replay-success path that can promote the retained artifacts.
- Public preflight now defaults `SORASWAP_SKIP_IROHA_CLI_BUILD=1` when unset, so status checks reuse an existing `iroha` CLI and do not start a sibling `cargo build` unless an operator explicitly sets `SORASWAP_SKIP_IROHA_CLI_BUILD=0`.
- Release phase 12 is fail-closed across the documentation update boundary. Full Taira/production runners require signed SoraSwap RC and exact-candidate pins before any mutation, revalidate them around every phase, and require every fixed phase artifact to replace its pre-phase identity, hash, bytes, and `generated_at`. Atomic mode-`0600` receipts bind the fixed 11-phase mapping to one chain and one deploy/contracts snapshot. The pending checkpoint binds the signed RC/tree, HEAD source identity/type/mode and non-status bytes, staged/worktree status-doc equality, absence of non-ignored untracked source, evidence/timestamps, RWA mode, receipts, and candidate bundle/archive hashes. Resume runs all three Git whitespace checks plus strict nonmutating gates and guarded checkpoint deletion; production also revalidates Taira. Either environment's pending state is a global release lock. Same-user hashes detect corruption and drift but are not an authorization boundary against deliberate rewriting by that user.
- Production closeout now adds a signed external authorization boundary before phase 1 and a real 30-minute observation inside phase 12. The RC-bound trust policy requires distinct SSH Ed25519 keys and independent security/operations signatures; the runtime approval binds chain, RC/source, Iroha/bundle/binary/archive hashes, five distinct authorities, operational controls, monitoring watch sets, fee minimum, and trader API identity, and is reverified around every phase. The observer uses fd-bound nofollow reads, mode/single-link checks, same-origin authenticated Torii status/CID reads, an independent signed-policy monitoring origin, the approved BLS signer set, matching committed block hashes and applied heights, 61 samples, advancing finality, zero transaction queues and API failures, oracle/balance/readonly/CID checks, and a fail-closed external all-derivatives pause boundary without claiming that the pause occurred. Focused adversarial coverage is `make test-production-cutover`.
- This does not make production ready by itself. The real tracked `config/production/cutover-trust-policy.json`, its trusted public keys, the mode-`0600` signed runtime approval, real production client config and non-Taira chain snapshot, distinct admin/treasury/bridge inputs, approved fee minimum, independent monitoring endpoint/watch hashes, and live production evidence are external inputs and are currently absent. They must not be synthesized from examples.

Current retained local evidence:
- The full isolated run on Iroha `0bf8f8a458` completed all six deployment phases for 20 contracts. The chain, deploy, contracts and full smoke reports share genesis block `3bbd860a3ea430f12eb1b2d14e7a64c22f5d2318cef92202d77ed3ef718aabff`.
- Current primitive telemetry at `artifacts/telemetry/defi_2026_primitives_latest.json` has `generated_at: "2026-12-12T04:45:39.755Z"`.

Do not declare production cutover complete until the production target has matching production evidence and external operational signoff. The retained Taira deploy/smoke evidence is not production-chain evidence, and Taira finality/write health must stay stable through a fresh ready preflight and signed smoke before any new Taira or production release claim.

## Fixed Findings

### H-001: Options stored-oracle settlement required stale-slot bounds

Impact: An old stored mark could remain exercisable within monotonic-slot constraints if no fresher value had yet been recorded for the series or shout position.

Status: Fixed.

Changes:
- Added `OptFactoryOracleStaleSlots` to the sole first-release options contract.
- Made `stale_slots` an explicit factory initialization input.
- Added owner-only `configure_oracle_stale_slots(...)` and `oracle_stale_slots()` views.
- Enforced `block_height() - oracle_slot <= oracle_stale_slots` when publishing and consuming the factory-owned typed oracle state.
- Added `SORASWAP_OPTIONS_ORACLE_STALE_SLOTS` bootstrap reconciliation.

### H-002: Perps `update_market` bypassed registration-grade risk validation

Impact: The owner could update an existing market into invalid or impossible risk state, including bad active flags, negative operational limits, invalid utilisation clamps, or out-of-bounds fee/margin values.

Status: Fixed.

Changes:
- Added shared market-risk parameter validation.
- Reused it for both `register_market(...)` and `update_market(...)`.
- Added regression coverage for accepted valid updates and rejected invalid replacements.

### M-001: Governed bridge route provenance was mutable after activation

Impact: A proof authority could re-activate an already governed route with the same route fields but a different governance message, rewriting the provenance used by release evidence.

Status: Fixed.

Changes:
- Repeated governed activation remains idempotent only for the original `message_id`.
- A different `message_id` on an already governed route now rejects with `route governance mismatch`.
- Added regression coverage for governed route provenance immutability.

### M-002: Options admin setters accepted impossible guard/template state

Impact: Owner-only options setters could configure invalid active flags or BPS thresholds above `10_000`, making later user-facing behavior difficult to reason about.

Status: Fixed.

Changes:
- `configure_utilisation_guard(...)` now caps activate, deactivate, and pause thresholds to `10_000`.
- `sync_series(...)` now rejects negative expiry slots.
- Added regression coverage for invalid options admin values.

### T-001: Kotodama `expect_reject_as` test harness used stale return arity

Impact: Rejection tests against no-return entrypoints could fail with a test-host arity error instead of observing the intended contract rejection, weakening regression reliability.

Status: Fixed in the neighboring `../iroha` toolchain.

Change:
- `koto test` now ignores stale return-arity registers for `expect_reject_as` calls because rejected calls never consume return values.

### T-002: Local deploy/smoke gates did not cleanly support foundation-only release evidence

Impact: The local foundation deployability check could be blocked by later-module contracts, missing explicit unit permissions, or stale temporary scoped manifests even when the N3X/DLMM foundation was deployable.

Status: Fixed.

Changes:
- Added `SORASWAP_DEPLOY_SCOPE=foundation` handling for the local deploy wrapper.
- Foundation deploys build the canonical manifest dependency graph and deploy its six-contract foundation closure without introducing a second manifest.
- Scoped local foundation smoke trigger expectations to `soraswap_epoch_auction_close`, `soraswap_range_governor_tick`, and `soraswap_escrow_settle`.
- Bootstrap grants exact `CanUseContractPermission` instance roles to the local authority, nested callers, and callback subjects, plus native asset/trigger permissions scoped to their owned resources.
- Switched epoch native-close proof to verify the active-trigger index after close.
- Made the normal per-contract deploy selector compute an explicit six-contract foundation dependency closure: `n3x.n3x_hub`, DLMM pool/router, epoch auction, liquidity executor, and conditional escrow. No temporary alternate manifest is used.

### T-003: `make dev-test` fell through to runtime CLI config loading

Impact: The manifest-declared Kotodama regression suite could be blocked by unrelated Iroha CLI client-config loading before `koto test` ran, weakening the local production gate.

Status: Fixed.

Changes:
- Added explicit `test` handling in `scripts/dev_iroha.sh` that reads manifest `[[tests]]` entries and runs each file through `koto test`, after dependency-ordered native builds.
- Added public helper smoke coverage with a fake current compiler command to ensure the wrapper test path does not require runtime CLI config.

### T-004: Manifest tooling allowed stale generated contract outputs

Impact: A removed or renamed contract could leave ignored `.to` or manifest outputs under `artifacts/compiled/`, and a manifest typo could reach Kotodama tooling with a less actionable missing-file failure. That weakened local release evidence because generated artifacts and generated interface docs could drift from `iroha.contracts.toml`.

Status: Fixed.

Changes:
- `scripts/dev_iroha.sh check` and `build` now reject missing contract sources before invoking Kotodama tooling.
- `scripts/dev_iroha.sh build` emits native `.to` and `.manifest.json` outputs under `artifacts/compiled/`, verifies that set exactly matches manifest-declared contracts, and fails on missing or stale generated outputs.
- `scripts/dev_iroha.sh test` now rejects missing manifest test paths before invoking `koto test`.
- `tests/public_env_helper_smoke.sh` now compares `docs/interface_specs/generated.md` headings and interface paths against the manifest and covers missing-source, missing-test-path, and stale compiled-artifact fixtures.

## Contract Defects Fixed On December 22, 2026

A review of the contract sources found the defects below. All are fixed in source. No local or live network was used, and the fixes change the bytecode, so every retained deploy and smoke report describes an earlier build. A new isolated local run and the complete current-chain Taira evidence sequence are still required.

The regression files are under `tests/kotodama/` and end in `_regressions.test.ko`.

| Contract | Defect and impact | Fix | Regression file |
| --- | --- | --- | --- |
| `batch_amm/epoch_auction` | One call evaluated the whole price grid. About five orders on the default bootstrap grid used up the 1 MiB call memory, so the epoch could never close and every escrow stayed locked. | A call evaluates one price, or two for an epoch with at most 32 rows, and stores its place. The call after the last price closes the epoch. The bootstrap grid of 21 prices needs 12 calls with up to 32 rows, the largest grid and book 65. | `epoch_auction_close_memory`, `epoch_auction_native_close` |
| `perps/perps_engine` | The tick charged a whole funding interval to whoever was open at that moment. A position held within one block could collect an interval's funding, and one closed just before the tick paid none. | Funding accrues for the slots passed, before every size change and in every keeper pass, at most one interval at a time. | `perps_funding_accrual` |
| `perps/perps_engine` | The tick skipped paused markets, so their unhealthy positions were not liquidated automatically. | The tick scans paused markets. Their funding stays stopped. | `perps_paused_liquidation` |
| `cover/policy_manager` | A heartbeat with a backlog above the cap was rejected, so the stored value stayed within the cap and new policies were still sold. | The backlog is recorded and new policies are refused while it is above the cap. | `cover_backlog` |
| `cover/policy_manager`, `dlmm_hooks/hook_manager`, `launchpad/sale_factory` | A batch of up to 64 items per tick was accepted but could exhaust the call memory. The failed tick was reverted, so it made no progress. | The limit is 16 items per tick. | `cover_tick_limit`, `dlmm_hooks_tick_limit`, `launchpad_tick_limit` |
| `launchpad/sale_factory` | Withdrawal-only mode still accepted inventory deposits and still released buyer payments to the pool and the treasury through seeding. | Both deposit calls and seeding are refused in that mode. | `launchpad_withdrawal_only` |
| `n3x/n3x_hub` | n3x issued outside the hub could be redeemed for the collateral of the hub's depositors. | Initialization and deposits fail with `UnbackedSupply` while n3x issued elsewhere exists. Bootstrap buys the operator's n3x from the hub instead of minting it. | `n3x_issuance` |
| `vaults/manager` | Share tokens the vault did not mint could be redeemed for its depositors' assets. | Deposits fail with `UnbackedShareSupply` while such tokens exist. | `vaults_issuance` |
| `rwa/market` | A lower NAV report ordered before a redemption request reduced the payout without the holder's consent. | `request_redemption` takes `min_payout` and fails with `PayoutBelowMinimum` below it. | `rwa_payout_bound` |
| `dlmm/dlmm_pool` | A provider could shrink a bin to a few share ticks, and a later deposit lost value to rounding. Other providers could also fill all 64 index slots and block the launchpad seed. | A position holds no shares or at least 10^-12. The last index slot is reserved for the launchpad's bin. | `dlmm_share_floor` |
| `automation/job_queue` | The retry count of a recurring job was never reset, so the retries of all its runs together used up the limit. | Completing a run resets the count. | `automation_retry` |

The smoke scripts, bootstrap and release checks follow the new behavior. The epoch close proof waits for one block at a time and fails if the epoch is still open after 65. It records the number of blocks as `close_rounds`.

By calculation, not measured on a network, one routed TWAMM order costs about 10.5 million gas in nested-call charges out of a block budget of 50 million. More than four orders per tick may therefore fall back to one-at-a-time recovery.

## Verification

The current toolchain uses the C10 profile on Iroha `optimizations` at `b1d5527b8b`. The earlier runs targeted `750768e1cc`, which includes the global transfer fixtures and swap rollups from `fb7cf97379`. The first December 12 runs used a development node reporting `4dd4e22762` with local Torii edits. The later full run used a node reporting `a53eccf28b`. The full `*.latest.json` reports still refer to `0bf8f8a458` with the host change later merged in `3a2071c098`. Each receipt applies only to its own build and chain.

- `iroha.contracts.toml` is the sole contract manifest and exactly covers 20 current contract sources and 49 Kotodama test files in universal dataspace.
- On December 13, 2026, the Kotodama toolchain at `750768e1cc398b96444583e7709fbb56f1fa2680` passed 144 native tests. All 370 contract tests in 35 suites passed independently on both offline profiles, using discriminant `753` locally and `369` for Taira. Both builds matched the interface documentation and reproduced all 20 bytecode files, code hashes and ABI hashes from `0326eeb006` and `0915a415a8`. Lint reported eight `K5012` warnings for decimal divisions with fixed powers of ten as divisors.
- The December 13 foundation run used the `750768e1cc` compiler, the `0915a415a8` node and CLI, and the native helper that returns both NetworkId and transaction hash. All six deployed contracts matched both offline builds. The report `deployments/local/smoke.20261212T153024Z.json` records seven distinct transaction hashes and 14 view results. The reports share block 1 `5739e4d1f45580bdce100298371134a6dccf729083e228ca12edd6b8e6ae32d5`. The range governor trigger was restored and the generated stop script stopped all four audited peers. All 14 native deployment-helper tests passed. A clean copy of the updated SoraSwap sources passed all 591 Python tests, including the Lean comparisons for request signing, native authorization, asset access and response tokens.
- On December 12, 2026, a fresh `make test-local-isolated` run used the `0915a415a8` compiler and an `a53eccf28b` development node. The six phases deployed 20 contracts with matching code and ABI hashes. The timestamped local report `deployments/local/smoke.20261212T144233Z.json` records 99 distinct transaction hashes, 79 view results and seven expected contract rejections with separate transaction hashes. All nine expected triggers were registered after the three paused triggers were restored. The chain, deploy, contract and smoke reports share block 1 `39b9a733a66cda8df805cb458310b83975b3c7abd7b12429667bb937d51aa973`. The generated stop script stopped all four audited peers. The retained full reports were unchanged.
- On December 12, 2026, `make test-local-foundation-isolated` deployed six contracts using the node reporting `4dd4e22762`. The smoke run recorded seven distinct committed transaction hashes and 13 view results. The chain, deploy, contracts and smoke reports agree on block 1 `76fb55fb196c0f68d89f98d82d5686e0709c2c35688fd44f27f47fe952334cc1`. The generated stop script stopped the four audited peers. The retained full reports were unchanged.
- The December 12 checks passed 532 Python tests with native Kagami enabled, 41 Chrome tests, 96 simulation tests and 13 native deployment-helper tests. A read-only local Torii batch reproduced `OutOfGas` for `quote_direct` at 1,500,000 gas. Both 7,500,000 and 50,000,000 gas returned 1,495 for a 1,500 input on the seeded pool.
- On December 12, 2026, `make test-local-isolated` completed all six phases for 20 contracts on a separate four-peer network at `4dd4e22762`. All 20 receipt code and ABI hashes matched the tested artifacts. The local treasury signed its own balance grants. Smoke recorded 96 distinct transaction hashes, 60 view results, seven expected rejections and all nine expected triggers. The generated stop script stopped all four audited peers. The timestamped local reports share genesis block `72c627c98b8b31c66716f4ab93ee9106c2609392690fe7200ac166919e582019`. These development results do not satisfy the signed public release gates.
- Iroha `optimizations` at `0bf8f8a45884f3a0e1c4380cb2bd7e949c851641` passed lint, native compilation and ABI v1 interface generation for all 20 contracts. The 18 Kotodama suites passed 104 tests, including asset-scale rounding for rewards, intent solver fees and LP withdrawals. All 20 bytecode files and all 20 manifests match the prior build byte for byte. All 20 native fingerprint records changed with the compiler executable. The build also produced 40 budget and source-map sidecars.
- All 316 Python tests passed with native Kagami enabled, including local oracle custody and lossless redaction of exact decimal evidence. All 23 browser tests passed across the console, trader and soak suites. The TypeScript simulations passed 39 tests, including conservation of both assets when rounded auction fills settle out of order. The shell, Python, JavaScript, documentation, migration register and generated-evidence checks passed.
- The rebuilt node reports `2.0.0-rc.2.0` and source revision `0bf8f8a45884f3a0e1c4380cb2bd7e949c851641`. The CLI, account literal helper and Kagami built on the same checkout. The CLI includes both governance fixes upstream. The local operator grants committed in a single transaction for each scope, with 17 instructions at block 36 on the foundation network and 60 at block 94 on the full network. All eight Rust deployment-helper tests passed at the new revision. The host change merged in `3a2071c098` resolves the balance scope of an asset registered in the same transaction as its first transfer. All eight native host tests passed on the patched `0bf8f8a458` checkout for scoped transfers, including registration and transfer in one transaction, explicit dataspace selection, and gas charging. Public qualification requires a clean, signed Iroha candidate containing the CLI and host changes.
- The complete standalone public environment helper suite passes, including isolated E2E safety, current CLI/config fixtures, release-phase guards, environment isolation, preflight, and RWA evidence checks. Shell syntax and focused first-release release-phase guards also pass for typed options oracle separation, current cover trigger evidence, and the perps-owned collateral pool.
- Production observation guards require an explicit boolean `test_only: false`; missing or malformed flags fail. Native deployment authorization metadata is accepted without permitting credential fields, and standalone diagnostics redact paths and credentials. Round-trip regressions require sanitized diagnostic strings to pass the guard while rejecting real secrets, malformed markers, and attached secret text. Focused regression tests cover these release-gate fixes. Preflight reads the native MCP catalog through stateless protocol `2026-07-28` and verifies the version and tool descriptors on each page.
- Current primitive telemetry is retained at `artifacts/telemetry/defi_2026_primitives_latest.json` with `generated_at: "2026-12-12T04:45:39.755Z"`.
- The full smoke report records 93 distinct transaction hashes, 59 view readbacks and five expected rejection cases. The atomic token launch issued 150 units, with 125 held by the factory and 25 in the surplus account. The harness stopped all four audited peers and released their port reservations.
- Taira preflight remains blocked. Current-chain signed release evidence is still missing.

## Production Readiness Notes

- Local source is hardened for the audited findings, but public production readiness depends on the deployment evidence for the exact target chain and contract addresses.
- Keep the oracle freshness setting explicit in bootstrap evidence. The default is `4`; override with `SORASWAP_OPTIONS_ORACLE_STALE_SLOTS` only when the oracle cadence and chain finality assumptions justify it.
- Treat any future ABI v1 limitation in `call_contract(...)` or test-host behavior as a tooling blocker and patch the narrowest `../iroha` layer, as done for `expect_reject_as`.

## Retained evidence inventory after compiler migration

The 2026-10-24 compiler/API migration regenerated local bytecode, native manifests, and interface documentation. The files below are retained diagnostics, not evidence of deployment of that new bytecode. Public records from retired chain `809574f5-fee7-5e69-bfcf-52451e42d50f` cannot satisfy the current Taira release gate. A fresh authorized sequence against chain `fc56984b-2be7-431d-840e-21514d1883f0` remains required.

| Retained file | `generated_at` |
| --- | --- |
| `deployments/local/chain.latest.json` | `20261203T063637Z` |
| `deployments/local/contracts.latest.json` | `20261203T064558Z` |
| `deployments/local/deploy.latest.json` | `20261203T063100Z` |
| `deployments/local/smoke.latest.json` | `20261203T065553Z` |
| `deployments/local/trigger_completion_probe.latest.json` | `20260527T051408Z` |
| `deployments/testnet/chain.latest.json` | `20260602T135319Z` |
| `deployments/testnet/contracts.latest.json` | `20260601T072906Z` |
| `deployments/testnet/deploy.latest.json` | `20260601T052824Z` |
| `deployments/testnet/nested_call_probe.latest.json` | `20260601T051817Z` |
| `deployments/testnet/smoke.latest.json` | `20260602T135416Z` |
| `artifacts/telemetry/defi_2026_primitives_latest.json` | `2026-12-12T04:45:39.755Z` |
