# Bytecode comparison coverage

See [the C10 results](CODE_C10.md) for the current compiler. The results and counts below refer to the retired instruction format. They cannot establish coverage for the current build. The full bytecode gate still requires the detailed operand and target checks.

## Historical comparison

**All 370 public functions passed the earlier local comparison.** Local verification with `--bytecode` checked 3,658 source obligations and 16,689 bytecode obligations across all 20 contracts. The replay matched all 20 compiled artifacts and all four direct imports byte for byte. No obligation was unsupported, unknown or refuted. The comparison concerns the local sources and compiler. It does not authenticate deployed code, establish that the specifications are complete or prove runtime settlement.

[The call graph](../scripts/check_asset_access.py) identifies 87 public entrypoints that can reach a principal asset write. All 87 passed comparison, including every statically identified public callee. The router methods `route_exact_in_base`, `route_exact_in_quote` and `route_swap` reach the pool swaps. The hook's `native_twamm_tick` also reaches those swaps through the router and depends on the pool quote. Each target has its own local comparison.

| Reachable operation | Public callers | Locally compared | Compared including imports |
| --- | ---: | ---: | ---: |
| Transfer | 86 | 86 | 86 |
| Mint | 4 | 4 | 4 |
| Burn | 3 | 3 | 3 |
| Register asset definition | 1 | 1 | 1 |
| Distinct callers | 87 | 87 | 87 |

The [caller lists](asset_roots.toml) overlap. Seven distinct entrypoints can change supply or register an asset definition. All seven passed comparison including imports. The auction closes influence later settlement and do not transfer principal directly.

[ComparedImages](SoraSwap/ComparedImages.lean) checks the local build behind the comparisons. The verifier retains the buffer it passes to bytecode validation and the linker’s input buffers. With `--include-artifacts` the report contains their full lowercase hex encodings. The driver reads each manifest file before replay and checks it again at the end. It requires the reviewed dependency list, exact import names, byte equality and a separate comparison of every callee.

For a concrete bundle the driver emits separate Lean literals for the build and the reports. The kernel checks their equality and the index of every import. The `closed` theorem gives a unique manifest image at every reachable import, including calls through an intermediary. A missing comparison, extra import, changed metadata byte or substituted child fails the gate. The proof assumes faithful buffer reporting, file reads, hex conversion, source-to-artifact association through the manifest and Lean input generation. It supplies no lock on future files and no evidence of what a chain has deployed.

For each successful public comparison, the [report checker](../scripts/verify_contract_proofs.py) requires the two return implications, rejection identity, result, every scalar and map from the pinned source, and the ordered ledger effects. If the report includes a separate private helper, it requires a full group for that helper before the public group. It also matches exported Lean files against the source and bytecode reports. Each proved source claim needs its numbered theorem. Each proved comparison aspect needs its own first theorem. A private helper has separate numbering. The driver checks the obligation and certificate definitions and names, `Kotodama.check_sound` and the kernel decision tactic. It checks consecutive numbering across theorems and schema uses, including the schema's initial declaration and the number of substituted atoms. A comment cannot stand in for the initial theorem. The [statement digests](contracts.toml) pin the complete ordered formulas, node tables and schema uses for each set of report claims. Changing an atom, substituting another formula or removing the final proof of an aspect changes the digest even when numbering remains consecutive. The compiler and exporter still supply the association between each title, formula and program.

Rebuild `koto` from the corresponding Iroha checkout before running `make verify-lean-bytecode` from the repository root. The runner requests `koto verify --bytecode --include-artifacts --lean` with `--emit-lean` and `--report` for every manifest entry. It reports the gaps and exits unsuccessfully if even one public function remains unverified. Changes to the checker can change these counts.

## Checking raw instructions

[Asset operations in compiled instructions](CODE_FLOW.md) covers 107,645
words in the local build. Lean checks the public directory and every
instruction, verifies a static path for each expected local effect,
and proves that modeled calls respect the source permissions.
The [call target proof](CODE_TARGETS.md) checks the exact static set of
direct imports and the word sources of all 14 call frames. Lean hashes
the complete pool, router and liquidity executor artifacts and matches
their embedded methods to the parent bindings. It also checks the
[host argument order](CODE_TARGETS.md#direct-asset-instructions) for all
42 direct principal sites. The [operand check](CODE_ORIGINS.md)
matches each one to the projected writer and ordinal, checks all 109
static public method and site pairs, and verifies the selection words
before publication. It checks the N3x private save and reload paths,
the margin and perpetuals success paths and both router credit paths against
the earlier debit, call target and return slot. The generated
`classifiedWrites` theorem covers the full write inventory, including
the sale registration and mint and 40 further operands in 21 writes.
The [activation proof](CODE_ORIGINS.md#earlier-inputs-for-21-writes)
uses symbolic private returns, separate frame memory and interpreted
storage reads.
The [executor image check](CODE_SEED.md) generates `seedPrograms` and
`seedTargets`. Lean checks 1,005 words starting at word 1, nine public
methods, two helpers, 14 state fields, ten errors and 35 paths.

The [cover image check](CODE_COVER.md) generates `coverPrograms`.
Lean checks 7,265 words, 29 public entries, eight helpers, 57 state
fields and 45 errors. The payment and view interpreters check 65 and
18 symbolic paths respectively.

The [farm image check](CODE_FARM.md) generates `farmPrograms`.
Lean checks 2,684 instruction words, the signatures of eleven entries
and six helpers, eighteen fields, the error table and the role registry.
The interpreter checks 65 symbolic paths, including rejected calls.

The [margin image check](CODE_MARGIN.md) generates `marginPrograms`.
Lean binds 3,165 words across thirteen entries and ten helpers and
checks 82 symbolic paths. The ordered write proof reads staged state
when recomputing account health.

The [operator image check](CODE_OPERATOR.md) generates `operatorPrograms`.
Lean checks 2,813 words across eleven entries and five helpers and
replays 69 symbolic paths. It evaluates the staged writes against the
pre-call snapshot and relates the result to the committed fields.

The [referral image check](CODE_REFERRAL.md) generates `referralPrograms`.
Lean checks 1,771 instruction words across eight entries and four
helpers. The interpreter replays 42 symbolic paths. The referral
proof relates their ordered reads, writes and packets to the selected
member, parent, authenticated caller and reward precision.

The [intent image check](CODE_INTENT.md) generates `intentPrograms`.
It checks the constructor, three writers, three read methods and
five helper blocks across 2,194 instruction words. The interpreter
checks the ordered trace of 129 symbolic paths. A separate proof
connects the caller, record and ledger definition responses to the
selected trace.

The [escrow image check](CODE_ESCROW.md) generates `escrowPrograms`
and `escrowSetup`. Lean verifies 1,955 public and helper instruction
words plus 34 constructor words, the trigger permission literal, the
ordered storage edits and the surviving ledger payments.

The [bridge image check](CODE_BRIDGE.md) produces `bridgePrograms`.
It verifies the entrypoints, permissions, callable shapes, storage
bindings, error data and 1,661 words used for local settlement and
listing. Lean checks the resulting host traces and ledger packets.

The [RWA image check](CODE_RWA.md) produces `rwaPrograms` and
`rwaViews` for every matching file. The writer and view slices
together cover every word after bootstrap. Lean checks 56 writer
paths and 44 cases of read-only field presence.

The generated [vault check](CODE_VAULT.md) binds all three public
asset methods, the existence and delay helpers and the abort handler
to the same manager image. The `vaultPrograms` theorem includes the
callable shapes, state fields, error table and 1,681 executable words.
Separate kernel proofs cover the 35 modeled execution paths.

The generated [private helper check](CODE_MOVE.md) verifies 1,138
body words and 84 error-handler words. It checks the signatures,
storage selectors, literals and error tables in each matching image.
Each helper has a separate kernel proof to bound memory use. Lean
combines them into `movePrograms` against the complete helper catalog.

The [N3x image proof](CODE_BASKET.md) checks the private quote bodies,
their three exported views, the two account guards and the four
post-configuration callers. Its settlement theorem compares the ordered
ledger operations, state writes and return value with the source model.

The [DLMM router proof](CODE_ROUTER.md) checks ten public bodies and
their private helpers. It resolves the quote and execution-account
calls, checks the two swap directions and links committed payments to
the public history readers and the signed request. The [bin proof](CODE_BIN.md)
checks the inlined price loop and reconstructs multi-bin payments.
The [pool proof](CODE_POOL.md) checks five public bodies, the transfer
helper and the [swap plan](CODE_PLAN.md). It binds all 1,124 planner
words and 483 helper words and relates the resulting heap to the same
bin replay and signed payment under explicit frame assumptions.
The same certificate requires the [fill loop and fee helpers](CODE_FILL.md).
It compares 105 consecutive posting words and 322 helper words in the
pool file, checks their typed paths and literals and binds the payment
continuation to the plan's return registers.

The [queue proof](QUEUE_TRACE.md) gives separate conditions for
recovering the ordered effects from an equality in a Kotodama table.

## Signed requests and observed instances

The [image evidence gate](IMAGE_EVIDENCE.md) also compares the successful method inventory with the source plans, matches writer frames and imported views to instance-specific bindings, and checks the ABI header of each file. Its journal result is conditional on a coherent capture and successful authorization and ledger checks.

## Bridge registry

The [registry replay](BRIDGE_REGISTRY.md) stages additional annotations without
changing executable tokens. The bytecode gate checks 525 source obligations
on this version and the same 999 bytecode obligations for the 27 public
functions of the compiled bridge. The table below counts the production
source and each bytecode comparison once.

## Linked proof sources

The [additional comparison](../scripts/check_linked_bytecode.py) checks that
the five temporary sources used for the [linked asset proofs](ASSET_COVERAGE.md#imported-pool-guarantees)
produce the same bytecode and import the same artifacts as the local build.
Run it after `make verify-lean-bytecode` with the same Iroha checkout.
The local comparison matched all five images and all four imported
artifacts. The 2,339 source obligations include existing claims. The 4,665
bytecode obligations cover 110 of the public functions in the table below
and already count toward the 20-contract total.

The checker also stages the hook with the independent
[TWAMM payment and configuration conditions](TWAMM_ONLINE.md#interleaved-hook-calls).
It checks the direct payment report without any callee guarantees,
then checks the closure again with that report in place of the linked
tick report. Both reports must use the same compiled hook and router.
The linked hook passed 553 source obligations and the independent
payment check passed 419. Each comparison matched the same 1,050
bytecode obligations across the same 21 public functions. These counts
overlap. The 419 source obligations are separate from the linked total.

The check compares the pool once as a root and again as a dependency in each
parallel verification, so it can take substantial time and memory.

```sh
zsh -c 'source scripts/common.sh && ensure_koto_bin && python3 scripts/check_linked_bytecode.py "$SORASWAP_ACTIVE_KOTO_BIN" "$SORASWAP_IROHA_ROOT/formal/lean"'
```

Each node runs as a root with `--queued-ledger`, its dependencies in
order, `--bytecode --include-artifacts` and Lean replay. The checker
requires the linked source statement digest and the original production
bytecode statement digest for each contract. It rejects an unverified
dependency or incomplete public function coverage. Lean checks equality
of the five local images and all four imports using the same
`ComparedImages.closed` theorem as the ordinary build.

The arbitrary queued prefix is a source-level guarantee. Bytecode
comparison still uses its ordinary entry model. Image equality does
not identify the code at a particular deployment or prove host dispatch.

## Interpreting the counts

The table counts source obligations, including private helpers, separately from bytecode obligations. An obligation can require multiple Lean theorems.

| Contract | Source obligations | Bytecode obligations | Fully compared |
| --- | ---: | ---: | ---: |
| [automation.job_queue](../contracts/automation/job_queue.ko) | 3 | 224 | 14/14 |
| [batch_amm.epoch_auction](../contracts/batch_amm/epoch_auction.ko) | 70 | 720 | 13/13 |
| [bridge.sccp_bridge](../contracts/bridge/sccp_bridge.ko) | 52 | 999 | 27/27 |
| [cover.policy_manager](../contracts/cover/policy_manager.ko) | 68 | 1,798 | 29/29 |
| [dlmm.dlmm_pool](../contracts/dlmm/dlmm_pool.ko) | 1,569 | 1,189 | 29/29 |
| [dlmm.dlmm_router](../contracts/dlmm/dlmm_router.ko) | 51 | 399 | 19/19 |
| [dlmm_hooks.hook_manager](../contracts/dlmm_hooks/hook_manager.ko) | 197 | 1,050 | 21/21 |
| [escrow.conditional_escrow](../contracts/escrow/conditional_escrow.ko) | 58 | 135 | 9/9 |
| [farms.farm](../contracts/farms/farm.ko) | 156 | 253 | 11/11 |
| [intents.settlement_router](../contracts/intents/settlement_router.ko) | 28 | 140 | 7/7 |
| [launchpad.liquidity_executor](../contracts/launchpad/liquidity_executor.ko) | 5 | 171 | 9/9 |
| [launchpad.sale_factory](../contracts/launchpad/sale_factory.ko) | 105 | 1,856 | 32/32 |
| [margin.portfolio_margin](../contracts/margin/portfolio_margin.ko) | 40 | 234 | 13/13 |
| [n3x.n3x_hub](../contracts/n3x/n3x_hub.ko) | 79 | 378 | 14/14 |
| [operators.registry](../contracts/operators/registry.ko) | 32 | 209 | 11/11 |
| [options.factory](../contracts/options/factory.ko) | 407 | 2,664 | 37/37 |
| [perps.perps_engine](../contracts/perps/perps_engine.ko) | 674 | 3,394 | 39/39 |
| [referral.registry](../contracts/referral/registry.ko) | 14 | 128 | 8/8 |
| [rwa.market](../contracts/rwa/market.ko) | 20 | 252 | 12/12 |
| [vaults.manager](../contracts/vaults/manager.ko) | 30 | 496 | 16/16 |
| **Total** | **3,658** | **16,689** | **370/370** |

## Pool swaps and auction closes

Each of `swap_exact_in`, `swap_exact_in_base` and `swap_exact_in_quote` passed 41 comparison obligations. [Guarded rows](FILL_BRANCHES.md#keeping-the-fields-for-settlement) retain the ordered reserve and fee updates across branch merges. The [fill buffer](FILL_BUFFER.md), [price cache](SoraSwap/BinCache.lean) and [deferred TWAMM settlement](TWAMM_ONLINE.md) have separate model and host assumptions.

Both `close_epoch` and `native_epoch_auction_close` passed 96 comparison obligations each. The [private call check](PRIVATE_CALLS.md) discharges 48 for `totals_at_tick` and 48 for the caller, including rejection and fault paths. The [auction totals proof](AUCTION_TOTALS.md) checks the indexed scan and midpoint calculation. [Close dispatch](AUCTION_DISPATCH.md) connects both paths with storage and later [settlement](AUCTION.md).

The [compiled swap projections](FILL_POSTING.md) and [producer checks](FILL_PRODUCER.md) separately check the argument flow, fill publication and consumption, fee credit and payments against 1,248 local instruction words. They assume the remaining plan calculations and host interfaces. These results do not count toward full-function coverage.

## What the comparison checks

The local Iroha checker replays large files in groups of complete certificate exports. After 8 MiB of text it starts the next group at a new theorem's opening documentation comment. Each group starts with the same Lean imports and options. `--emit-lean` retains the complete files. [Comparison.Batches](Comparison.lean) proves that grouping preserves the byte sequence, order and multiplicity of the fragments and requires exactly the original list of kernel checks. The soundness theorem recovers each obligation and its valid propositional instantiations. This assumes the exporter supplies independent fragments, accurate boundaries, node mappings and certificates corresponding to the reported obligations. A checker crash, missing report or unsuccessful group fails verification.

The comparison assumes available resources, initialized durable scalars outside construction, fixed read snapshots and the host behavior described in Iroha's `specs/kotodama_verification.md`. It checks queued operations, results and failures. For a supported import it checks the exact callee binding, receiver, typed arguments and ordered effect history, including on a child refusal. Repeated calls after a mutation require an uninterrupted history of calls to one address and code hash. This assumes deterministic authenticated dispatch, including the provisional state and queued effects of preceding children, storage isolation, view rollback and no reentry. The child result and any committed effects are opaque. The comparison does not prove a nested contract's own behavior. Authorization by the host, settlement, asset partitions, fees and delivery of trigger events are separate concerns.

For the hook, `native_twamm_tick` passed all 50 local comparison obligations. The checker tracks each import's binding, receiver, arguments and ordered prefix through the scan, retaining refused calls alongside successful exits. [Import history](LEDGER_JOIN.md#imported-calls-after-a-merge) explains the assumptions needed to distinguish earlier effects. [Online settlement](TWAMM_ONLINE.md) separately models dispatch, admission and rollback.

For the perpetuals engine, Lean accepted all 87 comparison obligations for each of `run_liquidation_pass` and `native_lifecycle_tick`. If a source retry exceeds 4,096 checks after encountering private exits with different ledgers, one fresh execution can join those exits under their original guards. It checks the complete oracle condition, transfer scopes, rejection prefixes, map positions and ordered instruction queue. A longer local search for a common instruction still charges every attempted step against the two-million-instruction bound. The [liquidation pass accounting](LIQUIDATION_PASS.md) has its own source and host assumptions.

For the epoch auction, `settle_order` passed all 48 comparison obligations. After a path overflow the final retry can keep the alternatives of a short-circuit test separate and join nested state reads at a common instruction. A temporary root stack slot written on just one arm stays unreadable after the join until it is overwritten. The verifier retains every check with its bytecode path and compares all outcomes of a possibly shorter source replay. It can process large comparisons in batches. The [Lean comparison lemmas](Comparison.lean) cover grouped premises and the scratch slot model. Extracting instructions, paths and premises from the compiler remains trusted. The close entrypoints use the separate helper check above.

For the sale factory, `native_lifecycle_tick` passed all 58 comparison obligations. A closing sale can delete an index entry during the 64-step scan. On the final retry the verifier can execute both membership cases to the same option tag load. It keeps deletion conditional for the presence bit, stored values and scan position, then follows each continuation under the original test. Failure to meet resumes ordinary splitting. The [RemoveJoin lemmas](Comparison.lean) prove this map update and later reads in Kotodama's finite map semantics under an explicit node layout. The scheduling of paths, actual tag and payload decoding, and correspondence with host scan positions remain trusted.

For the pool quote, `quote_exact_in` passed 41 of 41 obligations. The view retry can retain the guarded length and types of a private list at a branch join. Before the join it checks the existing live fields. Later appends require a capacity bound and the exact sequence of field stores before publishing the count. An attempt to inspect a hidden row through any alias or return the hidden rows publicly stops comparison. [The list model](FILL_BRANCHES.md) explains why this works for the quote. The swap checks additionally follow the values of the consumed rows.

For DLMM, `native_range_governor_tick` passed all 41 comparison obligations. When initial source enumeration exceeds 256 outcomes, the verifier can restart with fresh state and combine complementary returns from private helpers. It keeps separate paths for simple literal choices such as the scan direction. Both paths execute, including their fault checks. The initial retry and each replay under bytecode decisions have a limit of 4,096 source checks. The original outcome, instruction and path limits still apply. The [governor model](SoraSwap/RangeGovernor.lean) separately proves the movement rule and reserve threshold under valid links.

The pool methods `add_position_liquidity`, `seed_bin` and `seed_launchpad_liquidity` each passed all 41 comparison obligations. This also completes static import coverage for launchpad seeding and sale activation. The local Iroha verifier starts another fresh execution if the source still exceeds the outcome limit. It can combine complementary exits from fully unrolled loops and follow the bytecode to the same continuation. The [deposit proofs](DEPOSIT.md) show that conditional selection in the two modeled loops preserves the deposit result. Completing path enumeration alone does not count as bytecode verification.

For perpetuals, `close_position` passed all 87 comparison obligations and `modify_position` passed all 88. The latter includes a separate check of deductions used to simplify arithmetic branches. On the final retry, the verifier records the earlier fact supporting each such deduction. Both the Kotodama kernel and Lean check the resulting implications. An unresolved implication fails comparison. The verifier keeps paths with different durable updates separate when a private helper returns a value. It also replays alternate exits from their original branches, preserving earlier faults. The instruction and path limits still apply.

For cover, `native_lifecycle_tick` passed all 62 comparison obligations. After a bytecode path overflow during the retry with combined private returns, the verifier can try joining both arms at the same instruction inside a frame. It checks frame compatibility, keeps conditional state, and explores deferred exits from the original lookup. The attempts share the same instruction budget. The prover can select matching premises from a path to check a shorter implication. Counterexample search retains the full path.

For repeated propositional comparisons on this pass, the native kernel checks the original implication and its generalized version. Lean checks the latter for arbitrary truth values of its atoms. [Comparison.replay](Comparison.lean) proves when substitution and retaining fewer premises imply the full obligation. The exporter records the original atom IDs for each use. Relating each exported table to the compiler's internal formulas still depends on the exporter. Arithmetic combinations and lemma applications use concrete proofs.

The updated verifier can treat each disjunct of a long guard as a proposition, including a compound expression. It preserves the polarity of each literal and the members of each grouped exclusion. [Clause.correct](Comparison.lean) independently proves a sufficient test on a Kotodama obligation table. A disjunction must be present and every alternative must either give the goal or be excluded by an actual premise. The controls check success and impossibility, then drop one exclusion and change the requested result. The theorem covers the rule. The Rust exporter still checks both certificates and remains responsible for translating the concrete table.

[Read-only private calls](PRIVATE_CALLS.md) covers the composition rule, failure identity, register preservation and the argument and result tables at both auction price lookups.

[ClauseIndex](SoraSwap/ClauseIndex.lean) checks the condition for sharing an index of possible premises across bytecode paths. Each candidate's main fact must be on the current side. Its optional companion must occur on one of the two current paths. With stable formula identifiers and a fixed key order, visits to earlier paths cannot add or reorder eligible candidates. The kernel still has to check each selected implication.

[ScopeCache](SoraSwap/ScopeCache.lean) checks reuse of variable-scope results in the native verifier. The proof models interned expressions as nodes in topological order. Each node records local checks, required variables, new bindings and dependencies. Results computed at the empty scope are reusable there. At a nonempty scope the walk bypasses the cache. The proof covers arbitrary lists of requests and extension by new nodes without changing earlier nodes. A negative control demonstrates the wrong answer if two graphs share results after assigning different expressions to the same ID. The Rust arena owns its cache and the conformance tests compare cached and fresh results. The numbering of the expression graph and extraction of each local check remain assumptions.

[LedgerJoin](LEDGER_JOIN.md) proves that a continuation observes the selected symbolic queue and maps after a guarded merge. The path and commit proofs require their own common prefixes and conditionally retain each suffix. The theorem assumes aligned nodes, opposite branch conditions and compatible map layouts. It leaves instruction execution, retained failure paths and the connection between Rust and the Lean node table to separate checks.

For maps, the comparison covers final key membership, stored values, observed scans and the symbolic scan positions at return. The position model tracks keys written or deleted in order, even when the call never reads a page. The correspondence of that model to host paging and block boundaries remains an assumption.

[GrantComparison](SoraSwap/GrantComparison.lean) addresses the host admission step separately. For equal input ledgers, ordered queues, call boundaries, roots and signing tags, it gives the condition under which two host policies yield the same batch outcomes, ledger and signed journal. The [proof guide](README.md) describes the reachability and authorization assumptions.

The native bridge binding for single settlement against the SoraSwap vault remains open. The local bridge result does not establish that binding. The [proof guide](README.md) describes the mathematical models and the separate security checks.
