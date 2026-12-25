# What the asset proofs cover

The [instruction proof](CODE_FLOW.md) checks the static operation inventory in both directions against the compiled files. The [nested call proof](CODE_TARGETS.md) derives the direct import edges from checked bindings and child interfaces. With dispatch following those bindings, Lean derives the public root's permission for each modeled write.

The [local C10 comparison](CODE_C10.md#compiler-comparison) covered all 370 public functions, including the 87 that can reach a principal write through local or imported calls. The [access proof](SoraSwap/AssetAccess.lean) checks the permitted operations on each path. An entrypoint can have several operation kinds and still count once.

**All 87 asset entrypoints have their own checked postconditions.** Their 1,794 source obligations include 1,299 postcondition obligations. The [argument delivery theorem](CODE_TARGETS.md#direct-asset-instructions) checks each direct write's host argument order and final registers, assuming successful publication. The [selection proof](CODE_ORIGINS.md) locates the incoming values and separates host reads, private argument loads, authority aliases and earlier computations. The bundle has 42 direct writes in 28 functions with 234 obligations. Those functions overlap with the public calls. The writes comprise 34 transfers, four mints, three burns and one registration.

The [manifest publication proof](PRIVACY.md#manifest-signing-and-fee-limits)
checks a separate fee-bearing transaction when the SoraFS publisher uses
a journal signer's exported key. It binds the validated maximum of each
fee component to the signed payload. The [transaction fee proofs](TRANSACTION_FEES.md)
bound successful gas and Nexus charges per asset and account for the
separate storage transfer. They require a faithful execution trace. The
publisher still has no independent cap on the recommended limits.
The [publisher reservation proof](PUBLISHER_CLEANUP.md#connection-to-asset-operations)
also applies when cleanup fails after the request was sent. It requires
evidence of the signed payload, pricing, payer and successful reservation.

The [rejection proof](REJECTION_FEES.md) starts after business rollback
and any separate governance penalties. Each charged rejection can move
pipeline gas and burn the receipted Nexus amount. The trace excludes
storage payments. For consecutive rejected inputs with no other ledger
changes, each user’s loss is bounded by that user’s applicable limits,
and the supply decrease equals the sum of the retained burns.

For a [sponsored fee](SPONSOR_FEES.md), Lean reconciles the program’s
vault debit with the transfer and burn on the shared custody account.
The history proof tracks every affected block, program epoch and user
epoch counter. It requires consistent asset and custody mappings and
an opening balance covering all the listed vaults and separate reserves.
The [vault history](SPONSOR_VAULTS.md) combines global-asset deposits
and withdrawals with those fee postings. It proves the exact surplus
condition when a deposit source coincides with the custody slot.
The [queue proofs](FEE_QUEUE.md) cover competing account and program
holds, failed insertion and retirement. They compare the live holds
with the remaining balances after matched fee batches.
The [combined bound](FEE_QUEUE.md#combined-custody) counts direct
holds and the whole vault claim when the same slot backs both.
It covers every prefix of a mixed publication. Its extra admission
check runs offline.
The [publication proof](QUEUE_PUBLICATION.md#cleanup-and-payment)
accounts for pending removals that overlap a journal sweep. It also
excludes repeat charges for an ID across verified queue batches while
its committed membership persists and subsequent views are compatible.

The [liquidity executor proof](CODE_SEED.md) matches the staged pair
and the nested pool deposits to each signed journal batch. It accounts
for inventory and treasury movements in the enclosing sale and proves
exact cumulative volumes and position growth.

The [cover proof](CODE_COVER.md) accounts for every committed transfer,
the live policy index and the final state across purchases, withdrawals,
reserve funding and both claim paths. The mixed history proof uses
modeled oracle reports and expiry steps between compiled payments.

The [farm proof](CODE_FARM.md) connects the four transfer routes,
slot synchronization and position accounting to the compiled image.
Lean proves supply preservation, wallet reconciliation and conditional
reserve coverage, including when rewards and stake use the same asset.

The [portfolio margin proof](CODE_MARGIN.md) covers deposits,
withdrawals and liquidation through a single payment site. Lean
reconciles all wallet balances and supply across interleaved markets.
Vault backing also depends on the reserves held for other obligations.

The [operator registry proof](CODE_OPERATOR.md) checks four payment
routes and seven other methods. Lean reconciles the stored service
fields with the payment journal and proves the reserve condition for
external batches interleaved with operator calls.

The [referral registry proof](CODE_REFERRAL.md) covers the two binding
methods, accrual, claims, deployment and three public views. Lean checks
the treasury balance against opening funds plus outstanding rewards.
The signed replay covers accruals and claims between binding changes.
The [shared treasury proof](CODE_REFERRAL.md#shared-treasury) sums
liabilities across registries and gives the exact budget for external
debits.

The [intent router proof](CODE_INTENT.md) checks all three asset
methods, the constructor and the public views against the compiled
image. A fill can propose delivery, solver proceeds and a treasury
payment. The admission proof covers rollback even after a successful
prefix. The maker can recover the deposit without a scale query.

The [escrow image proof](CODE_ESCROW.md) checks initialization and
74 public execution paths. It covers all five asset methods and
relates each approved transfer to a signed request, a committed
offer and a ledger entry. The trigger additionally requires an
authenticated event.

The [bridge image proof](CODE_BRIDGE.md) checks all three local asset
methods, including mint and burn, across 91 paths. It links signed
payments to persistent records and separates a local vault retirement
from a second payment for a native burn.

The [RWA market proof](CODE_RWA.md) checks all four transfer
sites, both settlement legs and the public views. It sums outstanding
reservations across markets sharing a custody account and share asset,
under the stated restrictions on spending from custody.

The [vault image proof](CODE_VAULT.md) covers two direct transfers,
one mint and one burn. The three entrypoints reproduce the ledger
queue and indexed state transition, including rollback. The shared
directory proof keeps a paid request closed across vaults.

The [private helper proof](CODE_MOVE.md) covers 15 of the 34 transfer
sites from helper entry through return or abort. Lean checks the guards,
selected asset, converted quantity and exact transfer packet. It proves
batch admission, conservation, scale alignment and rollback under the
modeled host. The same payment can be checked against an approved
journal row and the [staged storage snapshot](CODE_MOVE.md#storage-behind-a-payment).
Callers still determine when to invoke these helpers and which arguments
to supply.

The [DLMM planner proof](CODE_PLAN.md) checks the planner body and
its ten helper blocks against the pool file. It relates the forward
walk and physical writes to the returned amount, payout and list.
The [DLMM fill proof](CODE_FILL.md) connects each posted reserve pair
and fee call to the published rows and the ordered transfers in a
successful signed swap. It also proves rollback for a refused fee or
ledger operation under atomic settlement.

The [N3x settlement proof](CODE_BASKET.md) checks the full ordered ledger and storage effects of deposits, redemptions, fee claims and tolerance changes under the modeled host semantics.

The [compiled journal proof](CODE_ORIGINS.md#signed-operations-and-receipts) locates the source writer and physical site for each reviewed committed operation and connects its ledger fields to the signed request and batch prediction. Execution of the selected instructions on the live chain remains an assumption.

[The scale proof](SoraSwap/ScaleHistory.lean) covers principal amounts, balances and supplies at every successful step of a modeled call. [Native replay](#native-principal-replay) connects committed operations to Iroha's Lean ledger. Fees and contract-internal arithmetic require separate checks.

A source obligation checks a particular claim in the contract. Comparison checks the correspondence between the source and compiled function under the verifier's assumptions. Neither count measures how much of the intended financial behavior is specified. The last column gives examples of what the additional Lean models establish and where they depend on external inputs.

The [image and journal proof](IMAGE_EVIDENCE.md) relates every compared public method to the files and import slots of a supplied observation. Each successful nonempty invocation in an accepted history gets a signed receipt for the same entry and ordered operations. An address snapshot alone cannot establish which invocations were admitted. [Position matching](IMAGE_EVIDENCE.md#how-a-receipt-reaches-the-native-ledger) proves that each committed operation and each relevant physical event have exactly one counterpart. The proof preserves order and uses the same authorization and intermediate states.

[The C10 journal proof](WRITER_RECEIPTS.md#one-position-through-native-settlement)
applies uniformly to the principal operations of an accepted publication.
It uses the generated compiled inventory and repeated occurrences keep
their own positions. A [separate proof](C10PrincipalRollback.lean) locates
the attempted operation on a native handler rejection. Neither result
establishes that each public function has a reachable accepting run, or
that each business rule has been specified correctly.

## Coverage by contract

“Asset calls” counts public names in [asset_roots.toml](asset_roots.toml). “Postconditions” counts proved `ensures` obligations on these names in the compiler reports, including separate return paths. “Writes” counts ledger operations in that contract. “All claims” includes every source obligation in [contracts.toml](contracts.toml), including helpers, loop invariants and assertions.

| Contract | Asset calls | Postconditions | Writes | All claims | Selected guarantee and assumptions |
|---|---:|---:|---:|---:|---|
| [automation.job_queue](../contracts/automation/job_queue.ko) | 0 | 0 | 0 | 3 | The enqueue [postconditions](../contracts/automation/job_queue.ko) cover initial status, ownership and supply. Eventual job execution is outside the proof. |
| [batch_amm.epoch_auction](../contracts/batch_amm/epoch_auction.ko) | 3 | 57 | 1 | 142 | [Auction settlement](AUCTION_ARCHIVES.md) covers outstanding payments across closed books and prevents paying twice. It relies on correct archived reads, a distinct asset pair and stable scales. |
| [bridge.sccp_bridge](../contracts/bridge/sccp_bridge.ko) | 3 | 18 | 3 | 52 | [Compiled settlement](CODE_BRIDGE.md) and [bridge custody](SoraSwap/BridgeCustody.lean) cover shared reserves. [Settlement](SoraSwap/Settlement.lean) tracks lock, release, burn, mint and unique messages under trusted routing and proof authority. Native SCCP settlement uses another escrow. |
| [cover.policy_manager](../contracts/cover/policy_manager.ko) | 5 | 46 | 1 | 109 | [Compiled payments](CODE_COVER.md), [claims](SoraSwap/CoverExecution.lean) and [expiry](SoraSwap/CoverExpiry.lean) account for policy payouts and released reserves with consistent indexes and isolated funds. [Repeated calls](SoraSwap/StaleBalance.lean) in one transaction keep the reserve backed. Oracle accuracy and trigger delivery are external. |
| [dlmm.dlmm_pool](../contracts/dlmm/dlmm_pool.ko) | 8 | 48 | 1 | 1,569 | [Liquidity](SoraSwap/LiquidityHistory.lean) and [swaps](SoraSwap/SwapExecution.lean) account for reserves, fees and shares. They rely on correct position, scale and cache reads and a distinct asset pair. |
| [dlmm.dlmm_router](../contracts/dlmm/dlmm_router.ko) | 3 | 27 | 4 | 51 | [Routed swaps](SoraSwap/SwapHistory.lean) leave router balances unchanged on a full fill with a matching pool snapshot, distinct participants and four admitted transfers. |
| [dlmm_hooks.hook_manager](../contracts/dlmm_hooks/hook_manager.ko) | 5 | 126 | 1 | 197 | [TWAMM](TWAMM_ONLINE.md) reconciles remaining inputs and unpaid proceeds through ticks and refunds. It assumes faithful ticket selection, nested dispatch and caller propagation. |
| [escrow.conditional_escrow](../contracts/escrow/conditional_escrow.ko) | 5 | 33 | 1 | 58 | [Compiled calls](CODE_ESCROW.md) preserve custody. [Competing exits](SoraSwap/EscrowExit.lean) can pay only once. [Replay](SoraSwap/EscrowJournal.lean) uses the stored terms and outcome. The host must decode the trigger correctly. |
| [farms.farm](../contracts/farms/farm.ko) | 4 | 67 | 1 | 156 | [Compiled farm payments](CODE_FARM.md) reconcile [stake and rewards](FARM.md) with treasury flows. One position permits unlimited resizes. The [exact monitor](FARM.md#exact-coverage-over-a-history) checks every prefix for multiple positions. Rounding or elapsed-height bounds also suffice. |
| [intents.settlement_router](../contracts/intents/settlement_router.ko) | 3 | 18 | 1 | 30 | [Compiled calls](CODE_INTENT.md) and the [settlement journal](SoraSwap/EscrowJournal.lean) preserve single completion. Delivery, net payment and fee are ordered, with rollback on denial. Correct scales and offer lookups are required. |
| [launchpad.liquidity_executor](../contracts/launchpad/liquidity_executor.ko) | 1 | 2 | 1 | 5 | [Executor replay](CODE_SEED.md) and [activation](SoraSwap/SaleActivation.lean) trace both legs into DLMM and the resulting shares. They assume matching pair and plan lookups, separate accounts and correct nested dispatch. |
| [launchpad.sale_factory](../contracts/launchpad/sale_factory.ko) | 9 | 66 | 3 | 105 | [Issuance](SoraSwap/SaleIssuance.lean) checks single mint and surplus. [Inventory](SoraSwap/SaleInventory.lean) and [payouts](SoraSwap/SalePayout.lean) track claims, seed balances and refunds. IDs and allocations must be faithful. |
| [margin.portfolio_margin](../contracts/margin/portfolio_margin.ko) | 3 | 34 | 1 | 52 | [Compiled margin calls](CODE_MARGIN.md) preserve account bindings and supply across markets. The [single-market model](SoraSwap/MarginExecution.lean) covers approvals, backing and liquidation. Liquidation clears exposure while the approval survives. |
| [n3x.n3x_hub](../contracts/n3x/n3x_hub.ko) | 3 | 61 | 11 | 79 | [Public settlements](SoraSwap/N3xPublic.lean) bound losses and reconcile supply, custody and fees across calls. [Hub execution](SoraSwap/N3xExecution.lean) checks quotes, payouts and debits. [Journal replay](SoraSwap/N3xJournal.lean) reconciles claims and reserves. Nominal backing assumes isolated custody and issuance. |
| [operators.registry](../contracts/operators/registry.ko) | 4 | 15 | 1 | 32 | [Compiled calls](CODE_OPERATOR.md) and [service accounts](SoraSwap/OperatorExecution.lean) reconcile bonds, fees and wallet flows. A vault acting as payer must spend only its free balance to preserve backing. |
| [options.factory](../contracts/options/factory.ko) | 10 | 413 | 1 | 509 | [Custody](SoraSwap/OptionsCustody.lean), [purchase](SoraSwap/OptionsPurchase.lean), [outperformance](SoraSwap/OptionsSettlement.lean) and [shout](SoraSwap/ShoutSettlement.lean) cover premiums, reserves and bounded payouts. [Storage bounds](SoraSwap/OptionsScale.lean) require aligned amounts and capacity. [Signed calls](SoraSwap/OptionsAuthority.lean) cover zero payouts, marks and final results with [lifetime bounds](SoraSwap/OptionsLifetime.lean). The host supplies complete outcomes, opening records, permissions, oracle data and ID lookup. See [conditions](README.md#committed-calls-and-oracle-marks). |
| [perps.perps_engine](../contracts/perps/perps_engine.ko) | 10 | 207 | 1 | 819 | [Margin](SoraSwap/PositionMargin.lean), [funding](SoraSwap/PerpsFunding.lean) and [liquidation](LIQUIDATION_PASS.md) cover collateral, funding receipts and liquidation payouts. They rely on position selection, prices and market data. |
| [referral.registry](../contracts/referral/registry.ko) | 2 | 9 | 1 | 14 | [Compiled calls](CODE_REFERRAL.md) and [referral balances](SoraSwap/ReferralExecution.lean) account for allocations, rounding remainders and unpaid credits. Repeated claims require new earnings. Shared custody requires coverage of all books and a reserve policy for outside spending. |
| [rwa.market](../contracts/rwa/market.ko) | 3 | 19 | 4 | 26 | [Compiled redemptions](CODE_RWA.md) link public terms to shared custody, deadlines, finality and rollback. The proof assumes protected custody. Off-chain ownership, valuation and controller liquidity remain external. |
| [vaults.manager](../contracts/vaults/manager.ko) | 3 | 33 | 4 | 39 | [Withdrawal](SoraSwap/VaultRelease.lean) uses the original maturity and pays the owner once. [Compiled settlement](CODE_VAULT.md) covers mint, burn and payout with a shared request directory. |
| **Total** | **87** | **1,299** | **42** | **4,047** | |

Both the ordinary and queued ledger replays certify these same source claims across the complete manifest. In the second replay, prior effects can change the opening balances and supplies arbitrarily. An executable balance read still observes the invocation snapshot. The [linked checks](#imported-pool-guarantees) separately connect imported contracts.

A separate [bridge registry proof](BRIDGE_REGISTRY.md) adds postconditions
on initialization, registration, control changes and settlement. It connects
the three asset operations to their changing route and vault bindings. The
525 checked obligations on the annotated copy overlap the 52 production
source obligations above. The public counts below use the original contracts.

## What each public postcondition mentions

The 87 callers declare 606 distinct `ensures` clauses. The 1,299 checked
instances include repetitions across returns. The [clause checker](../scripts/proof_clauses.py)
matches the file, location, kind and expression tokens of each claim. It
also requires a balance assertion or postcondition in each of the 28
functions that write directly, plus a supply claim for each function
that registers, mints or burns.

**80 of the 87 entrypoints have public postconditions on both balances and
supply.** The [access check](../scripts/check_asset_access.py) requires reads
of both final ledger fields outside `old(...)` for each of those 80 callers.
It checks the other seven against the actual graph of imported writers. Their public clauses
address other properties. A dagger (†) marks a balance assertion in a
function body or inlined helper. An assertion covers its program point.
A balance mention alone does not establish the recipient, amount or
direction of a payment. The table uses the production source. It excludes
the [additional checks](#imported-pool-guarantees) for those seven callers.
The linked checks require supply preservation and balance bounds at
every successful return of all seven. A quiet tick or a scan with zero
fills has a zero bound.

| Contract | Balance and supply | Delegated calls without either public clause |
|---|---|---|
| `batch_amm.epoch_auction` | `cancel_order`, `settle_order`, `submit_order` | — |
| `bridge.sccp_bridge` | `finalize_inbound`, `lock_to_remote`, `register_bridge_asset` | — |
| `cover.policy_manager` | `fund_reserve`, `push_claim`, `register_policy`, `route_claim`, `withdraw_surplus` | — |
| `dlmm.dlmm_pool` | `add_position_liquidity`, `collect_position_fees`, `remove_position_liquidity`, `seed_bin`, `seed_launchpad_liquidity`, `swap_exact_in`, `swap_exact_in_base`, `swap_exact_in_quote` | — |
| `dlmm.dlmm_router` | — | `route_exact_in_base`, `route_exact_in_quote`, `route_swap` |
| `dlmm_hooks.hook_manager` | `cancel_twamm`, `claim_twamm`, `remove_stale_twamm`, `schedule_twamm` | `native_twamm_tick` |
| `escrow.conditional_escrow` | `accept_escrow`, `cancel_escrow`, `native_by_call_settle`, `open_escrow`, `refund_expired` | — |
| `farms.farm` | `claim`, `fund_rewards`, `stake`, `unstake` | — |
| `intents.settlement_router` | `cancel_intent`, `fill_intent`, `open_intent` | — |
| `launchpad.liquidity_executor` | — | `seed_liquidity` |
| `launchpad.sale_factory` | `claim_allocation`, `contribute_recorded`, `create_token_sale`, `deposit_claim_inventory`, `deposit_seed_inventory`, `refund_allocation`, `withdraw_inventory` | `finalize_sale_activation`†, `seed_liquidity`† |
| `margin.portfolio_margin` | `deposit_collateral`, `liquidate_account`, `withdraw_collateral` | — |
| `n3x.n3x_hub` | `burn_and_redeem`, `claim_fees`, `deposit_and_mint` | — |
| `operators.registry` | `accrue_fees`, `bond`, `claim_fees`, `withdraw_bond` | — |
| `options.factory` | `buy_outperformance`, `buy_shout`, `close_series`, `exercise_outperformance_position`, `exercise_shout_position`, `fund_series_collateral`, `settle_expired_position`, `sync_series`, `withdraw_series_collateral`, `withdraw_surplus` | — |
| `perps.perps_engine` | `add_margin`, `claim_funding_owed`, `close_position`, `fund_collateral_pool`, `modify_position`, `native_lifecycle_tick`, `open_position`, `remove_margin`, `run_liquidation_pass`, `withdraw_collateral_surplus` | — |
| `referral.registry` | `accrue`, `claim` | — |
| `rwa.market` | `cancel_redemption`, `request_redemption`, `settle_redemption` | — |
| `vaults.manager` | `claim_redeem`, `deposit`, `request_redeem` | — |

## Public calls and delegation

[AssetClaims](SoraSwap/AssetClaims.lean) proves a positive postcondition count for each public root that can write and every imported destination along a path to a write. The checker takes the counts from the checked reports. A helper assertion, a zero count or a bytecode comparison cannot substitute for a postcondition on a public caller. The negative control removes the intermediate router even though both endpoints are covered. A read-only quote needs no asset postcondition.

The `journal` theorem applies this coverage to each committed operation
in a mapped history. At each position, [replay](SoraSwap/AssetReplay.lean)
recovers the ledger immediately before and after the operation, the
admission decisions and the debit and credit equation for every account.
The same occurrence has a covered public caller. Every possible dispatch
for that operation in its plan also has a public postcondition. The plan
can include alternatives that the actual transaction did not take.

[AssetClauses](SoraSwap/AssetClauses.lean) checks every declared postcondition
at every position in each reported return group, in order. The reverse
direction assigns each reported instance a unique group and slot. A
comparison run also produces `comparedJournal`, which joins each admitted
occurrence with the permitted caller, its postcondition and the bytecode
coverage of the caller and all its imports. This includes read-only targets
for comparison. It assumes the compiler enumerates the real return paths.

* Each of the eight pool entrypoints checks net balances for every account and asset, and unchanged supply. Pool swaps also prove the minimum output and positive input. The pool plan separately proves the debit bound and the full-fill condition. The router's own claims bind the trader, direction, input, output and minimum in the recorded history. Execution of the intended pool at the configured address remains a deployment assumption.
* The [DLMM fee history](README.md#exact-division-in-dlmm) proves the fee and bin-step bounds from initialization through arbitrary configuration changes and ticks. For every gross swap input at scale 28 the floor-rounded net and ceiling-rounded fee sum to that input.
* Auction settlement binds the caller to the order, consumes the open status and checks balances for every account and asset against both recorded payment legs. An unsuccessful or partial fill can return principal. The allocation formula has a separate [model](AUCTION_ARCHIVES.md).
* Both TWAMM exits refund the stored owner and release one active slot. Stale-order cleanup pays the stored owner regardless of who calls. If the recorded slot changes, the new slot must be the current height and the processed count must be between zero and 64. Its payment history also relies on the [TWAMM model](TWAMM_ONLINE.md).
* N3X deposits sum all matching collateral legs, even if some or all use the N3X identifier. Redemptions pay the decreases in basket plus fee reserves. Claims clear all three fee reserves and preserve principal. [The public proof](SoraSwap/N3xPublic.lean) accounts for exact global supply. After collateral movements, the caller’s queried N3X row reflects either the whole mint or burn, or none of it. The difference between supply and the sum of queried rows changes by exactly the remaining amount. No other row can absorb that difference. Across successful calls the vault surplus stays fixed and withdrawals plus ending reserves equal initial reserves plus newly accrued fees.
* Perpetuals check position ownership and balances for individual paths, liquidation timing, keeper and owner payments, and bounded scans. Given a nonnegative opening collateral pool counter, `modify_position`, `native_lifecycle_tick` and `run_liquidation_pass` equate the change in the custody balance to the change in that counter. Modification also gives the caller's opposite change. Adding or removing margin and closing a position give the exact changes of the counter, the reserved margin and both balances. After every public call the counter covers the reserved margin plus all funding balances. The [margin](SoraSwap/PositionMargin.lean) and [liquidation](LIQUIDATION_PASS.md) models account for the net adjustment and payment journals.
* Options purchases charge the recorded premium. Exercise and expiry return no more than the locked collateral. Cover claims pay the policy owner, and after every public call the recorded reserve covers all live payouts. Escrow acceptance credits the taker. The trigger postcondition guarantees that every non-escrow balance is at least its initial value on success. This is a net bound.

## Ordered principal paths

The [source extractor](../scripts/asset_paths.py) projects all 737 functions.
[AssetRoutes](SoraSwap/AssetRoutes.lean) records 127 named bodies that
can reach one of the 42 direct write sites. Calls with no principal writes
are omitted. The kernel checks one rule per public entry, in the same
order as the access inventory. The set of possible syntactic operation
kinds must agree with its expanded plan in both directions. This includes
the 283 public entries whose plans permit no principal writes.

[AssetPath](SoraSwap/AssetPath.lean) interprets a call as a sequence of
sites with a control outcome. A site records the call stack, the direct
writer's zero-based ordinal within that function and the operation kind.
Each nested frame includes the callee name and its zero-based ordinal
among calls to writers in the immediate caller. Calls to the same
transfer helper from two branches can therefore resolve to different
[argument bindings](ASSET_ARGUMENTS.md#helper-call-bindings). Repeated
iterations of one loop body share a site and have distinct positions.
A return ends the current call. A break ends the nearest loop. The model
distinguishes fixed ranges from lists whose lengths can vary up to their
type bounds. `accepts_iff` proves soundness and completeness for a supplied
projection of each site. `exact_sites` checks the entire sequence of sites.
The receipt checker sees operation kinds, so it establishes the existence
of at least one such sequence. Equal operations can have several possible
origins.

[Live.origin](SoraSwap/AssetPathLive.lean) proves the converse for the
generated table. A name is in the origin list for an operation exactly
when a complete successful path in the abstract model contains that
operation. The kernel checks witnesses for all 94 pairs across the 87
callers. This rules out counting a write whose only occurrence follows
an unconditional return. It does not establish that the guards admit a
concrete transaction.

[Weighted bounds](SoraSwap/AssetPathBound.lean) apply to every successful
path. The structural bound is eight principal instructions per invocation
except for `native_twamm_tick`, whose 64 rounds give a structural bound of
512. Each of mint, burn and registration occurs at most once per invocation.

[Exact instruction counts](PATH_COUNTS.md) account for breaks, returns
and call boundaries. In the path model a successful tick permits zero
or 2 through 256 transfers. The generated `countedPaths` theorem checks
the complete set of widths against all 370 method bodies. The
[`batchOutcomes` theorem](PATH_COUNTS.md#which-batches-succeeded)
characterizes the possible ledger success flags for an entire privately
audited receipt. For accepted
predictions, `countedPredictions` also derives the four transfers per
completed route from the tick preparation itself. The ledger proofs
account for quantities and issuance over an entire history.

[Site recovery](SITE_RECOVERY.md) checks ambiguity in the source
locations behind each sequence. `siteCensus` checks 707 paths for
369 methods. The tick uses a separate queue of ordered payments.
`siteRecovery` covers every writer, including that tick.

For committed nonempty calls, [`branchRecovery`](BRANCH_RECOVERY.md)
reconstructs payments without a proposed path or operation kinds.
The dispatcher checks a product pre-state for 18 of the 87 writers.

For all seven exceptional roots, [Rule.exact_order](SoraSwap/AssetPathRules.lean)
checks both inclusions between successful kind sequences and the following
specifications. Each remaining root permits only transfers or no writes.

| Root | Successful sequences in the control-flow model |
| --- | --- |
| `bridge.sccp_bridge.finalize_inbound` | Empty, one transfer or one mint |
| `bridge.sccp_bridge.lock_to_remote` | Empty, one transfer or one burn |
| `launchpad.sale_factory.create_token_sale` | Register, mint, then optionally transfer |
| `n3x.n3x_hub.deposit_and_mint` | Zero through three transfers, then mint |
| `n3x.n3x_hub.burn_and_redeem` | Burn, then zero through three transfers |
| `vaults.manager.deposit` | Transfer, then mint |
| `vaults.manager.request_redeem` | One burn |

The model allows either arm of a data-dependent branch, including
combinations of outcomes that actual guards can exclude. A sequence in
this table alone gives no assurance that particular arguments, asset
identifiers, amounts or recipients are valid. The bridge rows concern
local contract control flow. Governed single settlement remains a
separate requirement. The correspondence of the Python projection to
Kotodama semantics, compiler lowering and IVM execution remains assumed.

[Certified.audit_iff](SoraSwap/AssetPathComplete.lean) characterizes the
history check. Every attempted instruction must belong to the public
plan. Every committed call must have a full path for its ordered actions,
including a successful empty call. Failed calls preserve the state for
the next invocation. [NativePath](NativePath.lean) combines the private
and [receipt](PRIVACY.md#a-smaller-offline-receipt) checks with linked
handler execution. Each retained physical event has a corresponding
site in a permitted invocation at the matching offset, with the preceding
and following instructions in order. The theorem derives the earlier
`AssetTrace.Mapped` premise from the checks.

Run `python3 scripts/asset_routes.py` to compare the reviewed projection
byte for byte. After reviewing new contract logic, use
`python3 scripts/asset_routes.py --write` and inspect the changes. The
source gate runs the [extractor](../tests/test_asset_paths.py),
[projection](../tests/test_asset_routes.py) and [kernel](../tests/test_asset_access.py)
controls. Changing order, adding an optional deposit or repeating a mint
can preserve the set of reachable kinds while failing the order proof.

## Seven entrypoints with delegated writes

[DelegatedBalances](SoraSwap/DelegatedBalances.lean) gives one equation for
every account and asset. Closing balance plus outgoing principal equals
opening balance plus incoming principal. The supply and issuance policy of
every asset stay fixed. `Net.chain` cancels an intermediary only for equal
receipts and onward payments. `Net.combine` adds any overlapping legs, even
when accounts or assets coincide. `Net.unique` proves that these equations
determine the entire final ledger for a fixed initial ledger and amounts.

* `route` reduces the four approved transfers to the two endpoint payments.
  `dispatched` gives those equations and the output minimum for a directional
  call with a matching pool snapshot and full-fill quote.
* `tick` sums completed route replies in order, ignoring quotes and
  configuration reads. Any failed tick publishes the original ledger.
* `executor` tracks the approved payments into the executor and onward
  into the pool. `activation` adds treasury proceeds. `finalize_sale` adds
  optional claim inventory and recovers the raised amount from the opening book.

The following models describe the payment legs across contract boundaries.
They rely on the modeled dispatch, account bindings, compatible assets and
scales, and atomic ledger execution. The compiler comparisons check the
individual contracts. The connection from a deployed call trace to the
model still requires those assumptions.

| Entry points | Composed Lean guarantee |
|---|---|
| Three DLMM router swaps | [C10 routed swaps](SoraSwap/CodeC10RoutedSwap.lean) use the checked pool reply and prove the four movements and rollback. [History replay](CODE_POOL.md#signed-payments-and-fill-memory) recovers approved transfers and physical bin inventories. The [payout proof](CODE_POOL.md#data-and-key-boundary) binds the returned quantity to the approved minimum and the trader’s credit. The [invocation proof](SoraSwap/CodeC10DlmmInvocation.lean) checks the signed origin, child dispatch address, live transfer operands and return to the router. The [journal proof](SoraSwap/CodeC10DlmmJournal.lean) reconciles all four transfers with the full signer ledger. |
| Hook `native_twamm_tick` | [TwammDispatch](SoraSwap/TwammDispatch.lean) checks successful dispatch, rollback and conservation across the hook, router and pool. |
| Executor `seed_liquidity`, factory `seed_liquidity` and `finalize_sale_activation` | [SaleActivation](SoraSwap/SaleActivation.lean) derives the legs, ledger effects and liquidity changes and covers failure of the last transfer. [SaleInventory](SoraSwap/SaleInventory.lean) checks finalization and rollback against the sale book. |

The [posted product proofs](FUNDING.md#from-the-contract-inventory-to-a-receipt)
derive the equations from approved batches in matching swap, liquidity,
seeding and TWAMM histories. The native proof retains the exact interval
record and the intermediate product state. It also [locates](NativeDelegatedPost.lean)
each successful call's operations in that record after filtering
auxiliary events. Failed calls contribute no principal events.
For every tick in a certified TWAMM interval the proof derives a
successful payment, locates the four events for each reconstructed fill
and reduces the structural bound of 512 movements to at most 256.

[TickSettlement](SoraSwap/TickSettlement.lean) also checks whether a given
order of trades can settle. It reduces the opening funds needed for each
account and asset to two endpoint payments per routed slice. All four real
transfers still need admission at their individual intermediate states.
If a payment fails, `firstPayment` identifies its position in the original
queue and proves that the committed ledger is unchanged. `planned` covers
the whole tick after the nested calls have answered. For a successful
nonempty tick, `each` connects the settlement receipt to the posted history.
The refusal proof concerns the modeled queue. It does not attest a failed
host invocation. The [examples](SoraSwap/TickSettlementExamples.lean)
include a funded round trip that fails in reverse order, a refusal on the
eighth transfer, and coincident accounts and assets.

## Imported pool guarantees

The [linked check](../scripts/check_pool_postconditions.py) verifies five
temporary Kotodama sources. It checks that their executable tokens match
production and keeps the original body assertions. The router and executor
proofs unfold the private transfer paths by omitting their helper
postconditions. The ordinary build checks those helpers separately.
These temporary sources never replace the release artifacts.

All five proofs use `koto verify --queued-ledger`. This mode allows any
starting balances and supplies on the projected ledger, including effects
already queued by a caller. Executable balance reads still use the
nonnegative invocation snapshot. The resulting postconditions need no
extra opening-funds or distinct-asset premises. The host must still admit
each operation before it can commit. The statements concern principal
effects on successful returns and exclude fees and triggers.

The verifier checks dependencies in order using repeated `--callee`
arguments, first the pool and then the executor or router. All five
checks use the same source and artifact snapshots. For each imported
contract the checker matches its reported name and code hash to the
manifest and the hash of the compiled bytes. Each node also runs as a
root so Lean replays its own certificates. The pool has 1,584 obligations,
including 15 additional postconditions. A joint digest pins the reviewed
Lean equations and theorem statements to the five specification hashes.
Translation to formulas, the deployed code and runtime dispatch remain
assumptions. The supplemental proofs overlap the ordinary source counts
above. A [separate image comparison](BYTECODE.md#linked-proof-sources)
checks the linked sources against the production bytecode obligations.
Those obligations are counted once.

The pool's exact production equations refer to its private vault and asset
definitions. The [additional clauses](../scripts/pool_balance_clauses.py)
express the consequences that can cross the import using only the ledger,
arguments and result. For **every account and asset**, start with the signed
closing balance minus the opening balance. Subtract the caller's incoming
transfers and add back its outgoing transfers on this row. The remaining
change must be one of the following values.

| Call | Amounts | Possible remaining change |
|---|---|---|
| [Router](../scripts/check_router_postconditions.py) | Input `x = amount_in` and output `y = result` | `0`, `±x`, `±y`, `±(x − y)` |
| [Executor](../scripts/check_executor_postconditions.py) | Deposits `x = amount_in` and `y = min_out` | `0`, `±x`, `±y`, `±(x + y)` |

For a swap the two pool legs travel in opposite directions. For a seed
both deposits go to the vault. This accounts for the difference and sum
when the asset definitions coincide. [PoolChanges](SoraSwap/PoolChanges.lean)
proves that the seven swap inequalities and the seed condition describe
exactly these signed sets for nonnegative amounts. It derives the tests
from four successful transfers even if caller and pool identifiers differ.
With a second account available, every allowed value has an algebraic
explanation for that one row. This does not select a common pool configuration
for every row or establish that a particular explanation is funded or
authorized. The [swap](SoraSwap/SwapPostconditions.lean) and
[seed](SoraSwap/SeedPostconditions.lean) models use the configured parties
and assets for the stronger whole-ledger equations.

* Both directions of a successful swap guarantee `result >= min_out`,
  unchanged supply and the row rule. The router proof checks 88 obligations.
  Hiding the pool must lose the minimum, supply and eight balance claims
  on each of the four return paths. Seven constrain the remaining change
  and one bounds the entire call by twice the sum of input and output.
* The executor has five ordinary and five linked obligations. The linked
  proof preserves all supplies and checks both the row rule and a bound on
  the whole call. Hiding the pool leaves these three claims unknown.
* The [factory proof](../scripts/check_factory_postconditions.py) checks
  109 obligations. Both `seed_liquidity` and `finalize_sale_activation`
  preserve supply. Cancel the treasury release and, for finalization,
  the claim inventory top-up. The remaining change in any row has magnitude
  at most `2 × (SeedPaymentUsed + SeedSaleUsed)`. The executor and pool can
  each move both deposits. `PoolChanges.bound_attained` shows why both
  contributions matter with arbitrary private identifiers. For compatible
  configurations `factory_configured` cancels the relay and derives the
  precise factory-to-vault transfers. Removing both imports or supplying
  only the executor must lose the four new claims.
* The [tick proof](../scripts/check_tick_postconditions.py) checks 553
  obligations. Each slice preserves supply and so does the entire tick.
  A successful fill increases the order's executed input by the slice
  amount, decreases remaining input by that amount, and increases executed
  output by a positive quantity. The magnitude of each row change is at
  most twice the sum of the input and that recorded output. On a whole
  tick, use the increases in the totals of both executed counters across
  all orders. Their sum, doubled, bounds every account and asset even on
  paths with several fills. The [public history](TWAMM_ONLINE.md#consecutive-ticks-and-owner-credits)
  preserves each order's owner, direction, minimum, original input and
  claimed output, conserves its remaining plus executed input and enforces
  its minimum on completion. This uses the published maps directly.
  [TickReconciliation.scan](SoraSwap/TickReconciliation.lean) derives
  the complete sequence required by `PoolChanges.tick_bound` for a
  successful indexed tick. It computes selected order IDs from the opening
  slots and venue decision, proves each appears once, and reconstructs
  the ordered payments from the published counters. Totals over all
  registered orders give the same bound. `Reconciled.net` gives exact
  changes separately for every asset and account. This uses the indexed
  model's opening invariants and successful execution. The linked
  Kotodama obligations alone do not establish that correspondence.
  On an inactive, early, empty or recovery tick a proved branch assertion
  and a call graph check exclude both the venue and slice calls, even if
  their net effect could have been zero. A scan with no fills also leaves
  all balances unchanged. Removing this guard leaves the equality unproved
  at 19 loop exits even with the imports present. Hiding the imports
  leaves fourteen slice obligations unproved. These include supply,
  balance bounds and input positivity on all three routing paths. Exact payments on trading
  ticks still use the configured [settlement model](SoraSwap/TickSettlement.lean).

The [direct-payment proof](TWAMM_ONLINE.md#from-deposit-to-claim) checks a
separate 419 obligations for the hook. The temporary source retains the
ordinary clauses and adds payment, custody and order preservation conditions.
The deposit, cancellation, stale removal and claim clauses compose with
the tick history and [calls on other orders](TWAMM_ONLINE.md#interleaved-hook-calls). Only cancellation and claiming require
owner identity among the three ways of taking funds out. Stale removal
can be called by another party and still returns escrow to the owner.

## Native principal replay

[Native payment recovery](NATIVE_BRANCH_RECOVERY.md) checks how the
principal groups identify the source payments for every committed
request and how to replay any prefix without per-call product snapshots.

The generated [nativeBranchStream](NativeBranchProof.lean) theorem also
covers the ordered log without request separators. All compatible
partitions have identical movements. The [prefix reader](NativeBranchStatement.lean)
withholds a wallet statement if the partitions disagree on either gross
amount. [nativeBranchAccess](NativeBranchAccess.lean) binds the full
interval statement to a checked ticket, a unique protected balance and
both native ledger endpoints. See [the signed example](NativeBranchAccessExample.lean)
and [disclosure limits](PRIVACY.md#aggregate-statements-from-a-flat-log).

[NativeScale.verified](NativeScale.lean) proves that Iroha's `replay` succeeds
on the ordered journal of committed registrations, transfers, mints and
burns. A failed invocation contributes no events, even if its first steps
succeeded. The [bundle checker](../scripts/check_asset_access.py) applies
this theorem to the source inventory as `nativePrincipal`.

The joint model assumes that each invocation's plan covers its operation
kinds. Distinct assets map to distinct definitions. Within each definition,
balance indices map to distinct account and scope pairs. Both ledgers start
with matching registration, specifications, balances and supply. Every
committed credit needs an existing recipient account.

[NativeQuantities](NativeQuantities.lean) measures amounts in units of
10⁻²⁸. An amount fits at scale `s` from 0 through 28 exactly when it equals
`m × 10^(28-s)` for an integer `0 ≤ m < 2^511`. This suffices for Iroha's
representation and scale checks. Iroha can also store values that fit only
at a coarser scale. The proof uses scale 28 for unconstrained assets.
Initial balances must sum to supply, and both must fit at the asset's fixed
scale. The static budget requires aligned inputs and reserves space for
every planned mint, including failed calls.
[Dynamic admission](SoraSwap/LedgerScale.lean) instead checks each step,
so burns can free capacity. `NativeScale.dynamic` replays that guarded journal.

The receipt reconciles mapped wallets and every definition's supply, preserves
untouched balances and account existence, and attributes each event to an
allowed caller. Final mapped balances, supplies and event amounts satisfy
Iroha's numeric checks. [Kernel examples](NativeScaleExamples.lean) include
a self-transfer, removal of fully burned balances and refusal of a funded
fractional transfer at scale zero.

[NativeWallet](NativeWallet.lean) proves the balance equation for every
native account, definition and scope key. For any prefix, payments so far
plus the next debit cannot exceed the starting balance plus credits in that
prefix. Even a self-transfer needs funds before its own credit. For each
mapped key, the gross debits and credits separately match the application
journal, including repeated payments. The generated `nativeWallets` theorem
applies this result to the same receipt.

[NativeOccurrence](NativeOccurrence.lean) follows any position in the
ordered event list back to its exact invocation and operation. The
`nativeOccurrences` theorem preserves the journal on both sides of the
chosen event. It gives the admission decision, application guard, successful
remainder of the batch, and matching application and native states just
before and after that instruction. This distinguishes repeated events
with identical amounts and keys. The admission decision remains an input.

The [source checker](../scripts/check_native_quantities.py) detects changes
to selected Lean definitions and Rust balance and supply prechecks, including
`NumericSpec::check`, checked addition and subtraction, the `i128` path and
the wider fallback. This assumes canonical operands and matching balances
after fee settlement or projection. The audit leaves Rust equivalence,
binary provenance, host admission, issuance policy enforcement and trigger
effects outside the replay proof.

Run from the repository root with the sibling Iroha checkout. The
[runner](../scripts/verify_lean.sh) rebuilds the shared models with Iroha's
pinned Lean version. The first two checks also run independently.

```sh
python3 scripts/check_native_quantities.py ../iroha
python3 -m unittest discover -s tests -p 'test_native_quantities.py'
make verify-lean
```

The optional [Rust probe](../tests/native_quantities.rs) checks scale admission
for 175 synthetic quantities across all 29 scales. It compares ordering,
addition and subtraction on 30,625 ordered pairs against Python integer
calculations. Supply the selected Iroha library with its dependencies beside it.

```sh
python3 scripts/check_native_quantities.py ../iroha --primitives /path/to/libiroha_primitives-HASH.rlib
```

## Browser permissions and native payments

The [finite ticket proof](PRINCIPAL_LIMITS.md) accounts for the gross
debits of every account, mints, burns and registrations across the same
history. [PrincipalEvent](C10PrincipalEvent.lean) traces each operation
to its native event and back under the consecutive trace assumption.
The responding host must supply the correct grants, source inputs,
approved tickets and prior checkpoint.

The generated `profileSettlement` theorem specializes
[ProfileSettlement.verified](SoraSwap/ProfileSettlement.lean) to the same
entrypoints, typed argument bindings and writer routes. Each accepted
nonempty call has an earlier browser delivery with the exact captured
body. The requested environment selects the signing key and exact
optional Basic input. The joined bytes determine a unique valid pair
when credentials are present. Public fields pass the guards for every
supplied profile, including those with no debits. The
[native extension](C10ProfileEvent.lean) additionally checks
[combinations of requests and output streams](C10ProfileOutputs.lean).
A rejected review returns no reply and keeps the input checkpoint.
It cannot reverse an earlier transfer. See the
[registry assumptions](PRIVACY.md#server-profiles).

The [bundle checker](../scripts/check_asset_access.py) rebuilds Iroha’s
numeric transfer, mint, burn and definition registration handlers and
their dependencies under the application’s Lean version in an isolated
Lake project. This lets one kernel check the signed histories and native
programs together. The same public plans and four lists of operation
origins are checked in both environments.

- [NativeSpending](NativeSpending.lean) applies the [spending audit](SPEND_AUDIT.md)
  to a selected native account, definition and balance scope. For an accepted
  history, the sum sent out of this key equals the sum charged to selected
  credentials. Every event prefix stays within their combined request
  limits, even inside a batch. The two legs of a self-transfer cancel for
  this spending calculation. A separate refund never restores an allowance.
- [NativePermits](NativePermits.lean) applies the [ordered permit audit](EFFECT_AUDIT.md).
  A permit specifies the full list of principal operations, including
  recipients and amounts. For each committed event the proof recovers the
  precise call, credential, prior browser submission and authorized operation
  in order. Replaying the permit journal produces the same native ledger.
  `WireEvidence` reconstructs that submission from its public fields and two
  released signatures. The separate [identity theorem](PRIVACY.md#network-and-account-headers)
  relates its controller to the selected account and the native verifier.
  Its `canonical` field specializes that result to the [Ed25519 loader and
  I105 parser](PRIVACY.md#canonical-i105-authorities). Given the actual
  loader and native verification observations for this delivery, the
  account discriminants and the 50-byte identifiers must agree. The
  verifier's key matches the controller or witnesses a digest collision.
- [NativeFunding](NativeFunding.lean) exercises both checks on a single
  synthetic `cover.policy_manager.fund_reserve` payment. It checks the
  payer and vault balances, unchanged supply and the effect of reducing
  either the spending limit or the permitted payment.

The two audits have independent inputs. Their conclusions require successful
checks on the complete history, faithful tags, directory entries, public
request observations and externally supplied limits or permits. Key secrecy
here concerns the modeled history of exposures. Public fields and the two
signatures are intentionally disclosed. The proof does not authenticate
the observation log, establish what the user intended, or enforce these
checks on a deployed node. Native account resolution, the cryptographic
implementations and host admission remain trusted.

### Signed approval records

The generated [noticeCoverage](SoraSwap/NoticeCoverage.lean) theorem
applies to the full writer inventory. It assumes an accurate mapping
from attempts to public plans and a successful [review](SoraSwap/NoticeAudit.lean).
It checks each committed request against the current rule table and
source bindings. [Replay](SoraSwap/NoticeEffects.lean) reconstructs the
ordered calls, their operations and the closing ledger. Each prefix
includes the captures for committed calls with zero transfers. A rejected
attempt leaves balances, approval consumption and transaction stamps
unchanged. Its signer check uses the observations available at that attempt.
An empty outcome must be supplied by the host. A transfer log alone cannot
establish that a call changed product state.

The generated `optionsRecorded`, `optionsAuthority` and `optionsCheckpoint`
theorems use this inventory for [settlement histories](README.md#signed-oracle-and-settlement-history).
The `optionsOracle` comparison covers three mutable factory Entry methods.
The separate backlog heartbeat lies outside these histories. The oracle
methods have no asset effects and do not increase the writer count.
[OptionsAuthority.Result.atPrice](SoraSwap/OptionsAuthority.lean) recovers
the caller, signed arguments, grant and transaction evidence for each
price event in an accepted combined review.

The generated application theorem [writerReceipts](WRITER_RECEIPTS.md)
specializes the receipt proof to this public inventory. Under the typed
effect, path and quote checks it recovers each journal row's request,
actual grant, before and after states, source binding and amount evidence.
The generated `signedDeposit` instance follows a synthetic browser request
into the quote leg of the pool's liquidity helper. `protectedReceipts`
also binds the earliest observed release across profiles sharing a seed.
The generated `protectedDeposit` and [protectedHub](WRITER_RECEIPTS.md#n3x-hub)
instances apply this stronger result to the deposit and all eleven n3x
write sites in a three-call example.

The generated [custodyReceipts](WRITER_RECEIPTS.md#file-evidence-for-a-journal-entry)
theorem adds the transaction and HTTP signing descriptor logs for the
earliest release, including profiles that share a key. It also covers
the corresponding protected CLI file if the operator exports the key.
The `custodyDeposit` instance uses synthetic logs at the DLMM transfer.
The [current C10 proof](CODE_C10.md#signing-files-and-c10-events)
matches the charge and signing logs to the compiled site. Its captured
version also checks the service frame at the journal position.

The generated [sourceReplay](SOURCE_REPLAY.md) proof reconstructs all
committed nonempty batches and the principal ledger at each history cut.
It uses the same writer inventory. A [sale example](SoraSwap/SourceIssuance.lean)
exercises registration, minting and transfer on a single path. The
[statement proof](SOURCE_REPLAY.md#wallet-statements-and-key-protection)
also connects each payment to a credential protected by the shared-key audit.

The `abiChecked` theorem covers the same ordered public writer inventory
as the graph and [routes](#ordered-principal-paths). Each writer has one
[argument signature](ASSET_ARGUMENTS.md). The [numeric frame proofs](NUMERIC_FRAMES.md)
cover all 125 numeric positions across these signatures. The [outer record](ARGUMENT_RECORDS.md)
is fully reconstructed for 31 numeric-only writers and, under the
[identifier profile](IDENTIFIERS.md), the other 53 nonempty signatures.
Three writers require absence. The typed verifier uses a separate
approval book. It requires a single matching request and rejects an
unresolved instruction. Each accepted instruction can be located by its
exact offset on both sides of the selected call.

| Joint theorem | Result in the linked model |
| --- | --- |
| [`uniqueRules`](SoraSwap/AssetRuleIdentity.lean) | The 370 public names are strictly increasing in the generated table. The checked word belongs to the exact entrypoint rule that admitted the committed call. |
| [`bindingsChecked`](SoraSwap/AssetBinding.lean) | All 168 expanded sites resolve to distinct static locations per root with complete named arguments for the helper chain and direct write. |
| [`operandsChecked`](SoraSwap/AssetOperandCoverage.lean) | The 66 parameter references at 58 sites have the correct declared type. The 91 [authority references](ASSET_ARGUMENTS.md#request-authority) at 91 sites occupy account slots. These two checks cover 109 distinct sites. The [principal check](ASSET_ARGUMENTS.md#account-and-asset-coverage) verifies a typed source for all 327 accounts and 168 asset definitions across all 168 sites. |
| [`nativeBinding`](NativeBinding.lean) | Each linked occurrence has a candidate binding and an exact classified payload with no forbidden credential-field name. |
| [`amountsChecked`](SoraSwap/AmountCoverage.lean) | Classify the [167 quantity slots](AMOUNTS.md), check their source bindings and account for the single registration. |
| [`nativeReview`](NativeReview.lean) | The combined checker tests supplied paths and signed operands and recomputes plans for the six DLMM swap and three n3x top-level methods on the corresponding independent snapshots. |
| [`nativeReviewExample`](NativeReviewExample.lean) | A signed reserve payment succeeds through the helper call at ordinal zero. A different chain or an observed signing-key exposure prevents the receipt. |
| [`nativeContinuity`](NativeContinuity.lean) | For the selected [interval](EFFECT_AUDIT.md#state-continuity), link each successive product state to the same ordered approvals and actual posted calls. Lean checks both directions of membership for all 87 public writers. The six swap methods count once even though both pool intervals accept them. |
| [`nativeDirectory`](NativeDirectory.lean) | Replay on the reduced receipt, approvals and signer settings gives exactly the same refusal or compact record for any defaults on omitted settings. |
| [`nativeFinite`](NativeFinite.lean) | With the reviewed body decoder, tables of account names, body hashes, contract resolutions and public verification keys suffice for the same decision and output. |
| [`nativeDirectoryExample`](NativeDirectoryExample.lean) | A synthetic signed cover payment passes the chronology and reduced replay checks. The record reconstructs the native ledger after a one-unit transfer. A release by a second index leaves this per-index decision unchanged. Exposure at the paying index causes refusal. |
| [`nativeShared`](NativeShared.lean) | Check the full history across profiles before reducing the receipt. Each committed payment has a protected signing key, an earliest browser origin and no reuse of the request or signed message under the same public key. Each supplied gross debit limit holds at every call prefix. |
| [`nativeSourceReplay`](SOURCE_REPLAY.md#native-ledger-events) | Recover the principal batches and protected statements from the native audit. Match the projected principal ledger at every physical event cut, including cuts inside a batch. |
| [`nativeSourceExample`](NativeSourceExample.lean) | Replay the signed cover reserve payment from one request and reconcile both wallet statements with the transfer and unchanged native supply. |
| [`nativeSharedExample`](NativeSharedExample.lean) | A disclosure or conflicting release at the nonpaying index causes refusal. An identical browser release there passes. The one-unit payment passes at its limit and fails one atomic unit below. |
| [`nativeSharedWallet`](NativeSharedWallet.lean) | For a protected balance, every gross principal debit counts toward one shared cap. The [trace order](NativeSharedOrder.lean) gives a bound through every physical event, including cuts inside batches. |
| [`nativeSharedWalletExample`](NativeSharedWalletExample.lean) | The accepted funding trace spends exactly the cap. Its prefix bound uses the same finite packet for any defaults on omitted signer settings. |
| [`nativeSeries`](NativeSeriesProof.lean) | Thread the handler store and application ledger across [consecutive intervals](EFFECT_AUDIT.md#consecutive-audit-intervals). Reconcile every asset, retain operation positions and bound one protected wallet over the entire trace. |
| [`nativeSeriesCursor`](NativeSeriesCursor.lean) | Resuming with the private cursor gives the same refusal or sequence of records. Every success gives the same whole-history guarantees. |
| [`nativeSeriesExample`](NativeSeriesExample.lean) | A second interval has changed controls, no approvals and no new payments. A repeated browser release passes. An exposure or a later repeat payment causes refusal. |
| [`nativeSeriesReplay`](NativeSeriesReplay.lean) | Resume that example after discarding the first packet. Obtain the full report for the clean trace and reject the exposure when it arrives. |
| [`nativeLabelIssuer`](NativeLabelIssuer.lean) | The [numeric cursor](PRIVACY.md#what-the-numeric-cursor-reveals) with a private dictionary produces the original decision and records. Its reserved amount is the sum of distinct allowances. Every success gives the full series report. |
| [`nativeLabelExample`](NativeLabelExample.lean) | Verify exact and insufficient caps and a later exposure. After the exposure, the two replies already sent remain observable and no suffix adds replies. |
| [`nativePortfolio`](NativePortfolioProof.lean) | Issue the full report for each listed balance. Match every protected transfer or burn to exactly one balance policy. Bound gross debit totals by asset at every physical event prefix. |
| [`nativePortfolioExample`](NativePortfolioExample.lean) | The idle asset passes in isolation. The portfolio refuses an omitted or repeated payer and accepts the complete pair in either order. |
| [`nativeCredentials`](NativeCredentials.lean) | Include the [credential check](PRIVACY.md#checking-all-credentials) for every profile. Connect the private signing verdict to each relevant event, including its ordered approval, earliest matching browser release, both signature checks and protected debit owner. |
| [`nativeCredentialReceipt`](NativeCredentialReceipt.lean) | With an authentic record of both signer reads and equal decoded seeds for each browser delivery, comparing public keys preserves every prefix verdict and the entire payment report. Other traffic and exposures retain their original checks. |
| [`nativePrivateHistory`](NativePrivateHistory.lean) | Given authentic ordered observations, acceptance proves the browser and native inputs agree on the seed. The report retains the payment guarantees and excludes copies of an accepted key file from both views of a passing CLI scan when supplied to that scan. |
| [`nativeEdPayment`](NativeEdPayment.lean) | Bind the exact read and selected seed to a prime-order Ed25519 key at every relevant operation and every positive opening requirement. |
| [`nativeEdExample`](NativeEdExample.lean) | Accept the published key pair for both key file endings and reject a different published seed. |
| [`nativeEdVerify`](NativeEdVerify.lean) | Check the [signature equations](ED25519.md#the-signature-equation) on the submitted transaction and HTTP request for each recorded call. Preserve the authorization at the same operation. |
| [`nativeEdChecked`](NativeEdChecked.lean) | Verify both signature fields and the nonempty reserve transfer using the published test key and simulated signing context. |
| [`nativeEdRelease`](NativeEdRelease.lean) | Require the public equation check and the private output scan on the same payment history. Characterize exactly what can be recovered from the final released records. |
| [`nativeEdInlineExample`](NativeEdInlineExample.lean) | Check all four inline spellings and suppress the output when it contains the seed. |
| [`nativeEdFileExample`](NativeEdFileExample.lean) | Cover both file endings, omission from the scan and a seed split at any position between inspected files. |
| [`nativeRequest`](NativeRequest.lean) | Recompute the [transaction and body digests](DIGESTS.md) and [canonical argument digest](ARGUMENT_DIGESTS.md), require exact payload agreement and keep both signature checks at the same payment and funding witnesses. [Separate committed calls](DIGESTS.md#separate-committed-payments) under the same key require different HTTP signing messages. |
| [`nativeRequestExample`](NativeRequestExample.lean) | Check that all six credential forms release the same reserve transfer and prove refusal on omitted or echoed material. |
| [`nativeSignedOperations`](NativeSignedOperations.lean) | Match each [committed row](OPERATIONS.md) with its physical event, signed approval line and source site. At every [split of the full event stream](OPERATIONS.md#what-the-event-stream-reveals), reconcile mapped balances, supplies and visible specifications with native replay. |
| [`nativeOperationReadings`](NativeOperationReadings.lean) | Recover the [readings visible in one record](OPERATIONS.md#what-one-released-record-reveals) at every event boundary, including the stored balances for all keys touched by a signed operation. |
| [`nativeRecalculation`](NativeRecalculation.lean) | The [stricter history check](AMOUNTS.md#replay-every-committed-call) gives every retained principal event a position in a replayed product batch. |
| [`nativeRecalculationExample`](NativeRecalculationExample.lean) | The reserve example passes. The n3x example with outside payments fails the added scope check. |
| [`nativeOperationExample`](NativeOperationExample.lean) | Follow the reserve ticket's signed `amount` through the helper call to its payer debit and vault credit of 10²⁸ ledger units under all six credential forms. Recover both balances from the record alone. |
| [`nativeCountedPaths`](NativePathCounts.lean) | Check method counts and allowed sequences. Recover all retained native operation kinds from the [count summary](PATH_COUNTS.md#what-counts-disclose) and reconcile the amounts and supply of each committed batch. |
| [`nativeWalletStatement`](NativeWalletCoverage.lean) | Check the [ordered amounts](WALLET_STATEMENT.md) for one enrolled balance. Every protected debit has a unique source plan and a signed row. Every local boundary agrees with ledger replay. |
| [`nativeWalletPortfolio`](NativeWalletPortfolio.lean) | Reconcile all wallet readings at the same physical cut. Check the exact protected debit total for each asset definition from the statements alone at the end. |
| [`nativeWalletTwins`](NativeWalletTwins.lean) | Exhibit three locally inspected records with the same payer rows. The recipient and the two opening balances cannot always be recovered. |
| [`nativeWalletExample`](NativeWalletExample.lean) | Check payer and idle statements for the six credential forms. Reject changed rows, wrong keys, duplicate plans and withheld inputs. |
| [`nativeStatementExample`](NativeStatementExample.lean) | Check a [signed read grant](STATEMENT_READER.md) over the funded wallet for all six credential forms. Withhold rows for changed scope, wrong channel, early or repeated attempts and failed inspection. |
| [`nativePrivatePayment`](NativePrivatePayment.lean) | Tie each relevant physical operation to the signer read at the first release. A send can support at most one successful nonempty invocation. Each protected outgoing amount uses the account identifier from that read and the unique policy for the full balance key. |
| [`nativePrivateRelease`](NativePrivateRelease.lean) | Require the CLI scanner to cover the signing seeds, additional named profiles and listed private strings before releasing the payment report. Prove the exclusions on both views of the combined output and characterize equality of the released reports. |
| [`nativePrivateExample`](NativePrivateExample.lean) | Synthetic reserve funding passes with either allowed file ending and gives a read witness for the transfer. Changing the seed alone under a constant public-key derivation causes refusal. Two equal deliveries can have different file bytes. |
| [`nativeInlineRelease`](NativeInlineRelease.lean) | Derive signing-seed coverage from matching scanner inputs. Recover an admitted native source and its public-key check for every browser read. Exclude all native inline spellings for each covered seed in the two output views. |
| [`nativeInlineExample`](NativeInlineExample.lean) | The same synthetic transfer passes with a seed or a seed/public pair, each with or without an algorithm prefix, and both native file encodings. Returning raw seed bytes prevents release under every inline spelling. |
| [`nativeCurlPayment`](NativeCurlPayment.lean) | Under the single-account check, bind each principal operation to the selected credential and its invocation. All protected positive debits use the same account, with separate limits for distinct balances. The Basic credential, covered keys and listed private data are protected across the captured response and each released output. |
| [`nativeCurlEvidence`](NativeCurlEvidence.lean) | Audit the inspected directive against both private pipes, the decoded key, staged HTTPS target, captured files and payment report. |
| [`nativeCurlEvidenceExample`](NativeCurlEvidence.lean) | Release a funded example and reject a missing scanner pipe or removed credentials. |
| [`nativeCurlDelivery`](NativeCurlDelivery.lean) | Match ordered output paths to captured bytes and exclude protected credentials and signer keys from each observed write prefix. |
| [`nativeCurlDeliveryExample`](NativeCurlDelivery.lean) | Preserve the debit limit and signer protection when a file write fails after one byte. |
| [`nativeCurlDispatch`](NativeCurlDispatch.lean) | Check refusal or exact delivery and bind the protected payer to exclusions across joined writes and repeated paths. |
| [`nativeCurlDispatchExample`](NativeCurlDispatch.lean) | Check the final delivery decision and the same sample debit for full and partial file writes. |
| [`nativeCurlExample`](NativeCurlExample.lean) | One inline account covers the reserve transfer and a public diagnostic. The same audit refuses a seed on stderr, an unsuccessful read or an unrepresented file source. |
| [`nativeCredentialExample`](NativeCredentialExample.lean) | A synthetic funding request passes with a matching pair. A different derivation or an additional password exposure causes refusal. The exposure leaves the payment packet and handler execution unchanged. |
| [`nativeIntent`](NativeIntent.lean) | For each relevant physical event, the approved line, ledger instruction, source path, exact submitted payload and protected payer refer to the same call. |
| [`nativeIntentExample`](NativeIntentExample.lean) | The synthetic reserve payment instantiates a quantity from the signed string and reconstructs the receipt under discriminant 369. |
| [`nativeIntentFocus`](NativeIntentFocus.lean) | Removing unrelated approvals and unused signer observations from a complete history preserves the decision and output. |
| [`nativeSwapIntent`](NativeSwapIntent.lean) | The additional [DLMM price check](EFFECT_AUDIT.md#dlmm-swap-approvals) constrains actual trader, vault and router balances at each covered settlement. |

These proofs require faithful identifiers and independently selected
approvals. A known signature identifies the fields. It cannot determine
the economics of arbitrary quoted instructions. [Lean checks](NativeContinuityExamples.lean) that each of the 87 writer
names occurs exactly once across the following route lists.

| Public asset writers | Count |
| --- | ---: |
| DLMM swaps and liquidity | 6 + 5 |
| Hook manager and TWAMM | 5 |
| n3x hub | 3 |
| Sale factory, including both activation methods, and liquidity executor | 9 + 1 |
| Options and perpetuals | 10 + 10 |
| Cover, vaults and farms | 5 + 3 + 4 |
| Referral and operators | 2 + 4 |
| Conditional escrow and intent router | 5 + 3 |
| Portfolio margin and RWA redemption | 3 + 3 |
| Epoch auction and local bridge | 3 + 3 |
| **Total** | **87** |

[Product intervals](EFFECT_AUDIT.md#state-continuity) require accurate
opening state and complete invocation records. A call nested in a paid
TWAMM tick uses the evolving DLMM overlay. Launchpad activation checks
the factory, executor and pool legs in a single batch. These checks are
separate from standalone swaps and pool seeds. The bridge interval covers
local custody only. The native SCCP release still needs an independent
binding to the SoraSwap vault, including its asset. An SCCP route pays the
asset of its network, which is KUSD on one route. The count establishes the scope of the
route lists. It makes no claim about the deployed compiler or host.

### Owner-only payments

The generated `nativeOwnership` theorem adds an optional rule to the
ordered permit audit. Use it for accounts that must authorize their own
outgoing payments. An operator supplies the set of protected accounts, a
chain discriminant, and a faithful mapping from the 50-byte identifier to
the abstract account names in Iroha's ledger. [NativeOwnerRules](NativeOwnerRules.lean)
provides one such mapping by treating all 50 bytes as a big-endian number.

The filter requires the decoded authority in the request to match the
credential's Ed25519 key and chain. It checks every positive transfer and
burn against the source account, across all asset definitions and balance
scopes. A protected source must belong to that credential. Vaults that pay
on behalf of others can be left outside the protected set. All operations
still need the original, ordered permit. The decision is unchanged when
secret inputs change at fixed public keys, decoders, hash functions and
observations.

[NativeOwnership](NativeOwnership.lean) proves the following for any
history accepted by this stronger audit and at every call boundary.

- Each protected payment has a prior browser release by the controller
  of the debited account. The proof locates the specific request, original
  permit and instruction at that position in the journal. It also recovers
  the exact I105 spelling and the account header. Given the native key
  check, the two account discriminants agree.
- If no credential with an owner's verification key submitted a call, then
  every balance of that protected account has zero gross principal debits
  and equals its opening amount plus all credits. The only alternative
  provides distinct framed keys with the same personalized digest, tied
  to an observed submission. Reusing one key at several credential indices
  does not change the result.

[Examples](NativeOwnerExamples.lean) use the request body codec, two
protected accounts and an unprotected vault. They accept a permitted owner
payment, a vault payment and a self-transfer. A wrong chain or an inserted
positive payment from the other protected account fails, even if the funds
are returned. These examples exercise the permit filter. Actual execution
still requires successful admission and replay.

The generated `nativeOwnerPayment` theorem uses the inventory's
`cover.policy_manager.fund_reserve` transfer. The [browser fixture](NativeOwnerDelivery.lean)
runs the configured loader model and constructs a detached submission
with the computed Ed25519 account on discriminant 369. The [payment
proof](NativeOwnerPayment.lean) assigns distinct ledger labels to the
payer's identifier and a structurally valid multisignature vault ID. It
protects both accounts. It checks
the exact request and operation. The audit accepts this history if and
only if the account discriminant is 369. Replaying the transfer removes
the depleted payer's balance entry, credits one whole unit to the vault
and leaves supply at one whole unit. The simulated signing tools return
valid test signatures over the modeled messages, as checked separately
in `nativeEdChecked`. The `nativeRequestExample` proof also checks
the payload bytes and recomputes the transaction, HTTP and argument
digests. No transaction is sent.

This is an offline audit policy. SoraSwap does not impose it on delegated
accounts at runtime. The owner-only rule covers principal payments.
The following check additionally accounts for the handler's other writes.

## Complete handler traces

The generated `nativeRealization` theorem compares **every prefix of
the signed history** with any successful batch of the five modeled
handler forms. It starts with an approved public inventory, mapped
invocations, a passing owner-restricted permit audit, matching opening
quantities and specifications, a scale-safe state and the gross mint
budget. The full batch and the application journal can disagree. The
theorem gives the exact reason for rejection or a reconciled receipt.

1. [NativeHandlerSegments](NativeHandlerSegments.lean) locates each
   handler's own write in the trace of that execution. It retains the
   routing and grant witnesses, admission and settlement steps, and any
   later writes. Repeated equal events have distinct positions. Both
   ordinary and direct data-space registration are included.
2. [NativeAdmissions](NativeAdmissions.lean) proves that each mint and
   transfer has a live recipient at the moment of credit, including
   self-transfers. The recipient existed at opening or was created earlier
   with no intervening removal. For principal replay alone, the proof
   adds accounts admitted in the trace to the opening account table.
   It leaves balances, supplies and definitions unchanged.
3. [NativeEffectCheck](NativeEffectCheck.lean) replays the complete trace
   and compares the ordered principal list to the expected list. It also
   checks an independent gross debit limit for every account, definition
   and scope key. Checking only touched keys suffices because every other
   key's auxiliary debit is zero. On a successful handler batch, rejection
   means a first differing event, a missing or additional event, or a
   specific key exceeding its allowance.
4. [NativePosting](NativePosting.lean) separates gross debits, credits,
   burns and mints. Every prefix reconciles, even during settlement. A
   key's debit is funded before its own credit. A subsequent refund never
   reduces a gross charge. The model values each relocation at the balance
   immediately before it.
5. [NativeRealization](NativeRealization.lean) joins these results. For an
   accepted receipt, every principal position has both a native handler
   grant and a corresponding permit in the journal. The match uses the
   event and its position. It does not identify the native actor with the
   browser signer or authenticate a transaction ID. A protected principal
   debit identifies its prior browser release. A protected owner who was
   silent has gross debits at most the auxiliary allowance or an explicit
   digest collision. With zero allowance that bound is zero. With the
   separate spending audit, the selected mapped key's outgoing amounts at
   every physical event prefix stay within the request limits plus the
   auxiliary allowance. A self-transfer consumes zero request allowance.
   The auxiliary allowance counts gross debits.

For each key, the complete final amount plus auxiliary debits equals
the principal-only final amount plus auxiliary credits.
[NativeAuxiliary](NativeAuxiliary.lean) checks the program continuations
for all five handler forms. Auxiliary ledger writes can only move or burn
funds or create an account. Minted quantities exactly match the principal
list. The final supply plus any auxiliary burns equals the principal-only
final supply. A limit on auxiliary debits is a policy input. The proof
does not determine which fees a user intended to authorize.

The generated `nativeSignedCheck` theorem uses
[one executable decision](NativeSignedCheck.lean) for the owner-restricted
permit audit and complete receipt. It computes the expected journal from
the permit table. Its [privacy result](PRIVACY.md#native-receipt-privacy)
covers successes and refusals.

The generated [`nativeExact`](NativeExact.lean) theorem specializes the
joint check to zero auxiliary debit limits for every key. Acceptance
then guarantees the complete handler execution matches the application's
closing quantities and specifications. Even outside the mapped keys,
amounts, supplies, specifications, gross debits and gross credits match
the principal replay. Account creation and physical storage of zero-valued
entries remain separate. For a receipt accepted under a larger limit,
the zero-limit check succeeds exactly when all gross debits agree.

### Direct execution by the owner

Some wallets require the native handler actor to be the same account
that signed the request. The optional [`nativeDirect`](NativeDirect.lean)
theorem adds this requirement to the zero-limit check. The host supplies
an actor for each [handler execution](NativeActors.lean). For each
positive transfer or burn from a protected key, including a self-transfer,
the actor must equal the payer and the account derived from the credential
that released the request. The receipt also supplies the applicable
native privilege at handler entry. The actor restriction leaves unprotected
vaults free to delegate. It does not authenticate the supplied actor data.

The generated [`nativeDirectExample`](NativeDirectExample.lean) compares
two successful transfers of the same unit. The payer executes one.
The vault executes the other with an explicit [transfer permission](NativeDelegatedPayment.lean)
for the payer's key. Without this grant the delegated execution fails.
The successful handlers have identical opening and closing ledgers and
ledger events. Their authority observations differ. The stricter decision
accepts exactly the payer's account on discriminant 369.

### Concrete handler examples

| Kernel-checked execution | Result |
| --- | --- |
| [Signed reserve payment](NativeHandlerReceipt.lean) | The browser example and the [transfer handler](NativeHandlerPayment.lean) reach the same final ledger. The generated `nativeSignedExample` accepts exactly discriminant 369. A duplicated payment, altered destination, wrong amount and unbudgeted round trip fail the receipt check. |
| [Implicit recipient](NativeHandlerFee.lean) | The payer starts with two units. The handler burns one for admission, creates the account and transfers one. The separate fee allowance must cover at least one unit. One atom less fails. |
| [Issuance and burn](NativeHandlerIssuance.lean) | An ordinary domain owner registers the definition. One mint, one transfer and a full burn return supply to zero. Repeated registration and a second mint fail, including after the burn. The fixture interprets registration tag 1 as one available mint. |

These executions use synthetic worlds. The host must supply complete,
authentic executions, observations, resolved keys, permits and limits.
The check cannot infer handler boundaries from a flat list alone.
The ledger-level examples above choose a separate family state for
each handler. The following proofs carry that state through the calls.

## Escrow accounts in ordinary calls

[NativeEscrowGuards](NativeEscrowGuards.lean) follows Iroha's
transfer, mint and burn guards through account resolution. Transfers
check the post-admission world. The [frame proof](NativeMintFrame.lean)
keeps the list of SCCP escrow accounts fixed through admission,
including any embedded fee, and through later numeric operations.
[NativeEscrowChain](NativeEscrowChain.lean) extends the result through
registrations and cache resets. Under this schedule, inserting a batch
that names a listed account in a prohibited call adds a failed receipt
with no committed calls. The final store agrees with the schedule
that omits that batch. A different error can occur earlier in the batch.

The generated [nativeEscrowProof](NativeEscrowProof.lean) theorem uses
the signed compact audit. For each listed account the application
journal has zero gross debits and credits at every mapped balance.
[NativeEscrowLedger](NativeEscrowLedger.lean) also covers every split
of the physical log, including splits inside one handler. Both sides
have zero gross flows at **every** native key of those accounts. Amounts
remain fixed. A stored zero can still differ from an absent entry.
`Fixed.stored` gives the exact rule for that distinction.

This last result requires the physical report locating all positive
movements at principal calls. The principal exclusion alone cannot
bound unrelated fees or maintenance. The schedule models a fixed route
table for the interval. Re-establish it at a governance change. See
[the bridge consequence](BRIDGE_REGISTRY.md#ordinary-payments-and-registered-escrows)
and the [wallet release model](PRIVACY.md#statements-for-route-accounts).

## Linked handlers and mint limits

[NativeProgram](NativeProgram.lean) uses each successful Iroha handler's
output as the next input. A step retains the actual request, actor,
posting, ledger writes and authorization on the entry world. Numeric
operations use the live mint policy. Registration first runs the
ordinary or data-space registry handler, then [installs](NativeProgram.lean)
the new policy, route, owner and transparent mode in the numeric family.
This adapter models a handoff between two typed Iroha worlds. The registry
record describes creation. It is not a second live mint counter.

[Registration](NativeRegistration.lean) proves unique encodings of the
scale and mintability words, including the 64-bit tag and payload
operations and the nonzero 32-bit limit. A scale of 28 and a one-time
grant require words 29 and 1. A limited grant for one call uses word 7.
They permit the same first mint but represent different grants.
`check_native_registration.py` checks selected SALE, compiler, host, Rust
and Lean definitions against reviewed source digests. The optional
`--data-model` probe compares the Lean and Rust results on 171 inputs.
It depends on the selected compiled library and its dependencies.

[NativeMintFrame](NativeMintFrame.lean) follows the policy and its two
cache levels through admission, fees, settlement and the final posting.
[NativeBudget](NativeBudget.lean) counts **mint instructions** in the full
trace, regardless of quantity. For an existing finite grant, the closing
count plus successful mint calls equals the opening count. For a new
definition the same equation starts at the decoded registration. Unlimited
grants remain unlimited. A burn changes supply without restoring a grant.

| Checked statement | What the model establishes |
| --- | --- |
| [`nativePolicy`](NativePolicy.lean) | Given matching initial asset state and live policies, the strict signed receipt check preserves balances, supplies, specifications and policy agreement. It checks words 29 and 1 for registrations. Protected debits require the signer, actor and applicable privilege on that call's entry state. |
| [`nativeSchedule`](NativeCommit.lean) | In a fixed execution context a failed batch retains its error and restores the whole opening store. Only successful calls enter the ordered history. |
| [`nativeRestart`](NativeRestart.lean) | Clearing the transaction-local mint cache and last lookup before each batch preserves the live budget. Signed checks and accounting also apply to these histories. Other execution context stays fixed. |
| [`nativeDisclosure`](NativeDisclosure.lean) | A [finite local receipt](PRIVACY.md#a-smaller-offline-receipt) preserves the decision without transferring either full ledger, host admission functions or signing secrets to the checker. |
| [`nativePhysical`](NativePhysical.lean) | Each positive payment, burn, mint and definition at its actual ledger offset has a signed request, exact admitted instruction and authorized public origin. This holds under the strict signed check with zero auxiliary debit allowances. |
| [`nativeStorage`](NativeStorage.lean) | The local opening ledger and the reduced receipt reconstruct every closing balance row, specification, supply and account-presence flag. |
| [`nativePath`](NativePath.lean) | A local check and the reduced receipt recover the ordered public path of every committed invocation and a possible source site for each retained event. The [signed reserve example](NativePathExample.lean) also reconstructs the closing ledger. |
| [`nativeCompact`](NativeCompactResult.lean) | Under the linked execution assumptions, the host can reconstruct the exact closing ledger from its opening ledger and the approved [compact record](PRIVACY.md#compact-ledger-replay). |
| [`nativeInspection`](NativeInspection.lean) | A standalone check characterizes the supplied record's read set, path conformance, replayability and zero auxiliary debits. It cannot establish completeness or the identity of the signer. |
| [`nativeFocus`](NativeFocus.lean) | For a fixed full history, omitting releases and exposure notices for keys unused by any invocation preserves the entire compact output. |
| [SALE](NativeSale.lean) | For a successful projected creation with matching principal order, a scale-28 layout and one-time grant, the only issuance events are the definition and exact factory mint. The definition remains closed across subsequent successful calls, failures and cache resets. |

[Physical trace projection](NativePhysicalTrace.lean) discards account
presence changes and zero-quantity transfers, mints and burns. It retains
registrations, retirements and relocations. Under the strict check the
result equals the entire committed application journal in order. This
excludes extra positive fees in this lane. Use the separate auxiliary
accounting for a receipt that authorizes fees.

For each retained event, the proof locates the native call, its actual
entry and exit worlds, and both sides of the corresponding application
instruction. Even two transfers of the same amount between the same
accounts retain distinct positions. The browser delivery precedes the
invocation. Its credential has no modeled key disclosure at any history
cut. Nonempty committed invocations use distinct signing messages per
credential. Several instructions in one invocation can share its permit.
The generated `nativeReserveOrigin` theorem checks the reserve payment
through this entire path.

An absent entry and a stored zero have the same numeric amount.
[Stored balances](NativeStored.lean) tracks the difference at each event.
A zero transfer between distinct keys can remove the source row and
create a destination row. A transfer to the same key keeps its row.
The proof covers Iroha's ledger events, including relocation and
retirement. Those two events cannot occur in an accepted strict trace.

[Local reconstruction](NativeStorage.lean) replays the permitted operations
with admitted recipients, then uses the physical events to recover the
zero-valued entries. If an uncorrected principal entry differs from the
physical entry, both amounts are zero and a zero-quantity event touched
the key. The result is equality of the full Iroha `Ledger` structure.
The separate numeric family, permissions and registry metadata are
outside that structure. Local reconstruction requires the original
ledger to preserve unrelated state. The receipt checker itself needs
only the projected readings.

The [linked examples](NativeProgramExample.lean) cover malformed words,
one and two permitted mints, full burn, rollback and retry. A
[signed reserve payment](NativePolicyExample.lean) exercises the check on
a generated origin. The [synthetic sale](NativeSale.lean) has one unit
and no treasury surplus. The separate burn and retry tests use extra
handler calls outside the factory entrypoint.

These results require faithful request, domain, account, asset and scope
resolution, complete execution data and the specified transaction
boundaries. The fixed-context lane starts with coherent mint caches.
A registry record alone does not authenticate those inputs. The proofs
do not establish equivalence of the adapter or rollback model to Rust
storage, compiler and IVM execution, cryptographic primitives or a
deployed node.

## Registered C10 histories

The [offline journal check](SoraSwap/CodeC10PrincipalDisclosure.lean)
covers the four principal operation types. Given a reviewed source
journal and its aligned, complete guest tree, it compares the concrete
requests with all journal operations in order. It checks the resolved
account and asset names, the queue and
the [captured operand bytes](PRIVACY.md#direct-asset-operations).
The native payment proofs below have additional premises.

The [combined receipt check](CODE_C10.md#matching-the-operand-capture-to-a-native-receipt)
uses that same guest tree to match each operand row to the signed
call, charged host instruction and ranked native event. Its
[account policy](PRIVACY.md#account-operands-in-receipt-output)
derives protected payment identities from the operation list, including
both endpoints of a transfer. The comparison of successful responses
fixes the public effects and presentation, while allowing different
signer histories and private credential inputs.

[The payment theorem](NativeC10Package.lean) turns a successful checked
call into a receipt. [The history theorem](NativeC10Operations.lean)
uses a sequence of such receipts with a common network, signer directory,
layout and protected accounts. It classifies each physical event in order.

- Every principal registration, mint, burn and transfer has a position
  in a posted batch, a browser approval, an amount or computation rule
  and an identified deployed writer. The [signer proof](NativeC10HistoryApproval.lean)
  joins the specific ticket to the combined output check.
- Other ledger events must be a move, burn or account activation. At
  [every physical prefix](NativeC10Conservation.lean), even inside a
  handler, all minted quantities and visible definition changes come
  from principal operations. Closing supply differs from application
  supply by the recorded auxiliary burns. A protected balance includes
  all auxiliary credits and cannot incur auxiliary debits. With no
  auxiliary debits anywhere, the closing balances, supply and visible
  definitions match the application state exactly.
- [Mint budgets](NativeC10Issuance.lean) count successful mint
  instructions over the complete trace. An existing finite budget loses
  one use per mint. A definition installed through this route permits at
  most one later mint, including across calls and after a burn.

The [signing-vector replay](CODE_C10.md#replay-public-signing-vectors)
instantiates `paymentReceipts` and `assetHistories` against the same
compiled bundle. See [delegated payments](CODE_C10.md#delegated-payments)
for the required evidence, grant modes and trust assumptions.

## Reading the evidence

[MarginRecipient](SoraSwap/MarginRecipient.lean) tests the meaning of the
owner balance equation in the perpetuals model. Hold the profit, deposit
and cash change fixed. For a successful margin calculation with a negative
margin delta, backed reserves, sufficient locked margin and distinct owner
and custody, the committed balance meets that equation if and only if the
ledger admits the exact withdrawal to the owner. Neither omitting the
payment nor paying a different account can satisfy it. The theorem uses
the model's payment sequence and 28-place scaling.

[Twenty-two routine negative controls](../scripts/check_asset_mutations.py) change or duplicate a payment
in a temporary copy of a contract and require verification to fail at
the caller's balance postcondition. The optional `--include-n3x-overlap`
case adds a second USDT charge only when USDT and N3X coincide and
requires the final N3X vault balance check to fail. The ordinary Lean
audit always checks [`rejects_double_charge`](SoraSwap/N3xPublicExamples.lean)
for arbitrary positive charges and overlapping identifiers.
An unknown result is a failure to certify, without a verified counterexample.
A change that always aborts can still satisfy every success postcondition.
The optional `--include-perps` check redirects the released margin to
`PerpsOwner`. In the local trial 673 claims were proved and the position
owner's final balance claim was unknown. This control is separate from
the Lean proof of the recipient requirement.

The [referral tests](../tests/test_referral_execution.py) also check the
executable statements to reject a payout redirected back to the treasury.

In the strict check, [ComparedImages](SoraSwap/ComparedImages.lean) requires each compared binary and every direct and indirect import to match the corresponding local artifact byte for byte.

The table uses the [call graph](../scripts/check_asset_access.py) and the two inventories above. For each asset call, following all local and imported edges reaches the functions containing the ledger operations. Both arms of branches count. This is a static inventory, so a path can count even if its guard always rejects it. The [proof driver](../scripts/verify_contract_proofs.py) requires a nonempty source proof unit for every function with a direct write. Run `make verify-lean` for the source and model checks and `make verify-lean-bytecode` for the compiled comparison.

[Journal replay](SoraSwap/AssetReplay.lean) requires a complete account of the modeled principal operations and atomic execution. Host admission, address and account resolution, faithful execution of the models and the actual contents of deployed state remain assumptions. A valid signature alone does not establish consent to every debit. See [signing and data disclosure](PRIVACY.md), [effect permits](EFFECT_AUDIT.md) and the [full proof scope](README.md) for the precise boundaries.

The [joint bridge proof](NativeSettlement.lean) establishes the conditions for at most one positive release across both payment models. A positive native release after submission or retry and a local inbound for the same burn pass the joint audit exactly when the vault retires the lock without a second transfer. The audit counts a native release in any asset. The amount comparison assumes that the native route pays XOR. Replay checks within each payer alone are insufficient. Single settlement in production still requires a governed binding between the vault and the native SCCP escrow.

[Batch reconciliation](BRIDGE_REGISTRY.md#reconciling-native-releases)
compares each selected native escrow debit to an approved retirement.
For each key the decrease in local reserves equals the sum of the
observed debits, including fees, provided that every approved route pays
XOR. The interval check below rejects any other route. The [C10 execution proof](CODE_C10.md#bridge-retirement-path)
checks the signed recipient and excludes principal service calls throughout
the retirement under the stated directory, memory and host assumptions.
The [storage review](CODE_C10.md#bridge-storage-and-replay) checks all
25 reads against a pre-call root and derives the exact two-record
overlay. A separate check of two later proofs confirms those cells and
the retained marker excludes a second reviewed retirement for that
message. These checks cover the local vault retirement branch.
The [full interval check](BRIDGE_REGISTRY.md#vault-coverage-at-every-step)
requires the same asset and balance partition for the approved vault and
the actual paying escrow. The [restart proof](BRIDGE_REGISTRY.md#returning-to-signed-operations)
restores ledger and reserve invariants at every observed prefix given
the stated inventory, coverage and frame conditions.
Completeness of the observed releases, durable state correspondence,
checkpoint persistence and atomic cross-system enforcement remain open.

## Certified asset tables

[KeyedJournal.certified](SoraSwap/KeyedJournal.lean) connects signed,
approved principal effects to [the selected block](CODE_C10.md#certified-keyed-state).
For each successful nonempty batch, the check requires a distinct
transaction payload, the matching signature and a strictly increasing
authenticated Network input index. A failed batch contributes no
principal operations. This check covers only the selected transactions.
For blocks with no other inputs or outputs, the [complete check](CODE_C10.md#blocks-containing-only-audited-transactions)
requires an exact match at every position in both commitments.

[KeyedAccounting](SoraSwap/KeyedAccounting.lean) reconciles the signed
journal against complete `world.assets` and `world.asset_definitions`
tables at both execution boundaries. For each touched asset it checks
every account partition in the supplied directory, supply and minting
policy. Given opening backing, the sum of the balances equals the
decoded supply at each boundary. The journal explains the balance
changes by credits and debits and the supply changes by mint and burn.

[KeyedAssets](SoraSwap/KeyedAssets.lean) checks raw rows as well as
amounts. A transfer selects both wallets. Mint and burn each select one
wallet and the definition. Registration selects only the definition.
Every other row is byte-identical. If the journal is empty both tables
are unchanged.

[Quantities](SoraSwap/KeyedQuantity.lean) use canonical nonnegative bare
numeric encodings with up to 64 mantissa bytes and scale 0 through 28.
One ledger unit is 10⁻²⁸. An absent balance counts as zero. A malformed
present value fails the check. [Definitions](SoraSwap/KeyedDefinition.lean)
must re-encode exactly as 13 fields, match the selected identifier and
have a recognized scope. Existing definitions preserve all 11 fields
outside mintability and supply. Unlimited, once and closed minting are
supported. The token-limited variant is rejected.

The directory must cover all relevant partitions and supply the correct
native keys. The audit checks uniqueness among the selected keys. The
owner must validate new registration metadata, permissions and policy.
The ledger model needs a complete capture, adequate inputs and an
independent permit source. Fees or unrelated operations that change the
tables require separate accounting. Endpoint equality cannot rule out
unobserved intermediate changes or establish their cause.

## Event accounting

The [certified event proof](CODE_C10.md#certified-asset-events) recovers
gross operations even when the opening and closing balances agree.
[AssetEmission](SoraSwap/AssetEmission.lean) compares these records in
order. Each row uses the approved definition domain, including its
absence for an unscoped event.

| Operation | Required events |
| --- | --- |
| Transfer | Remove from the exact source, add to the destination and name both in the transfer event. All three amounts agree. |
| Mint | Publish the increased supply, then add to the target. A one-time mint also identifies the authority, quantity and definition that closed. |
| Burn | Publish the decreased supply, then remove from the source. |
| Register once | Create the approved definition with zero supply and one-time mintability. |

A credit into a missing wallet first creates the physical balance with
zero quantity. An existing stored zero is distinct from absence. A full
debit removes the source. The audit tracks presence through the journal
and requires the final physical rows to agree. For mint and burn, the
event can name the requested identifier while the ledger uses a resolved
balance partition. The supplied resolution must take that identifier
to the audited wallet. Registration compares the full authorized event
and accounts for the stored definition's absent alias. Persistence of
the separate alias index still requires evidence.

[EventRecovery](SoraSwap/EventRecovery.lean) counts the paired transfer
records as one movement. [EventIdentity](SoraSwap/EventIdentity.lean)
checks the reverse directory on the selected assets and wallets before
recovering the ordered operations. The reverse lookup, registration
template, minting authority and policy must come from independent
sources. The proof covers the modeled transparent quantity operations.
Unsupported asset or definition variants, independent batch receipts
in the asset event stream and additional fee movements cannot be silently
discarded. Network fees and other native effects require separate
accounting.

[Examples](SoraSwap/EventChecks.lean) exercise all four operation kinds,
including a newly registered asset followed by issuance, transfer and a
full burn. Two opposite transfers restore both balances. Dropping,
repeating or swapping the event groups still fails.

## Transaction quantity accounting

[QuantityChain](SoraSwap/QuantityChain.lean) advances the ledger through
successful nonempty principal batches. Failed local attempts leave no
committed prefix. The [strict profile](CODE_C10.md#transaction-quantity-evidence)
requires every Network input and typed output to match one such batch.
The ordered execution inventory includes entries with no quantity effects.
Only nonempty tapes have statement indices. Each tape starts at effect
ordinal zero.

| Operation | Required evidence in addition to events and keyed balances |
| --- | --- |
| Transfer | Both scoped wallet keys, one definition and incarnation, a funded debit and a matching credit. A self-transfer credits the intermediate debited balance. |
| Mint | The resolved wallet and supply both increase by the exact positive quantity. The existing ledger rule closes one-time issuance. |
| Burn | The resolved wallet and supply both decrease by the exact funded quantity. Reaching zero does not retire the definition. |
| Register once | The incarnation key was absent and the installed value equals the native derivation for the network, binary asset ID, registration header, execution identity and lifecycle ordinal. No quantity effect is consumed. |

[QuantityTape.covered](SoraSwap/QuantityTape.lean) accounts for every
original, including repeated payments, against the approved operations.
The same intermediate ledger is used for the corresponding event group.
[QuantityLifecycle.checked](SoraSwap/QuantityLifecycle.lean) proves that
the complete incarnation table stays byte-identical outside registration
keys. The uniqueness argument for a registration requires hash binding
on the two compared frames. It does not establish persistence of aliases
or prove that native execution recorded every state mutation.

[Native examples](SoraSwap/QuantityVectors.lean) use synthetic plans to
check the field mapping and arithmetic. [Negative cases](SoraSwap/QuantityChecks.lean)
include swapped authorization contexts for equal self-transfers, a missing
entry, a stale incarnation, incorrect intermediate supply and a different
registration execution. They exercise parts of the checker without a
live certificate.

## Ordinary principal operations

[PurposeExecution](SoraSwap/PurposeExecution.lean) tracks batch, host,
monetary and lifecycle positions. The batch index counts successful nonempty signed calls.
The host index counts every operation in the call. The effect ordinal
only counts transfers, mints and burns. Registration advances its own
lifecycle ordinal. The checker replays registration before testing the
policy of the next operation.

| Operation | Additional check in the contract profile |
| --- | --- |
| Direct transfer | The ordered source, destination and positive amount match both the approved instruction and the balance legs. Each self-transfer still consumes its own effect. |
| Mint | The recipient, positive amount, mint flag and subject agree. Closing a once-mintable definition also binds the event issuer to that minting subject. |
| Burn | The charged wallet, positive amount, burn flag and subject agree. |
| Register once | The definition was absent. The registration and stored definition both name the executing subject in the owner field. No payment ordinal is consumed. |

The minting authority can differ from the registration owner. A trusted
directory must validate delegated permissions. The [queue theorem](SoraSwap/PurposeRetention.lean)
adds the selected machine write and exact retained item given execution
evidence. Read the [authorization assumptions](CODE_C10.md#ordinary-authorization)
before applying it. A principal transfer proof alone cannot establish
the business rule that selected a price, route, payout or counterparty.

## Native contract grants

The [joint review](CODE_C10.md#native-contract-grants) derives the
executing account from the last verified frame. The same signed call,
operation index and ordered evidence must agree across both reviews.

| Operation | Additional property in the strict profile |
| --- | --- |
| Direct transfer | Both global wallets decode to the expected accounts and definition. A protected debit needs the root caller's wallet and the executing subject's exact transfer grant. A self-transfer still charges the full amount. |
| Mint | The global recipient agrees with the ledger. The entry caller has the instance `AssetOps` grant at both instruction boundaries. A closing mint binds the issuer to this subject. |
| Burn | The entry caller has the instance `AssetOps` grant at both boundaries. A protected debit also needs the root caller's wallet and the executing subject's exact burn grant. |
| Register once | The registered owner is the executing subject. The entry caller has the instance `AssetOps` grant at both boundaries. Registration consumes a lifecycle record. |

[GrantWallet](SoraSwap/GrantWallet.lean) checks the complete encoding
including scope. [GrantDebit.protection](C10GrantDebit.lean) identifies
the distinct executing account and its direct or assigned-role token
immediately before the handler runs. [GrantDebit.payload](C10GrantDebit.lean)
proves the token name and its two numeric fields and reconstructs the
physical definition key from the second field. [GrantLayout](C10GrantLayout.lean)
checks the global policy at both available endpoints and the physical
key even for registration. Protection includes the signed
caller and accounts in the configured protected set. This profile
excludes scoped wallets and native batch instructions. Business rules
for prices, payouts and destinations and the completeness of the
protected population remain independent obligations.

## Registration and payment order

For a complete signed cut after genesis, the [lifecycle replay](CODE_C10.md#registration-history)
checks how each physical definition entered the inventory. It excludes
retirement and replacement.

| Evidence | Checked conclusion |
| --- | --- |
| Opening definition | The opening token remains present and unchanged. The definition cannot be registered again. |
| New closing definition or incarnation | A unique authorized registration explains the new record and its owner. |
| Register followed by mint | The mint uses the token derived at the earlier registration, including within one signed call. |
| Transfer, mint or burn | The token is live before the operation and survives through closing. A later registration cannot justify a prior spend. |
| Complete closing inventory | The replayed incarnation image agrees at every key, including keys untouched by the principal journal. |

[LifeHistory](SoraSwap/LifeHistory.lean) distinguishes the host,
registration, shared lifecycle and payment indices. [LifeOnce](SoraSwap/LifeOnce.lean)
proves uniqueness without a global assumption that token digests never
collide. [LifeWallet](SoraSwap/LifeWallet.lean) retains both occurrences
of a self-transfer wallet. The proofs depend on authenticated execution
and exact correspondence of the private capture to the signed cut.

## Exported operations

[ExportWriter](C10ExportWriter.lean) and the [private reader](CODE_C10.md#private-reader-export)
connect a complete authenticated block to signed calls and ordered
native writer paths. The two monetary directions cover every original
effect and every successful signed monetary step in the reviewed history.
The host position includes registrations. The payment index skips them.

| Operation | Additional conclusion for the verified export |
| --- | --- |
| Transfer | The executing subject and instruction context explain the original transfer. A disclosed debit has exact authorization even on a self-transfer. |
| Mint | The live incarnation and grant path identify the writer. An issuance close uses the registered issuer. |
| Burn | The signed step and original effect use the same writer, authorization context and live token. |
| Register once | A signed step installs the once policy. Its executed writer owns the registration and closing definition. Its birth has an ordered lifecycle position. |

The [writer correspondence](CODE_C10.md#native-writer-correspondence)
ties those bytes to the input of the native writer.
[EmissionOperations](C10EmissionOperations.lean) checks the D7 call
and terminal grant in the same typed transaction. For a signed mint,
transfer or burn, the host index selects the original path and the
monetary ordinal selects the corresponding quantity effect. The
registration proof recovers the native writer, both live instance
grants, the installed policy and the closing owner. Unsupported
historical variants prevent a successful write.

The [receipt proof](CODE_C10.md#complete-receipt-selection) checks every
selected input against the corresponding typed output and D7 call.
Every call has exactly one original transaction at that index, including
a call without a quantity statement. The same transaction can contain
multiple operations. Its host positions and payment ordinals still
distinguish those operations.

These are conditional results for the strict signed profile. They require
trusted historical input, the reviewed contract mapping, a backed initial
ledger and a tracked execution. They do not extend the profile to unknown
entry kinds, retirement, replacement or independent SCCP settlement.
