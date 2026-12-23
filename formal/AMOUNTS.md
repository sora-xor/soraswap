# Amount coverage

[AmountCoverage.verified](SoraSwap/AmountCoverage.lean) classifies 168 static
write sites under the 87 public asset writers. A registration has no amount.
The other 167 sites each have one quantity. The counts expand calls to
helpers and imported writers before unrolling loops. Both sides of a branch
can contribute a site even when only one side can run.

| Class | Sites | Evidence needed for a particular payment |
| --- | ---: | --- |
| Registration | 1 | No quantity field |
| Direct | 52 | Exact signed `quantity` field forwarded to the write |
| Swap | 24 | DLMM quote for a top-level pool or router swap |
| Hub | 7 | n3x quote for a top-level deposit, burn or fee claim |
| Product | 84 | Replay in the applicable product model |

The 31 swap and hub sites exclude direct references. For example, a routed
swap's input can be both a signed field and part of the recomputed plan. It
counts once in the direct row. A TWAMM tick can invoke the router internally.
Its public root is the tick, so the hook replay must account for the nested
amounts. All 84 product sites are transfers and span 48 roots.

Of the 87 writers, 30 use only direct quantities, eight have both direct and
computed quantities, and 49 have only computed quantities. These counts
describe the source paths, independent of call frequency.

## How the classification is checked

The inventory shares [the operand projection](SoraSwap/AssetOperandCoverage.lean).
It checks every original route site for a signature and a binding and compares
the projected writer list with the full signature list. This catches missing
rows even when a projection filters out failed lookups. The binding must
preserve the public root and operation kind.

For every binding, `source_spec` characterizes the class by equivalences.
`quantity_iff` identifies the unique slot name `amount` for a transfer,
mint or burn. `direct_iff` recovers the precise
[forwarding relation](SoraSwap/AssetOperands.lean) from the projected
parameter list. The certificate checks that the linked field is a declared
quantity. For the other amounts the selector uses the actual
[swap](SoraSwap/SwapIntent.lean) and [hub](SoraSwap/N3xIntent.lean) route
lookups on the **public root**. The product class requires both lookups to
miss and the direct link to be absent.

## Checks on the 84 product transfers

[AmountBindingCoverage](SoraSwap/AmountBindingCoverage.lean) traverses the
original site lists. The generated `calculationsChecked` theorem checks the
following counts by kernel reduction, including zero failed classifications.
For any approved line classified as a product transfer, `enforced` derives
one of the following checks without assuming that a resolver succeeded.

| Sites | Source of the amount | Evidence in an accepted approval |
| ---: | --- | --- |
| 36 | [Map expressions](AMOUNT_READS.md) | 29 single reads, three differences and four scheduled input slices |
| 13 | [Signed fields, scalars and fees](SoraSwap/AmountFormula.lean) | One listing fee, four integer deposits, two full settlements, two sale accounting expressions, two solver legs and two option premiums |
| 3 | [Accruals](AMOUNT_ACCRUAL.md) | Farm reward, margin seizure and vested allocation |
| 7 | [Perpetuals](AMOUNT_PERPS.md) | Funding claim, position close, two modification legs and three liquidation legs |
| 13 | [Pool, options and auction](SoraSwap/AmountMarket.lean) | Two reserve withdrawals, two fee payments, five exercise branches and four auction settlement records |
| 12 | [Nested TWAMM payments](SoraSwap/AmountRoute.lean) | Four pool inputs, four pool outputs and four router outputs |

The first 72 sites compare the proposed quantity with an independent
evaluation for that line. The last 12 participate in four-leg routes
with the four input slices in the first row. A route must move the full
input from hook to router to pool and the same output from pool to router
to hook. The assets differ and a completed group leaves the router's
balance unchanged in every asset. The [TWAMM replay](SoraSwap/TwammPosted.lean)
checks the independent pool price. Matching the two output legs alone
would permit an incorrect price on both.

[AmountArithmetic](SoraSwap/AmountArithmetic.lean) checks conservation in
the additive direction. For example, reserved supply plus withdrawn
inventory equals the original claim and seed inventories. Perpetuals
deposits convert positive signed integers to units of `10^-28`. The two
withdrawals that require full settlement also check the available pool
balance. Option premiums round the base and then the bump on that base.
Both floors have a lower and strict upper bound one asset tick apart.
Pool fee collection first accrues shares times growth since the last
checkpoint, then rounds to the settlement tick. The residual is strictly
smaller than that tick. Exercise pays the lesser of desired payout and
locked collateral. At an outperformance spread of at least 10,000 basis
points the desired payout is the whole lock.

[AmountConsistency](SoraSwap/AmountConsistency.lean) checks an entire
`fill_intent` operation list. Every input leg must use the same intent ID,
escrowed amount, fee rate, asset and precision. The fee and net sum to the
escrowed amount. Zero legs are omitted and a self-fill omits the output
transfer. A different observed rate that happens to yield the same rounded
fee fails. [Examples](SoraSwap/AmountConsistencyExamples.lean) include a
solver who is also the fee recipient.

### What the verifier reads

The supplied resolver indexes a computation by ticket, contract address
and zero-based payment position. `observed` supplies scalar and scan data.
`amountAt` also takes the state name and a typed key. Only a confirmed
absence can invoke a map default. Quantities use 28 decimal places in
the model. For a scale `s ≤ 28` one asset tick is `10^(28-s)` such units.

Use the **source read for this payment**. For a forwarded value this may
precede the transfer by several calls. Position projections such as
`Positions.shares` and `Positions.bin` use the same position ID.
`BinFeePotBase.0` and `.1` are the pot and growth components keyed by
the selected bin, and likewise for quote. Pool reads precede the position
update. Auction settlement reads the four output and refund fields
**after** the order was updated. These fields bind the transfers to the
recorded results. [AuctionPosted](SoraSwap/AuctionPosted.lean) separately
replays clearing and settlement.

Run `python3 scripts/amount_maps.py` to compare the generated map rules
with the current sources. Review changes before regenerating with
`python3 scripts/amount_maps.py --write`. The continuity check also
compares the arithmetic and conditional helper bodies with the reviewed
Kotodama text. Those comparisons detect drift. They do not prove a
semantics-preserving translation. The [alignment examples](SoraSwap/AmountExamples.lean)
include missing reads, a one-unit surplus change, saturated exercise, scale
errors and mismatched TWAMM payments.

## Evidence by contract

The following breakdown attributes every nested site to its public caller.
The kernel checks the aggregate counts above. These rows help locate the
individual [product replay checks](EFFECT_AUDIT.md#state-continuity).

| Public contract | Direct | Swap or hub | Product | Replay module |
| --- | ---: | ---: | ---: | --- |
| `batch_amm.epoch_auction` | 1 | 0 | 6 | [AuctionPosted](SoraSwap/AuctionPosted.lean) |
| `bridge.sccp_bridge` | 4 | 0 | 1 | [BridgePosted](SoraSwap/BridgePosted.lean) |
| `cover.policy_manager` | 3 | 0 | 2 | [CoverPosted](SoraSwap/CoverPosted.lean) |
| `dlmm.dlmm_pool` | 6 | 6 | 4 | [LiquidityPosted](SoraSwap/LiquidityPosted.lean) and [SwapPosted](SoraSwap/SwapPosted.lean) |
| `dlmm.dlmm_router` | 6 | 18 | 0 | [SwapPosted](SoraSwap/SwapPosted.lean) |
| `dlmm_hooks.hook_manager` | 1 | 0 | 19 | [TwammPosted](SoraSwap/TwammPosted.lean) |
| `escrow.conditional_escrow` | 1 | 0 | 4 | [EscrowPosted](SoraSwap/EscrowPosted.lean) |
| `farms.farm` | 3 | 0 | 1 | [FarmPosted](SoraSwap/FarmPosted.lean) |
| `intents.settlement_router` | 2 | 0 | 3 | [EscrowPosted](SoraSwap/EscrowPosted.lean) |
| `launchpad.liquidity_executor` | 4 | 0 | 0 | [SeedPosted](SoraSwap/SeedPosted.lean) |
| `launchpad.sale_factory` | 5 | 0 | 14 | [SalePosted](SoraSwap/SalePosted.lean) and [SeedPosted](SoraSwap/SeedPosted.lean) |
| `margin.portfolio_margin` | 2 | 0 | 1 | [MarginPosted](SoraSwap/MarginPosted.lean) |
| `n3x.n3x_hub` | 4 | 7 | 0 | [N3xContinuity](SoraSwap/N3xContinuity.lean) |
| `operators.registry` | 2 | 0 | 2 | [OperatorPosted](SoraSwap/OperatorPosted.lean) |
| `options.factory` | 3 | 0 | 9 | [OptionsPosted](SoraSwap/OptionsPosted.lean) |
| `perps.perps_engine` | 0 | 0 | 13 | [PerpsPosted](SoraSwap/PerpsPosted.lean) |
| `referral.registry` | 1 | 0 | 1 | [ReferralPosted](SoraSwap/ReferralPosted.lean) |
| `rwa.market` | 1 | 0 | 3 | [RedemptionPosted](SoraSwap/RedemptionPosted.lean) |
| `vaults.manager` | 3 | 0 | 1 | [VaultPosted](SoraSwap/VaultPosted.lean) |
| **Total** | **52** | **31** | **84** | |

## Replay every committed call

The ordinary n3x continuity check admits unrelated payments when they
preserve the hub's balances and supply. This is useful when checking
the isolation of a single hub. To require product replay for every
payment, use the Lean function
[`NativeRecalculation.release`](NativeRecalculation.lean).
It retains the signed request, private key checks, spending policy and
ledger reconciliation of `NativeRequest.release`. It also checks every
interval from its actual opening ledger. In a hub interval each posted
batch must have an n3x route. Other intervals retain the corresponding
product's admission rules. A history spanning several products needs
an appropriate interval and opening state for each.

The generated `nativeRecalculation` theorem applies under the original
receipt assumptions. It proves the following for every accepted history.

1. Every nonempty, committed invocation has an occurrence in a particular
   block, even when the same request or payment recurs. Its opening ledger
   follows from the preceding committed steps.
2. [The product proof](NativeProductScope.lean) replays the committed
   prefix from the supplied product state, applies one of 18 product
   transitions to the entire ordered batch, and replays the suffix.
   For a hub payment, `NativeProductScope.priced` recovers the n3x quote and equality of the
   planned and actual operation lists. An isolation-only result cannot
   satisfy that proof.
3. Each retained principal event has the original signed receipt and a
   position in the replayed batch. The exact operation at that position
   fixes the asset, accounts and quantity, with the same ledger states
   immediately before and after it.

[Examples](NativeRecalculationExample.lean) prove acceptance of the
signed reserve payment and rejection of the mixed n3x test history.
The `scope_eq` proof reduces the interval restriction to the names of posted
calls in hub intervals. A separate check, `NativeRecalculation.priced`,
compares every compiled approval line's asset scale with the native layout.
The `Calculated` witness keeps the global event rank, exact invocation,
operation prefix, approval line, product replay and quantity together.
These checks can change the observable acceptance bit.
For two linked histories with the prescribed body decoder, `disclosure`
proves that the outputs agree exactly when acceptance agrees and, on
success, the [recoverable histories](NativeCredentialPrivacy.lean) agree.
Those histories still contain ledger data. No new fields are released.
The stricter release is an executable Lean check. It is not a deployed
consensus rule or an additional console signing requirement.

## Scope of the result

The inventory establishes which evidence is required. A runtime proof for
a direct field also needs a valid signed ticket and a matched operation.
[NativeReview](NativeReview.lean) compares the ordered swap and hub plans
against the selected approvals using supplied snapshots. Product amounts
need the corresponding replay and its opening state, limits, identifiers,
time and external observations. For example, an approved perpetuals transfer
uses an integer conversion and can depend on the pool balance left by an
earlier transfer. A quoted approval alone fixes the number without deriving
that calculation.

A check confined to hub isolation can admit outside payments that leave the
hub untouched. It cannot by itself establish the other products' economics.
The inventory does not prove branch reachability, validate live observations,
or establish equivalence between every local Kotodama calculation and its
Lean model. Authentic, mutually consistent observations are an assumption
across repeated reads, including the components of a record and successive
loop iterations. The native scale check applies to compiled lines. The
independent product managers must still use the deployed scales, ticks
and controls. See also the [privacy guarantee](PRIVACY.md#indexed-payment-observations)
for observations outside the reviewed requests.

## Checking the supplied observations

[StateEvidence and StateCatalog](STORAGE_EVIDENCE.md) provide stronger
release checks. They replay physical point operations from one accumulated
state root. An indexed value must come from an earlier GET or confirmed
absence. Conflicting observations before the same payment reject the
decision. The catalog check also requires principal cells to stay stable
through the last payment. Binding the root and compared events to the exact
execution, authenticating host controls and identifying the source branch
remain external obligations.
