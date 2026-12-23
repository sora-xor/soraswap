# Exact permits for principal instructions

[EffectAudit.lean](SoraSwap/EffectAudit.lean) checks every nonempty
committed batch in one modeled history. A permit function takes a
credential ID and a complete HTTP request. It returns either no permit
or the exact ordered list of principal instructions that may commit.
The caller must supply this policy independently of the observed effects.

| Operation | Fields that must match |
| --- | --- |
| Register for one issuance | Asset definition |
| Mint | Asset definition, destination and amount |
| Transfer | Asset definition, source, destination and amount |
| Burn | Asset definition, source and amount |

Accounts include their balance partition. Amounts use integer ledger
units. A list comparison preserves both duplicates and order, including
self-transfers. Two orders with identical closing balances can have
different audit results.

## Acceptance

The admission function for each invocation runs against the state left
by earlier successes. A failed invocation rolls back its entire batch.
An empty success also consumes no permit. The [routing check](SIGNER_AUDIT.md)
still covers each tagged attempt. For every nonempty success the audit
requires all of the following.

* There is a tag and an exact match with the permitted instruction list.
* The signing credential is unexposed throughout the history. Every release
  of the corresponding message under that credential is a browser delivery
  of the exact request.
* The pair of credential ID and signing message is unique among committed
  nonempty batches. Another asset, recipient or action cannot restart the
  count.

The separate [spending audit](SPEND_AUDIT.md) can check a maximum when
the actual payout is unknown. The exact audit requires the entire principal
instruction list, including the recipient of each transfer.

## What Lean proves

`authorized` reconstructs the journal using the batch boundaries and
entrypoints of the successful calls and the **instructions from the permit
function**. It proves equality with the journal of the modeled execution.
`atCall` provides the original browser submission and its timing for each
qualifying occurrence. `distinct` excludes use of the same key and message
at two different positions.

The generated `effectAudit` theorem specializes `checked` to the repository
call graph. If the complete invocation sequence maps to that graph and the
audit accepts, every prefix has the following properties.

* Every committed instruction has the required operation kind, grant,
  source occurrence and signing evidence.
* Replaying the permitted instructions reproduces the closing ledger.
  The [ledger identities](SoraSwap/AssetHistory.lean) reconcile balances,
  supply, registration and issuance policy for every asset. A backed
  opening ledger remains backed.
* Later calls cannot excuse a bad prefix. A refusal can precede an admitted
  retry without spending a permit twice.

`independent` covers both verdicts. The [private replay inputs](SPEND_AUDIT.md#what-replay-needs)
can omit the signing contexts, detached exchanges and password events.
They still contain sensitive requests and host policies.

## Typed approvals

[AssetPermit](SoraSwap/AssetPermit.lean) supplies a concrete permit function
for the [writer signatures](ASSET_ARGUMENTS.md). Each approval pins a
credential index, whole HTTP request, destination, declared arguments
and ordered instruction templates. The book is an independent local
input. Changing the book can change what the user has authorized.

* `permits_iff` requires exactly one match on the key and request. No
  match, two identical records, or a malformed matching record all fail.
* The [typed instruction interpreter](SoraSwap/AssetInstruction.lean)
  resolves account, asset and quantity references in the declared schema.
  A transfer can take its source from the signing authority, destination
  from an account argument and amount from a quantity. A failed lookup
  discards the entire list. Fixed accounts, fixed assets and quoted
  amounts require independent approval.
* `Issued.locate` matches the lengths on both sides of an operation.
  Equal transfers in the same batch have distinct positions. `single`
  rules out reusing a matching record at two positions of the committed
  batch history when its signing messages are distinct.
* [NativeIntent](NativeIntent.lean) joins this result to the modeled
  browser delivery, approval, invocation, possible source site and
  physical settlement. The [reserve example](NativeIntentExample.lean)
  derives the one-unit debit from the quoted string in the request.
  It proves agreement with the fixture's prior permit for every key
  and request. An exposure of the selected key prevents acceptance.

[Examples](SoraSwap/AssetPermitExamples.lean) use actual parameter lists
and synthetic state. [Execution witnesses](SoraSwap/AssetPermitQuotes.lean)
cover a vault share burn with underlying still pending, a sale registration
and one-time mint with surplus to treasury, and two DLMM fill sizes. Each
witness concerns its particular inputs.

## DLMM swap approvals

[Wallet spending](WRITER_RECEIPTS.md#dlmm-pool-and-router) combines these
six swap methods with five liquidity methods. It checks the spending
and signed output minima for an external wallet at every cut in the
posted history. The effect audit supplies distinct signing messages and
the preceding browser releases.

[SwapIntent](SoraSwap/SwapIntent.lean) recomputes instructions from the
signed trader, direction, input and minimum together with an independently
supplied directed pool snapshot. Its `coverage` theorem checks the six
relevant entries in the signature table. The two seeding calls use
`min_out` as a second deposit. Opening a deferred intent also has
different settlement semantics.

| Public methods | Required principal result |
| --- | --- |
| Pool `swap_exact_in` | The signed input asset selects the direction. Spend a positive amount at most `amount_in` and return at least `min_out`. |
| Pool `swap_exact_in_base`, `swap_exact_in_quote` | Spend exactly `amount_in` and return at least `min_out` in the opposite asset. |
| Router `route_swap`, `route_exact_in_base`, `route_exact_in_quote` | Require a full fill. Match all four transfers and restore every router balance. The generic route takes direction from the signed 0 or 1. |

`committed` proves the trader's debit and credit and the per-account
balance equations on both assets. Other asset balances remain unchanged.
The two assets must be distinct. The policy requires a trader distinct
from the vault and, for routed swaps, a router distinct from both.
`Priced.fills` derives the bin write report given a valid directed index.
With a matching market, a sound prior history and the same admission
function, [`Priced.inventory`](SoraSwap/SwapIntentHistory.lean) extends
the pool history through a direct or routed swap. Supply, total shares
and positions stay fixed. Vault balances reconcile to starting balances
plus bin assets and cover the scaled reserve and fee obligations.
The verifier trusts the mapping of identifiers, pool state and configuration
to the intended deployment. All arithmetic must be representable.

[NativeSwapIntent](NativeSwapIntent.lean) first limits the book to the
exact requests needed for this history. It checks the price and ordered
transfers of every retained top-level swap before producing a compact record.
Every other retained approval still passes through the typed permit
checker. The [source check](../scripts/check_swap_intent.py) covers
signatures, dispatch, direction, fill flags and transfer projections.
It assumes faithful compiler lowering, nested caller identity and runtime
behavior. The audit runs offline and does not enforce a live price.

The [replay examples](SoraSwap/SwapIntentExamples.lean) request 1.25
base for at least 1.9 quote. With enough liquidity, the trader receives
2 quote. With less liquidity only 1.18 base can be spent for 1.9 quote.
The original approval fails against the second snapshot. A separately
approved partial fill succeeds only for the general pool call. An
incorrect direction and an underfilled router call both fail.

## n3x approvals

[N3xIntent](SoraSwap/N3xIntent.lean) reads the three signed deposit
quantities, the burn quantity or the fee recipient. Each plan must agree
with the ordered approval and the selected actor. Execution uses the
pre-trade reserve book, configuration and scales. Its `Settlement`
gives the exact per-coin balance equation and supply changes, and
preserves the reserve invariant from a valid opening state. An owner
claim clears the fee reserves. A further claim on that resulting state
cannot succeed until fees accrue again.

The [synthetic history](SoraSwap/N3xIntentExamples.lean) deposits
10, 10 and 20 units and mints 36. Burning those 36 pays 9, 9 and 17
units. The treasury collects the remaining 1, 1 and 3. The examples
reject a different mint amount, redirected or repeated fee payments
and an incorrect actor. Denial at the mint after three admitted transfers
restores both the original balances and the reserve book.

## Combined receipt check

[NativeReview](NativeReview.lean) checks the [forwarded arguments](ASSET_ARGUMENTS.md#helper-call-bindings)
and both families of quotes against the same filtered approval book.
The n3x settlement proof uses the actual invocation's admission function
and the result of its ledger run. For other products the ordered template,
path and forwarded argument checks still apply. Dispatch uses the top-level
ticket name. A nested router call made by `native_twamm_tick` needs a
separate link to the [tick model](TWAMM_ONLINE.md). The checker also
requires independently accurate snapshots for each ticket. A series
of approvals alone does not establish continuity of those snapshots.
The [reserve example](NativeReviewExample.lean) proves a nonempty
acceptance, preservation under an unrelated release, and refusals for
an exposed key and a different chain.

The [combined approval examples](SoraSwap/AssetCheckedExamples.lean)
apply the path, operand and pricing checks to the generated router and
hub bodies with synthetic requests and state.

| Change to the approval | Check that rejects it |
| --- | --- |
| Reverse the proposed source sites of the two inner transfers in a routed swap | Both the route and the [account and asset checks](ASSET_ARGUMENTS.md#account-and-asset-coverage) reject the reversed sites. |
| Charge 1 unit where the router request specifies 1.25 | The forwarded input and the recomputed quote both disagree. |
| Pay the signed minimum of 1.9 when the computed output is 2 | The pool calculation rejects the lower amount. |
| Mint 37 units on the deposit priced at 36 | The n3x calculation rejects the larger mint. |

## State continuity

[NativeContinuity](NativeContinuity.lean) adds a chronological check to
`NativeReview`. It uses the same captured history and filtered approval
book for both decisions. An interval covers one product and deployment.
The [count and completeness theorems](NativeContinuityExamples.lean)
compare 18 route lists with the checked ABI. Both name lists have 87
distinct entries, and membership in either implies membership in the
other. This covers **all 87 public asset writers** across the intervals.
It does not imply that any one interval permits all calls, or that
every deployed transaction is accepted. Some products require separate
intervals even when they share a route list.

| Interval | Calls that can advance the product state | When the interval ends |
| --- | --- | --- |
| n3x hub | Deposit, burn, claim fees | Initialization, a tolerance update, another mutable hub entry, any hub target in the static import plan or an outside payment affecting hub custody or issuance |
| DLMM swaps | Three direct swaps and three router swaps | Any invocation outside these six top-level swap methods |
| DLMM liquidity with swaps | Add, seed a bin, seed from the executor, remove, collect fees, or perform any of the six swaps | Any other invocation, including a range governor tick |
| TWAMM hook | Schedule, cancel, remove stale input, claim output or run a paying tick | An empty tick or any other method, including a pool change outside the hook |
| Options factory | Fund or withdraw collateral, withdraw surplus, buy either product, sync, close or settle a position | An empty sync, close or settlement, a new oracle publication or any other method |
| Perpetuals market | Fund the pool, withdraw surplus, open, close, modify, add or remove margin, claim funding or liquidate | An empty close, modification, liquidation pass or tick, another market or a change to prices or controls |
| Sale collection | Issue tokens or contribute to a recorded allocation | Any other invocation, including close or lifecycle tick |
| Sale distribution | Deposit either inventory, claim or refund an allocation, withdraw inventory | Any other invocation, including a sale activation |
| Factory activation | Seed liquidity or finalize activation with a claim inventory deposit | Any other invocation, including an independent pool change |
| Direct liquidity executor | Seed using a separate free balance | Any other invocation, including a factory activation |
| Active epoch | Submit or cancel an order | Any other invocation, including closing the epoch |
| Closed epochs | Settle an order against the archived books | Any other invocation, including reconfiguration |
| Bridge listings | Register an asset with a paid fee | An empty registration or any other invocation |
| Local bridge routing | Lock outbound or finalize inbound | An empty finalization or any other invocation, including a route pause |
| Cover manager | Fund, withdraw surplus, buy a policy, route a claim, push a claim | Any other invocation, including observations, expiry and configuration changes |
| Registered vault | Deposit, request redemption, claim redemption | Any other invocation, including a delay change or lifecycle tick |
| Farm | Fund rewards, stake, unstake, claim | Any other invocation, including a separate slot sync |
| Referral registry | Accrue, claim | Any other invocation, including a member binding |
| Operator registry | Accrue fees, bond, claim fees, withdraw bond | Any other invocation, including a new unbond request or heartbeat |
| Conditional escrow | Open, accept, cancel, refund expired, settle by trigger | Any other invocation, including an intent router call |
| Intent router | Open, cancel, fill | Any other invocation, including conditional escrow calls |
| Portfolio margin | Deposit or withdraw collateral, liquidate an account for a positive amount | A liquidation without posted operations or any other method, including exposure or penalty changes |
| Issued RWA market | Request, cancel or settle a redemption | Any other invocation, including a NAV report or change to the settlement window |

At a boundary the checker rejects the whole supplied interval. Continuing
after a boundary needs independent evidence of the next opening state.
The invocation test checks entry labels on failed calls and calls with
empty payment lists too. The hub test checks static imports even when
the imported method never runs. Address, pricing and outside payment
checks apply only to committed nonempty batches. These rules assume
complete, faithful invocation labels and import plans, including controls
that can change without moving assets.

[PostedHistory](SoraSwap/PostedHistory.lean) preserves order and multiplicity
of every nonempty committed batch. Each batch carries its name, optional
key and request, and the exact instructions. The projection omits host
admission functions. A failed call contributes no payment, even if earlier
instructions in that call succeeded. For every split into a prefix and
suffix, the replay result on the prefix is the input to the suffix. The
position proof uses the original invocation and its actual admission
function at the ledger reached by that prefix.

### n3x reserve book

[N3xContinuity](SoraSwap/N3xContinuity.lean) checks the signed contract
address and compares the complete supplied book with the running book
before repricing. A successful plan carries its output book forward.
The opening invariant implies the custody and supply equations at every
prefix. Previously paid fees plus the observed vault debits for claims
plus the remaining fees equal cumulative mint and redemption fees.
Interleaved payments may transfer n3x between other wallets. Each such
instruction must have zero vault debit and credit. External registration,
mint or burn of n3x is excluded.

The [retry example](SoraSwap/N3xContinuityExamples.lean) first denies
the mint after three transfers, then funds successfully. Two outside
transfers move one n3x out and back before redemption. The final fee
claim debits five units in total. Resetting just the mint fee counter
leaves the burn quote unchanged and fails the history check.

[Wallet accounting](WRITER_RECEIPTS.md#n3x-hub) checks each external
wallet’s gross debits and credits under the effect audit. The signed
example covers all three writers, including a distinct fee recipient.

### DLMM pool state

[SwapContinuity](SoraSwap/SwapContinuity.lean) checks market assets and
vault, oriented live bin IDs, active cursor, fallback price, links at
the sentinel, cursor and live IDs, and both reserves and cached price
at every live bin. Substituting the running links gives the same walk,
execution and post-trade state. Each successful swap strictly decreases
some live output reserve. Its incoming snapshot must therefore fail
against the immediate resulting state.

[SwapPosted](SoraSwap/SwapPosted.lean) fixes the pool and router addresses,
router account, fee, scales, minimums, liquidity cap, impact cap and visit
limit. The market replay and the actual invocation must both admit the
ordered operations. Their resulting ledgers agree. A sound starting
market gives a sound history at every prefix, carrying inventory, fee
pots and the active cursor forward. The model assumes that the router
targets this pool.

The [two-swap example](SoraSwap/SwapContinuityExamples.lean) starts
with six quote units. A routed and a direct swap each spend 1.25 base
for two quote, leaving 2.5 base and two quote. The old reserves would
give the same second payout. Chronological replay detects the stale
snapshot. [Posted calls](SoraSwap/SwapPostedExamples.lean) include a
failed direct swap and an admitted retry.

[LiquidityPosted](SoraSwap/LiquidityPosted.lean) extends the replay to a
changing set of live bins. A stable position name fixes one bin, slot
and owner. Two names cannot select the same slot. The reserved executor
position uses the initial bin and requires both assets on a launch seed.
Deposits meet the signed minimum shares. Withdrawals use the current
reserves and asset ticks. An immediate repeat of a fee claim pays zero.
At each prefix the pool balance equals the starting balance plus the bin
reserves and fee pots. Those assets cover outstanding claims, supply
is unchanged and cache membership agrees with positive total shares.

The [mixed example](SoraSwap/LiquidityPostedExamples.lean) seeds six quote
units. After a swap the position returns 1.25 base and four quote.
Denying the second withdrawal leg restores both balances. The retry
retires the bin. A second withdrawal fails with both assets still in
the vault. The proof assumes a faithful map from names to slots and
owners, correct permissions and a complete market key set. It covers
the pool side of a seed. The parent launchpad workflow remains separate.

### TWAMM orders and hook custody

[TwammPosted](SoraSwap/TwammPosted.lean) checks all five hook methods.
The [index](SoraSwap/TwammIndexed.lean) associates live slots and retired
receipts with the same order, owner and asset direction throughout the
interval. A tick constructs its [quotes](TWAMM_ONLINE.md) from the pool
state reached by previous executions, including earlier slices in the
same batch. Replay checks the ordered router instructions, each user's
balance equation, remaining hook custody and bin backing. The next
accepted tick must respect the cadence, even after intervening calls.
A tick that posts no payment can change counters or slots and therefore
ends the interval.

The [order example](SoraSwap/TwammPostedExamples.lean) pays 2.5 units
up front. The first slice trades 1.25 units for 2. The owner can cancel,
recover 1.25 and claim 2, or finish at the next slot with 4 units of
output. A second tick in the same slot fails despite sufficient funds.
A denied fourth transfer leaves no partial payment. The empty tick
notice prevents continuing from the old snapshot.

### Token sales and allocation ownership

[SalePosted](SoraSwap/SalePosted.lean) checks the signed domain, asset
definitions, treasury, 28-place issue amounts, price, caps and vesting
slots against the factory terms. A successful issue closes minting and
accounts for the factory and treasury balances. A purchase debits the
signed buyer and records a fresh allocation at an index counted from the
oldest contribution. The payment and token pair must agree with the
executor. The distribution interval checks both inventory deposits,
vesting, full refunds and the owner withdrawal against the factory's
aggregate obligations across sales. Consuming a ticket requires the
corresponding entry in the sale book. The journal bounds total claims
by the quantity bought and rules out combining a claim with a refund.

[SaleOrigin.reversal](SoraSwap/SaleOrigin.lean) joins two scans across
one explicit lifecycle close with a nondecreasing slot. Given an empty
opening allocation table, each posted refund identifies an actual
earlier signed contribution, including its ledger prefix, authority,
asset and full debit. The credit goes to that same buyer for the entire
payment. Later calls cannot refund or claim that ticket again. The
[reversal example](SoraSwap/SaleOriginExamples.lean) follows a failed
issuance, successful retry, purchase for 0.5, owner close below the soft
cap and full refund. Authorization and faithful observation of the
nonpayment close remain external inputs.

For a standalone distribution interval the opening allocation table,
buyer identities and index bindings need independent authentication.
The collection proof starts from the modeled token issuance and pair
history. It does not establish provenance for arbitrary imported sales.
In a [successful sale](SoraSwap/SalePostedExamples.lean), one account is
owner, buyer and treasury. Both deposits, activation, a half-token claim
and a withdrawal of seven tokens leave half a token in the factory for
future vesting. A second claim in that slot fails despite sufficient
funds.

### Factory activation and direct seeding

[SeedPosted](SoraSwap/SeedPosted.lean) tracks a fixed executor, vault,
DLMM bin and position. An owner activation checks the optional claim
deposit, both staged assets, both pool deposits, the shares minted and
release of the remaining proceeds. It retires the sale from the active
index and records the amounts and shares. A second activation is
impossible in a checked suffix. In the direct executor interval only
the factory can spend the separately established free amounts. The
sale book and its receipts stay unchanged.

The [activation examples](SoraSwap/SeedPostedExamples.lean) use two sales.
A refusal of the last transfer rolls back five prior legs. A retry
succeeds, and repeating the full activation fails even though the
ledger could pay. The direct executor example exhausts its free budget
while the account still has funds. These proofs assume a complete sale
index, truthful nested targets and role checks, a fixed active bin and
physical position binding, and atomic nested execution.

### Options factory

[OptionsPosted](SoraSwap/OptionsPosted.lean) checks the writer's free
collateral, the factory reserve, buyer positions and rounds across ten
methods. A settlement must match the series terms, previous observation,
status, oracle slot and result of a supplied oracle history. Replay
checks the holder's rights, the published observation and the payout
capped at locked collateral. It credits the buyer, releases the lock and
marks the position closed. A newly bought position cannot exercise
against an opening mark or final result. Opening a later interval
requires new evidence for that position.

An empty sync, close, shout exercise, outperformance exercise or expiry
settlement can change state. The interval rejects those notices even on
a failed call. The [examples](SoraSwap/OptionsPostedExamples.lean)
separate a purchase from the subsequent oracle publication and settlement.
The host supplies the indexed positions and series, authenticated log
order, controls, timing and settlement scale. Replay does not certify the
price source or enumerate a deployment's live series.

### Perpetuals market

[PerpsBook](SoraSwap/PerpsBook.lean) accounts for one market in a shared
vault. The complete list of its position IDs includes terminal receipts
and space for new IDs. Each accepted transition reconciles the dense
active table, open interest, margin, funding owed and collateral balances
while keeping the other markets' shares fixed. The checker compares the
projected vault cash with the ledger in atomic units. It carries the
funding index, scan cursor, next tick and position IDs forward.

[PerpsPosted](SoraSwap/PerpsPosted.lean) checks the signed arguments,
market, authority, automation conditions, applicable risk terms, quote
freshness and exact operations for the ten methods. Empty closes,
modifications, liquidation passes and lifecycle ticks end the interval.
The [examples](SoraSwap/PerpsPostedExamples.lean) cover opening, closing,
a funding receipt and manual and automated liquidation. They check a
refused payment and a repeated close with enough cash to pay again.
The market prices, attestation, external shares, pending terms and
initial position index require independent evidence. Another market's
activity or a new price publication requires a new opening state.

### Epoch auction

[AuctionPosted](SoraSwap/AuctionPosted.lean) checks the signed order ID,
actor and terms, together with the epoch phase and nondecreasing slots.
Submission adds the funded order to the active book. Cancellation returns
its escrow to the owner. A closed interval starts from independently
established archives and a record of orders already paid. Settlement finds
the order in its epoch, recomputes its fill and refund from the book, and
checks the ordered transfers to the owner. The terminal status persists
through later calls. A cancelled or settled ID cannot be used again within
the interval.

The [auction examples](SoraSwap/AuctionPostedExamples.lean) check active
orders on both sides of the deadline. A denied refund after the fill
rolls back the entire settlement. A successful retry pays once.

### Local bridge

[BridgePosted](SoraSwap/BridgePosted.lean) separates paid listings from
routing under a fixed registry. It checks signed names, actors, amounts,
destinations and permissions against independent controls. In routing
mode the proof reconciles local locks by key and foreign supply by asset.
Keys sharing a vault and coin count against the same balance. The surplus
above their combined locks cannot decrease. A paid listing persists, and
a consumed inbound message or outbound transfer ID cannot be reused through
a different route.

A waived fee or a release to the vault can update storage with no transfer.
An empty notice could also mean refusal. The verifier rejects either
interpretation for a registration or finalization. The [capture tests](NativeContinuityExamples.lean)
show two histories with the same payments and different decisions.
[Local examples](SoraSwap/BridgePostedExamples.lean) check shared custody,
a failed admission and a duplicate release with enough funds still locked.
The native SCCP settlement adapter remains blocked. A governed binding
must establish a single release against the SoraSwap vault. This model
does not establish remote finality or connect the two escrows.

### Cover manager

[CoverPosted](SoraSwap/CoverPosted.lean) decodes all five writer
signatures. It rejects negative policy IDs, counts and durations.
For each posted call it derives one transfer from the signed actor,
fields, settlement asset, vault and current policy book. A claim
uses the recorded owner and payout. It also checks the cover execution
guards with independent controls and block heights. From a sound opening
state, the resulting history preserves coverage of reserved payouts,
policy counts, premiums and supply. After either claim route pays, the
same policy cannot pay again through either route.

The [lifecycle example](SoraSwap/CoverPostedExamples.lean) uses three
existing reserve units and a premium of one to back a payout of four.
Withdrawing one unit succeeds before registration and fails afterwards.
Separate oracle observations make the policy claimable at slot 9.
A push fails at slot 7,208 and succeeds at slot 7,209. The owner can
claim at slot 9. These are alternative executions from the same ready
state. Each claim interval takes the ready policy as an opening fact.

### Vault redemption

[VaultPosted](SoraSwap/VaultPosted.lean) resolves the authority in each
approved request, checks the manager address and compares the supplied
height with the previous slot. `NativeReview` supplies the signer link.
Deposits and burns carry a vault ID. Claims carry only a request ID.
The interval uses an injective list of request names, a trusted opening
book and a fixed set of names occupied by other vaults. The checker
rejects unknown names and names in use elsewhere. Every prefix keeps
the local request book disjoint from that external set.

Deposits transfer underlying before minting an equal number of shares.
A burn fixes the owner, amount and deadline. The proof links a later
claim with the same signed request name to those facts and the exact
transfer. Each claim reduces pending obligations once. If custody itself
owns the request, the ledger self-transfer leaves balances unchanged.
The checker preserves backing, share supply and one-to-one accounting
at every prefix. It excludes both a second burn under the same name
and a second claim, even under a different grant.

In the [example](SoraSwap/VaultPostedExamples.lean), a denied mint rolls
back the preceding deposit transfer. A retry deposits two units and
issues two shares. The owner burns one share at slot 6 and receives
one unit at slot 7. A second transfer would fit the custody balance,
but the paid request prevents another release.

### Farm positions and reserves

[FarmPosted](SoraSwap/FarmPosted.lean) decodes the signed position name
and amount where the method requires them. Every payment must match the
caller and the operation computed at the supplied height. With a traced
opening state, unique position names and sufficient reserves, every prefix
preserves the wallet equations, asset policies and supply. A full
withdrawal keeps the named position assigned to its owner. Claims pay
whole ticks of the updated reward balance, retain a remainder below one
tick and cannot repeat immediately at the same height.

The checker requires the treasury to cover its original reward balance,
unspent budget and accrued unpaid rewards. If stake and reward use the
same asset, it adds all staked principal to this requirement. The
[shared-asset example](SoraSwap/FarmPostedExamples.lean) starts with one
treasury unit, stakes two and funds four. A denied claim has no effect.
A retry pays two and the owner withdraws both staked units. The remaining
three treasury units cover the opening unit, one unspent and one accrued.
See [farm calls](FARM_CALLS.md) for the opening evidence.

### Referral credits

[ReferralPosted](SoraSwap/ReferralPosted.lean) uses a stable name mapping,
fixed owner and parent bindings, and an independent asset definition
lookup. A top-up must fund the entire credit. Without a parent it all
goes to the member. Otherwise the direct portion rounds down to the asset
tick and the parent receives the difference. Other members are unchanged.
Only the member owner can claim a positive balance meeting the threshold.
The payment clears the pending amount and increments the claim count.
A later claim for the same signed name requires the same owner and an
increase in earned credit since the first payout.

The [example](SoraSwap/ReferralPostedExamples.lean) splits five units
at 65% into three for the member and two for the parent. Paying the
member leaves three units in custody. The ledger could fund the same
transfer again, but the member has no pending credit.

### Operator bonds and fees

[OperatorPosted](SoraSwap/OperatorPosted.lean) starts from a solvent
registry. It checks each deposit against the payer's balance after
reserving every existing service obligation in that asset. The proof
reconciles bond and fee balances even if vaults coincide. A withdrawal
consumes the matured pending amount. Another request ends the interval.
A second fee claim requires fresh fees for that service.

In the [two-service example](SoraSwap/OperatorPostedExamples.lean) the
first operator holds two units for the other service. The ledger and
registry model would allow another one-unit bond, but the audit rejects
it because those two units are already committed. The accepted history
includes fee accrual, a bond, a refused fee payment, its successful
retry and the matured withdrawal.

### Conditional escrow and intent settlement

[EscrowPosted](SoraSwap/EscrowPosted.lean) checks the deployment,
venue, signed arguments, increasing or equal heights, and exact ordered
payment legs. The opening book requires valid rows, custody coverage of
open principal by asset and owners distinct from custody. A closed ID
cannot be used again in the resulting history.

A direct acceptance requires the taker's authority. For a trigger, the
signed method has no arguments. The ID and condition code come from an
independently authenticated event. The checker compares them to the live
row and pays its recorded taker. Untagged autonomous triggers are outside
this signed check. Intent fills check the minimum, deadline and tick.
Output goes to the maker first, followed by net input to the solver and
the fee. Self-fills skip the output leg, and zero legs are omitted.
The stored nonce does not establish uniqueness across all intents.

[Escrow and intent accounting](WRITER_RECEIPTS.md#escrow-and-intents)
uses these immutable terms to recover external wallet debits and credits
at every prefix. The [signed self-fill](SoraSwap/EscrowWriter.lean)
uses the funded offer to price both payments on the generated source path.

The [examples](SoraSwap/EscrowPostedExamples.lean) settle a conditional
escrow at expiry and fill an intent at its deadline. For eleven units of
input and four of output, a 15% fee rounds down to one input unit. Denial
of the final fee transfer rolls back the first two transfers. The retry
pays the solver ten units and the fee recipient one. Separate checks
reject cancellation after settlement and a second fill.

### Portfolio margin

[MarginPosted](SoraSwap/MarginPosted.lean) checks the account key and
market, role, collateral precision and transfer direction. Only the
owner can withdraw. The remaining collateral must meet the configured
health threshold. Liquidation requires health below the threshold.
It clears exposure and transfers the seized collateral to the controller.
If controller and vault coincide, the ledger self-transfer has zero
net effect. An existing account keeps its owner and exposure approval
throughout the interval. Without an exposure change, an account
liquidated in the interval cannot be liquidated again, even after a
later deposit.

The [example](SoraSwap/MarginPostedExamples.lean) includes an exposed
account with zero collateral. Liquidation clears its exposure and
increments the liquidation count without posting a payment. The compact
input represents a refused transfer the same way, so both situations
end the interval. `NativeContinuity.liquidation` proves that each
liquidation in an accepted interval actually posted. The positive
example includes a denied withdrawal followed by an admitted retry and
a separate one-unit liquidation.

### RWA redemption

[RedemptionPosted](SoraSwap/RedemptionPosted.lean) starts from an issued
market with pending shares reconciled against reserved shares, the
reported total and custody. It excludes redemption names occupied by
other markets. The requester transfers shares to custody. The ticket
records the requester, amount, NAV per share, tick-rounded payout and
deadline. Only the controller can settle, at or before the deadline.
The controller pays the original owner first, then receives the shares.
Only the original owner can cancel a pending ticket. Cancellation returns
shares without reducing the reported total. Both exits prevent another
request or payout under the same ID.

The [example](SoraSwap/RedemptionPostedExamples.lean) uses separate
requester and controller tags. Three shares at a NAV of 1.5 each fix a
payment of four whole units. Denying the share transfer rolls back the
NAV payment. Settlement succeeds at the deadline on retry. Enough funds
remain for both transfers again, but the closed ticket rejects them.
These results assume a faithful market report, controller and asset
mapping. They do not certify off-chain backing or supply external RWA
release evidence.

### Payments across signer profiles

Two account profiles can use the same signing key. A profile that never
pays can still release a signature or disclose the key. The optional
[shared-key audit](NativeShared.lean) runs on the complete trusted notice
history **before** reduction. It keeps the enclosing interval's approval,
routing, price and state checks. It adds three requirements.

* For each committed nonempty call, check all observed profiles with the
  same public verification key. Reject any exposure there, including
  one after the payment. Every release of the same signing bytes must
  be a browser release of the exact request.
* Under that public key each posted request and each signed message
  occurs at most once. These checks are separate because two profiles
  can use different digest functions. Failed or empty attempts consume
  neither identifier. When combining intervals, [`join`](SoraSwap/SharedCheck.lean)
  also checks releases and exposures in both directions and compares
  the two sets of payment identifiers.
* For each supplied limit, check selected approvals against independently
  supplied request allowances in atomic units. [The spending proof](JOINT_BUDGET.md#one-budget-for-profiles-sharing-a-key)
  sums the allowances of distinct requests. With no supplied limits
  the shared-key audit only adds the first two requirements.

The original tag still needs its own valid authorization. Assuming the
same secret gives the same verification key across all HTTP releases
and key exposures in the history, [`SharedSafety`](SoraSwap/SharedSafety.lean)
proves that the ideal observer cannot derive that key or sign arbitrary
messages at any event cutoff. The first source of the payment signature
can be another profile. Its accepted browser delivery must agree on the
transaction, request, authority, target, method, payload and signature.
The proof connects this delivery to each relevant event at its position
in the handler trace. It assumes the reviewed body decoder.

The [wallet check](NativeSharedWallet.lean) requires a limit for a
particular asset and account. The account must be protected and belong
to the given verification key. For every paying profile retained in the
packet, a key mapping to that same owner must equal the given key. If
this comparison fails, `collision` identifies two distinct public keys
with the same account commitment. This finite check lets Lean prove that
every positive outgoing principal amount for the balance is included.
[Trace order](NativeSharedOrder.lean) then bounds the sum through
each physical event, even in the middle of a batch. Per-call balance
reconciliation counts all incoming credits. A refund cannot erase an
earlier debit. Auxiliary charges such as independent network fees remain
outside the limit.

The [shared-key example](NativeSharedExample.lean) proves that a clean
receipt, an exposure at a second index and a conflicting release at that
index yield the same ordinary finite packet. Preflight distinguishes
them. A matching browser release passes. The [wallet example](NativeSharedWalletExample.lean)
shows exactly one whole unit paid and rejects a budget of one atomic
unit less. Both run against the generated writer bundle using synthetic
credentials. The [packet](PRIVACY.md#shared-key-preflight-and-debit-limits)
is private and cannot by itself prove that the capture was complete.

### Consecutive audit intervals

[`NativeSeries.audit`](NativeSeries.lean) accepts a list of private packets
for one protected wallet. It returns a compact record for each interval
or refuses the series. Each interval has its own approval book, request
list, resolutions and product settings. All intervals share one signer
population, account encoding, chain discriminant, ledger layout, protection
policy and wallet allowance function. The caller supplies a maximum in
atomic units for the series.

The checker compares the **sum of distinct listed allowances** with the
maximum, including unused allowances. Listing the same request in two
intervals consumes one allowance. Charging it twice under the same public
key causes refusal, even if there is room under the maximum. Every
interval still needs the direct browser authorization and the ordered
permit for each posted call. Splitting a release from its payment can
therefore change the local decision.

The [composition proof](NativeSeriesProof.lean) starts with a single
matched, scale-safe ledger. The host supplies the ordered handler chain
for each interval, its arithmetic budget and a valid opening product
state. Each execution starts from the preceding handler store. Lean
derives the corresponding ledger match and numeric safety at each cut.
No global assumption about independently reinitializing a balance or
an issuer's mint capacity is needed.

| Scope | What follows from acceptance |
| --- | --- |
| Every asset | Native balances and supply reconcile against the ordered committed journal. Unless the initial policy permits unlimited issuance, there is at most one registration and at most one mint. An initially closed policy permits no mint. |
| Every relevant event | Its exact position identifies the native handler, the approved operation and the interval that supplied its approval. [The origin proof](NativeSeriesOrigin.lean) relates the earliest matching browser release in the combined history to that same operation. |
| Protected balance | Gross debits stay within the combined allowance and maximum through each event. At call boundaries, closing balance plus total debits equals opening balance plus total credits. |
| All compact records | Sequential reconstruction starting at the original native ledger recovers the final native ledger. The records preserve the order of the physical handler rows. |

The [example](NativeSeriesExample.lean) funds a reserve and changes controls
for an interval with no approved payments. A second browser release
passes at the exact cap. A later key exposure at a different index passes
the second interval's local review but invalidates the pair. The
[incremental example](NativeSeriesReplay.lean) proves both results after
resuming with the [private cursor](PRIVACY.md#resuming-a-private-audit).

The host must authenticate the history, including observations at
nonpaying profiles. The product state at a control change still needs
independent evidence. The ledger proof cannot establish the authenticity
of a new price, the correctness of an external settlement or the
completeness of a supplied sequence. The empty sequence has no payments
and leaves the store unchanged.

### Replaying with numeric labels

[NativeLabelIssuer.run](NativeLabelIssuer.lean) processes each packet
with an initially empty private dictionary and a numeric client cursor.
`run_eq` proves equality with `NativeSeries.audit` after adding the
projected cursor to a successful result. The decision and ordered
records coincide for **every** packet list. The generated
`nativeLabelIssuer` theorem then transfers the full ledger, approval,
origin and allowance results under the same execution premises.

The [funding example](NativeLabelExample.lean) applies this theorem to
the generated routes. The client accepts a repeated request at the
exact cap, refuses the series one unit below it and detects the
subsequent key exposure at every cap that admits the first packet.
The [observations](PRIVACY.md#what-the-numeric-cursor-reveals) include
the reply to the packet that failed.

### Several protected balances

[NativePortfolioProof.run](NativePortfolioProof.lean) checks a nonempty
policy list against the same packet history. It accepts exactly when
every individual policy passes with the same ordered records and the
records pass the [debit coverage check](JOINT_BUDGET.md#covering-every-protected-debit).
The proof derives this equivalence even before assuming the packets
match a real execution. Transferring the conclusions to handler events
requires the same ledger and history premises as the single-wallet
theorem.

### Checking the signer history

[NativeCredentials](NativeCredentials.lean) combines the portfolio
result with one private bit computed over the complete signer history.
Each interval checks the [credentials](PRIVACY.md#checking-all-credentials)
before dropping private inputs. Combining those bits with Boolean AND
gives the same verdict as checking the entire history. On acceptance,
Lean derives the needed agreement across profiles for the whole
series, including profiles used in different intervals.

For a relevant event at a given position, `Authorized` identifies the
exact operation in its invocation, the issued approval in its interval
and the earliest matching browser delivery before the invocation.
It preserves the position of the event inside the interval and connects
the approved address, method, account and encoded arguments to that delivery.
The evidence links the decoded controller, both signature verification
inputs and the authority field to the same derived public key.
For each positive protected debit the corresponding owner must match.
This uses the approved ledger layout, complete handler observations and
the reviewed body decoder. The check cannot authenticate a supplied
Boolean or operate from just the compact records.

[NativeCredentialReceipt](NativeCredentialReceipt.lean) proves the
same result when browser pair checks use [both public keys](PRIVACY.md#comparing-the-two-signer-reads).
Each comparison requires evidence that the console and native verifier
used the same seed. Other signing events retain their original checks.

[NativePrivateHistory](NativePrivateHistory.lean) checks that evidence
from the browser signing input and the [observed native source](PRIVACY.md#from-a-key-file-to-a-payment).
For a file it checks the bytes with or without a final LF. For an
inline key it starts with the parsed nonzero seed. Observations must
cover all signer events in order, including exposures.

The [Ed25519 payment proof](ED25519.md) binds the selected seed to
a prime-order public key. The generated `nativeEdVerify` result also
requires a valid Ed25519 signature on each of the two messages in
every recorded call submission. It keeps the same operation, earliest
delivery and read in the funding proof. The public signature check
alone cannot establish a complete signing history or owner consent.

[NativeRequest](NativeRequest.lean) checks the [two message digests](DIGESTS.md)
and the [argument digest](ARGUMENT_DIGESTS.md) for each submitted
call. It requires exact agreement between the
local and submitted payloads. The payment result retains the earliest
delivery and the signer read at the very same physical operation.

[NativeSignedOperations](NativeSignedOperations.lean) ties that signer
read to a [specific journal row](OPERATIONS.md#what-identifies-a-payment)
and the corresponding approval line. Even two identical transfers have
separate positions and separate balance equations.

[NativeWalletCoverage](NativeWalletCoverage.lean) locates every protected
debit in the [statement for its enrolled balance](WALLET_STATEMENT.md).
It ties the signer to that plan's public key and bounds the invocation's
gross debit by its request allowance. An incoming credit does not imply
the recipient signed the transaction.

[NativeInlineRelease](NativeInlineRelease.lean) extends the check to
[the original source](PRIVACY.md#inline-keys-and-payment-release). A
successful browser observation has a unique selected seed, agrees with
the public key used by the native verifier and has a matching scanner
input. For a payment history that passes the private checks, supplying
the corresponding sources discharges the signing-seed coverage test.
The ordinary output scan and the checks for additional private strings
and idle profiles still have to pass.

When the evidence comes from [one protected curl configuration](PRIVACY.md#one-curl-configuration-and-a-payment-history),
[NativeCurlPayment.origin](NativeCurlPayment.lean) identifies the approved
invocation, the ordered principal operation, its position in the filtered
physical trace and the signer read. For that invocation's signing key
it also excludes [alternate spellings](SoraSwap/SignerSpelling.lean)
from the combined capture, each captured file and every delivered output
part. The payment records are separate structured data. For any two positive protected
debits, `common` proves equality of their account identifiers through
the same selected seed. Each debit still needs its own balance policy
and cumulative spending bound. This conclusion applies to histories
that pass the single-account check. Multi-account portfolios retain
the general payment and coverage rules.

### Which signer read authorized a payment

[NativePrivatePayment](NativePrivatePayment.lean) preserves the witnesses
from `NativeCredentials.Authorized` and adds a condition on that same
delivery. At each relevant physical event, the proof identifies the
first public release of the signed request and the corresponding
[private observation](SoraSwap/PrivatePosition.lean). The length of the
preceding signer history gives its index, even when two releases have
identical public fields.

[PrivateAuthority](SoraSwap/PrivateAuthority.lean) proves that the
converter and native verifier both used the payment policy's chain
discriminant. The public key in the selected material determines the
grouped I105 text in the signed body, the decoded identifier and the
account header. For every protected transfer or burn with a positive
debit, the source account equals the ledger name of this identifier.
The account, definition and balance scope together select exactly one
wallet plan. Prior gross charges plus this debit fit its reserved
allowance, which fits the plan maximum. This includes self-transfers.

The [distinct send bound](SIGNER_TIMELINE.md#distinct-sends-for-committed-calls)
also applies at every step. A prefix with too few browser sends forces
refusal, even with additional sends later. These are consequences of
acceptance under the complete-history assumptions. They do not establish
that a live service recorded every send or enforced replay prevention.

### Which debit sets the opening requirement

The [funding report](FUNDING.md) computes the minimum opening amount
per account balance and per supply. In an accepted private history, each
positive requirement has one first physical debit that would fail with
one unit less. The proof retains the exact prefix of the receipt and
the signer read for that debit even if another event has identical
fields. This is an amount calculation on the committed history.
Later receipts can replenish a balance, while the gross spending limit
still counts every debit.

### Reproducing the checks

Run `make verify-lean` for the complete joint verification. For focused
checks of the reviewed declarations and negative controls, run
`python3 scripts/check_asset_continuity.py` and
`python3 -m unittest discover -s tests -p 'test_asset_continuity.py'`.
The [capture examples](NativeContinuityExamples.lean) test product
decisions on synthetic call lists. They supply no signer timeline or
handler execution. The [signed funding example](NativeDirectoryExample.lean)
evaluates the host path decision on its synthetic history. It links the
approved request and transfer to a native handler execution and proves
that the compact record reconstructs the closing ledger. The payer's
balance entry disappears, the vault receives one unit (`10^28` in the
fixture) and supply stays at one unit. Replaying with either the reduced
signer directory or the [finite tables](NativeFinite.lean) returns that
same record.

The interval proofs assume authenticated and sound starting state,
faithful observations, stable configuration and resolution, trusted
controls and heights, and representable arithmetic. They do not read
live storage or establish that every deployment, host or compiler run
supplies these inputs. Independent network fees and out-of-band state
changes remain outside the product histories.

## Evidence and assumptions

The generated `permitFunding` theorem uses the actual transfer root
`cover.policy_manager.fund_reserve`. [PermitFunding](SoraSwap/PermitFunding.lean)
checks a synthetic signed browser request against a separate one-unit
permit. It links the payment to the result of the cover funding model.
Losing the transfer path invalidates the example.

The [four-operation fixture](../tests/test_effect_audit.py) uses a
hypothetical issuer. It checks a rejected second mint, an atomic retry
and a successful register, mint, transfer and burn. It changes the asset,
amounts, accounts, order and signing history to exercise rejection.
Run `python3 -m unittest discover -s tests -p test_effect_audit.py`.

The [owner-only policy](ASSET_COVERAGE.md#owner-only-payments) further
checks that the controller of every protected transfer or burn source
matches the signing key. It preserves the full original permit requirement
and checks the I105 authority against the selected account discriminant.

The results assume an accurate history and map of invocations, authentic
route and key labels, ideal signatures, faithful request decoding and
trusted admission and permit functions. A permit that blindly accepts the
observed effects supplies no independent user authorization. The checker
does not recover user intent from arbitrary payloads, predict execution,
authenticate the history, enforce permits on chain, or cover fees and
effects outside the principal ledger. It neither obtains live keys nor
sends requests.
