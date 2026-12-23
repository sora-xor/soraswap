# Asset arguments

The [signature table](SoraSwap/AssetSignatures.lean) covers **87 public writers
and 196 parameters**. A writer's [plan](ASSET_COVERAGE.md#ordered-principal-paths)
can reach a principal write directly, through helpers or via imported contracts.

## Source and manifest checks

The [ABI checker](../scripts/asset_abi.py) compares the writers with the
reviewed origins. It reads their `kotoage fn` declarations and checks the
generated Lean file byte for byte. Each row records the fully qualified
name and ordered parameter names and types. Three writers have no parameters.

The [access checker](../scripts/check_asset_access.py) generates a Lean
theorem named `abiChecked`. By [AssetABI.checked](SoraSwap/AssetABI.lean),
the table covers exactly the writers in the supplied plans. Each has a
unique signature with distinct parameter names whose quoted forms exclude
the colon delimiter. The source extraction and mapping of types to Lean
are Python checks.

The optional `--compiled` check requires the exact set of 20 manifest files,
matching contract names and matching names and kinds for all 370 public
entries. For the 87 writers it compares ordered `params` and the complete
`argument_schema`, including the single leaf kind of each field. Parameterless
writers require an empty parameter list and a null schema. Duplicate JSON
keys and duplicate entrypoints fail the check. Artifact provenance and
bytecode behavior are outside this comparison.

## From request to ledger instruction

[AssetIntent.Ticket.check](SoraSwap/AssetIntent.lean) checks the network,
`POST /v1/contracts/call`, empty query, directory account, explicit address,
absence of an alias, resolved contract, method, signature membership and
payload. With a complete table and fixed directory, `Valid.unique` gives one
valid interpretation for a given key and request if one exists.
`Valid.preparation` links the ticket to the prepared browser call given the
same key and request, matching body decoder, browser binding and address
resolution. The ticket check reads selected outer fields. Signature verification
and validation of the full HTTP body remain separate.

[AssetPayload.read](SoraSwap/AssetPayload.lean) requires the exact compact
encoding of a string-valued object. Fields may appear in any order, each
declared name exactly once. No parameters means an absent payload.
[AssetValues.complete](SoraSwap/AssetValues.lean) shows that successful
decoding of a valid ticket under a complete table preserves every name and
value and produces the declared types in ABI order. Identifier types retain
their literal strings. Their native syntax and meaning require separate checks.

The [argument digest proof](ARGUMENT_DIGESTS.md) sorts the accepted
names before hashing. Lean checks that reading the resulting compact
object preserves every lookup and produces the same typed values in
ABI order. A successful browser payment uses the stable preparation
digest for this comparison.

[AssetInstruction.correct](SoraSwap/AssetInstruction.lean) relates each
successfully instantiated line to its decoded fields, actor and supplied
resolution functions. It covers registration with a one-use mint policy,
transfer, mint and burn. Missing, mistyped or unresolved references fail. Fixed identifiers
and quoted amounts come from the approval. Their correctness, the choice of
lines, ledger admission and contract execution require separate evidence.

## Helper call bindings

The [binding extractor](../scripts/asset_bindings.py) records 125 writers,
325 formal parameters including private functions, 42 direct writes and
119 calls to writers. It binds 115 calls by argument name and four by
position. Expressions are preserved as normalized source text.
[AssetBinding](SoraSwap/AssetBinding.lean) follows each nested call by
its ordinal in the caller. It checks callee names, ordered parameter
bindings, the direct write ordinal, the operation kind and its named
fields. For example, the auction cancellation branches call the same
helper with different assets. They have distinct labels ending in
`#0` and `#1`.

The [coverage theorem](SoraSwap/AssetOperandCoverage.lean) expands
the calls at every public writer. It counts syntactic sites before
unrolling loops. Across 168 sites, 58 sites in 40 writers have at least
one operand that is a parameter name throughout its call chain. Each
reference is checked against the corresponding public signature.

| Declared type | Direct references to signed fields |
| --- | ---: |
| Quantity | 52 |
| Account | 9 |
| Asset definition | 5 |

[AssetAlignment](SoraSwap/AssetAlignment.lean) checks a proposed site
sequence against the entrypoint's route. The number of sites must equal
the number of instructions. At each position, [AssetOperands](SoraSwap/AssetOperands.lean)
follows references back to the ticket. For every such reference the
instruction must agree with the parsed quantity or resolved account or
asset. This equality is tested independently of the instruction template.
The [examples](SoraSwap/AssetAlignmentExamples.lean) change the credited
treasury, minted quantity, asset, operation order and helper ordinal.

[ApprovalSites](SoraSwap/ApprovalSites.lean) identifies the line, write
site and binding at each position in a checked approval. The
[operation proof](OPERATIONS.md#which-fields-came-from-the-signed-request)
then relates each linked operand to its unique ABI index and typed
value, regardless of the order of fields in the signed payload.

These parameter references are syntactic. A calculation, local name or
storage read ends parameter forwarding. The path must be allowed by the
abstract control flow. Only a faithful execution trace can show which
branch ran. Registration checks the asset definition at this layer.
Attributes such as precision need separate checks.

### Request authority

The authority check covers **91 account slots at 91 sites in 59 writers**.
Together, the parameter and authority checks reach **109 of 168 sites
in 68 of 87 writers**. A site with both checks counts once in that total.
The counts describe static call paths, before loops or branch selection.

| Account operand | Slots |
| --- | ---: |
| Transfer source | 44 |
| Transfer destination | 42 |
| Mint recipient | 2 |
| Burn source | 3 |

[AssetOperands](SoraSwap/AssetOperands.lean) identifies 55 direct reads
of `context::authority()` at the public root, 33 uses of a local alias,
and three fresh reads in private helpers. `FromAuthority.witness` locates
the writer that supplied the expression and proves that the remaining
helper calls forward its value by name. The root of the binding is fixed
by the selected call stack. A public call into another contract interrupts
the authority check. For example, the router's `trader` can refer to the
user who invoked the router. Inside a pool called by the router, a fresh
authority read belongs to the pool invocation. The TWAMM hook similarly
reaches the router under another execution context.

The [source projection](../scripts/asset_bindings.py) records 12 scoped
aliases and 38 private writer functions. It accepts an authority alias
only for an outer `let name = context::authority();` preceding all uses.
It rejects shadowing or assignment of a protected alias or parameter,
including inside a conditional. This relies on the reviewed token grammar
for declarations, option patterns, loops and assignments, the call graph's
exclusion of private imports and the host's private-call semantics.
[Source tests](../tests/test_asset_bindings.py) cover stale and mutable
aliases, shadowing, out-of-scope uses and imported targets.

For each identified slot, the submitted authority must resolve to the
account index in the actual operation. Missing resolution or a different
index rejects the alignment, including when the permit specifies a
fixed index. [Kernel examples](SoraSwap/AssetAlignmentExamples.lean)
check all four account roles and a nested pool invocation. The
[native proof](OPERATIONS.md#which-fields-came-from-the-signed-request)
relates the verified signing key to the physical event through the
supplied account resolver and ledger layout.

### Account and asset coverage

For every current route and every syntactic write site on that route,
`operandsChecked` verifies that each account and asset slot has a
[typed source](SoraSwap/AssetPrincipal.lean). This covers all **495 slots at
168 write sites across 87 public writers**. The count includes each call
path once, independent of how often a loop runs. The 109 sites above count
only authority and parameter references.

| Source selected for the slot | Accounts | Asset definitions |
| --- | ---: | ---: |
| Directly forwarded argument | 9 | 5 |
| Root authority | 91 | 0 |
| Scalar state field | 160 | 96 |
| Contract subject | 3 | 0 |
| Nested caller | 28 | 0 |
| Pool, TWAMM or auction direction | 0 | 31 |
| [Map lookup](MAP_READS.md) | 36 | 36 |
| **Total** | **327** | **168** |

[AssetFrame](SoraSwap/AssetFrame.lean) finds the writer that supplied the
expression and proves the remaining calls forwarded it. It starts at the
address in the ticket, keeps the instance for a local helper and resolves
each import from the current instance and target contract name. A missing
import rejects the read. The subject of the immediate importing instance
supplies a nested authority. For a TWAMM call through the router into a pool,
the pool sees the router's subject. This assumes the corresponding Iroha
call semantics.

[AssetState](SoraSwap/AssetState.lean) checks scalar fields in that instance.
The source projection records their names and types and rejects shadowing
or reassignment in the supported writer bodies. Scalar and subject reads
occur at 150 sites in 75 writers. [AssetChoice](SoraSwap/AssetChoice.lean)
selects between distinct configured assets using the pool entrypoint,
signed input asset, signed direction or side, or an observed order direction.
The proof recovers the selected asset and proves that the pool's input
and output differ. The [source guard](../scripts/check_asset_continuity.py)
also checks the contract bodies that choose these assets.

At runtime in the Lean checker, `alignFrom` starts at operation zero and
advances once per instruction. An absent source, missing observation, type
mismatch or different resolved value rejects the alignment. The proof of
`Bound.unique` shows that two approvals for the same ticket, binding,
operation index and resolution agree on every common principal slot.
[PrincipalKeys](NativeOperation.lean) ties the asset definition and each
balance key to the physical Iroha event for that operation, under the
supplied ledger layout. [Kernel tests](SoraSwap/PrincipalExamples.lean)
exercise different pool instances, caller substitutions, incorrect assets,
missing fields and malformed map entries.

The state inputs in [Instances](SoraSwap/AssetInstruction.lean) are independent
of the proposed instructions. A caller must supply an authentic, consistent
deployment and configuration for the interval being reviewed. The model
assumes a single value per address and field or map key within a resolution.
The four trigger or scan key observations are indexed by ticket, address,
label and operation position. A history in which a read changes needs an
updated resolution at the change. The proof does not fetch or authenticate
state, derive the true branch or loop count, or establish that deployed
bytecode refines these source projections. Quantity calculations, admission,
fees and registration attributes have separate proof obligations.

### Direct parameter references by contract

The table groups the rows of [AssetOperandCoverage](SoraSwap/AssetOperandCoverage.lean)
by contract. The site column counts sites with a direct reference out
of all expanded sites. A method appears in the last column if it has at
least one such reference. Separate quote proofs can cover methods that
compute amounts. For example, the public pool swaps derive the amount
used from their execution plans.

| Contract | Writers | Sites with references | References | Methods with a direct reference |
| --- | ---: | ---: | ---: | --- |
| `automation.job_queue` | 0 | 0 of 0 | 0 | — |
| `batch_amm.epoch_auction` | 3 | 1 of 7 | 1 | `submit_order` |
| `bridge.sccp_bridge` | 3 | 4 of 5 | 6 | `finalize_inbound`, `lock_to_remote` |
| `cover.policy_manager` | 5 | 3 of 5 | 4 | `fund_reserve`, `register_policy`, `withdraw_surplus` |
| `dlmm.dlmm_pool` | 8 | 6 of 16 | 6 | `add_position_liquidity`, `seed_bin`, `seed_launchpad_liquidity` |
| `dlmm.dlmm_router` | 3 | 6 of 24 | 6 | `route_exact_in_base`, `route_exact_in_quote`, `route_swap` |
| `dlmm_hooks.hook_manager` | 5 | 1 of 20 | 1 | `schedule_twamm` |
| `escrow.conditional_escrow` | 5 | 1 of 5 | 2 | `open_escrow` |
| `farms.farm` | 4 | 3 of 4 | 3 | `fund_rewards`, `stake`, `unstake` |
| `intents.settlement_router` | 3 | 2 of 5 | 3 | `fill_intent`, `open_intent` |
| `launchpad.liquidity_executor` | 1 | 4 of 4 | 4 | `seed_liquidity` |
| `launchpad.sale_factory` | 9 | 7 of 20 | 9 | `contribute_recorded`, `create_token_sale`, `deposit_claim_inventory`, `deposit_seed_inventory`, `finalize_sale_activation` |
| `margin.portfolio_margin` | 3 | 2 of 3 | 2 | `deposit_collateral`, `withdraw_collateral` |
| `n3x.n3x_hub` | 3 | 7 of 11 | 7 | `burn_and_redeem`, `claim_fees`, `deposit_and_mint` |
| `operators.registry` | 4 | 2 of 4 | 2 | `accrue_fees`, `bond` |
| `options.factory` | 10 | 3 of 12 | 4 | `fund_series_collateral`, `withdraw_series_collateral`, `withdraw_surplus` |
| `perps.perps_engine` | 10 | 1 of 13 | 1 | `withdraw_collateral_surplus` |
| `referral.registry` | 2 | 1 of 2 | 1 | `accrue` |
| `rwa.market` | 3 | 1 of 4 | 1 | `request_redemption` |
| `vaults.manager` | 3 | 3 of 4 | 3 | `deposit`, `request_redeem` |
| **Total** | **87** | **58 of 168** | **66** | **40 methods** |

These counts cover the current generated table. To refresh them after a
change, evaluate `AssetOperandCoverage.rows routes AssetSignatures.all AssetBindings.all`
in the same generated bundle and group the resulting rows by contract.
The `operandsChecked` theorem checks the totals.

## Exact numeric strings

[AssetNumber](SoraSwap/AssetNumber.lean) checks the canonical spelling after
string decoding. Integers are unscaled. Decimals and quantities use units of
10⁻²⁸. With mantissa `m` and `d` fractional digits the result is
`m * 10^(28 - d)`, with `d ≤ 28`. The signed V1 bound
`-2^511 ≤ m < 2^511` applies before scaling and also to integer inputs.
Quantities must be nonnegative. Thus `"1.25"` denotes `125 * 10^26` units.
The decoder rejects `"1.250"`, `"-0"`, leading zeroes, exponents and whitespace.

The [numeric frame proof](NUMERIC_FRAMES.md) covers the signed mantissa,
scale, type tag, checksum and marked frame hash for each numeric position.
It restores the verified arguments in ABI order, including typed literals
for identifier parameters. [Outer record reconstruction](ARGUMENT_RECORDS.md)
includes every nonempty schema and the complete record for admitted
values. The [identifier checks](IDENTIFIERS.md) require a selected
chain and explicit NFC and domain decisions.

Lean proves uniqueness of accepted spellings for each type.
`quantity_scale` gives representability at **some** scale. A particular
asset's precision and the capacity of the resulting balances and supply
still need checking.

## Reproduce locally

Run from the repository root with the sibling Iroha checkout.

```sh
(cd formal && lake build)
python3 scripts/asset_abi.py
python3 scripts/asset_bindings.py
python3 scripts/check_asset_access.py
python3 scripts/check_swap_intent.py
python3 scripts/check_n3x_intent.py
python3 scripts/check_asset_numbers.py ../iroha
python3 scripts/check_numeric_frame.py ../iroha --vectors formal/SoraSwap
python3 -m unittest discover -s tests -p 'test_asset_abi.py'
python3 -m unittest discover -s tests -p 'test_asset_numbers.py'
python3 -m unittest discover -s tests -p 'test_asset_bindings.py'
python3 -m unittest discover -s tests -p 'test_swap_intent.py'
python3 -m unittest discover -s tests -p 'test_n3x_intent.py'
```

The [numeric checker](../scripts/check_asset_numbers.py) compares hashes of
selected Lean declarations and Iroha Rust argument, parsing and numeric frame
code. It compares Lean results on 499 synthetic strings with independent
Python integer arithmetic. These finite comparisons leave general Rust
equivalence, JSON transport, error ordering and resource limits open.

With compiled manifests available, run `python3 scripts/asset_abi.py --compiled artifacts/compiled`.
To regenerate the signature table after a reviewed source change, use
`python3 scripts/asset_abi.py --write` and inspect the diff.

For the optional [Rust probe](../tests/asset_numbers.rs), set
`IROHA_PRIMITIVES_RLIB` to a compatible prebuilt `libiroha_primitives-*.rlib`
with dependencies beside it. The probe exercises parsing, canonical display
and frame encoding on the same strings and compares acceptance and values.

```sh
python3 scripts/check_asset_numbers.py ../iroha --primitives "$IROHA_PRIMITIVES_RLIB"
```
