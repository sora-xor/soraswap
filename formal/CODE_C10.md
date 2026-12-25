<!-- SPDX-License-Identifier: Apache-2.0 -->
# C10 asset verification

Run `make verify-lean-c10` with the repository's local compiler prerequisites
and the toolchain pinned in [lean-toolchain](lean-toolchain). The target
creates a fresh directory under `artifacts/`, copies the contract sources
and manifest there, and calls [compile_contracts.sh](../scripts/compile_contracts.sh)
with the local profile and `iroha.ivm.c10.v1`. It retains the directory
and prints its path. No accounts, network, deployments or key material
are required.

For a repeated check of an existing C10 build, run the commands below.
Replace the last argument with the directory that contains the copied
manifest, contracts and `artifacts/compiled`. Omit `--build-root` to read
the repository's normal build directory. The recheck compares the exact
manifest and sources, checks the image set and import order, then re-reads
all inputs. Both fresh build targets also run the compiler.

```sh
(cd formal && lake build SoraSwap.CodeC10Expressions SoraSwap.CodeC10Physical \
    SoraSwap.CodeC10Locations SoraSwap.CodeC10Prefixes \
    SoraSwap.CodeC10ByteAudit SoraSwap.CodeC10ByteExamples SoraSwap.CodeC10Predicates \
    SoraSwap.CodeC10FrameExamples SoraSwap.CodeC10MemoryChecks SoraSwap.CodeC10GuestAssets \
    SoraSwap.CodeC10FrameTree SoraSwap.CodeC10FrameChecks SoraSwap.CodeC10FrameDispatch \
    SoraSwap.CodeC10OwnerMapChecks SoraSwap.CodeC10OwnerChecks SoraSwap.CodeC10OwnerEvidence SoraSwap.CodeC10OwnerCursors \
    SoraSwap.CodeC10ScrubChecks \
    SoraSwap.CodeC10ScrubReplayTree \
    SoraSwap.BridgeRetirementBatch SoraSwap.BridgeVaultExample SoraSwap.BridgeCheckpoint \
    SoraSwap.BridgeRestart SoraSwap.BridgeResume SoraSwap.BridgePostedExamples SoraSwap.BridgeGuest \
    SoraSwap.BridgeDisclosure SoraSwap.BridgeReview SoraSwap.BridgeWritePrivacy \
    SoraSwap.BridgeStorageEffect SoraSwap.BridgeStorageOrigin \
    SoraSwap.BridgeStorageJournal SoraSwap.BridgeStorageChecks \
    SoraSwap.KeyedPosting SoraSwap.KeyedCoverage SoraSwap.KeyedWorldChecks SoraSwap.KeyedAssetChecks \
    SoraSwap.EventLink SoraSwap.EventChecks \
    SoraSwap.QuantityOrigin SoraSwap.QuantityChecks \
    SoraSwap.PurposeExecution SoraSwap.PurposeChecks \
    SoraSwap.PurposeRevocation \
    SoraSwap.GrantChecks \
    SoraSwap.LifeChecks \
    SoraSwap.ExportChecks \
    SoraSwap.EmissionSource SoraSwap.ReceiptChecks SoraSwap.ShoutExamples \
    SoraSwap.NoticeCoverage SoraSwap.OptionsStreamExamples \
    SoraSwap.OptionsCheckpoint SoraSwap.OptionsFinishExamples \
    SoraSwap.OptionsJourneyExamples SoraSwap.OptionsOracleExamples \
    SoraSwap.CodeCustody SoraSwap.CodeC10ExportPrivacy SoraSwap.CleanupExamples SoraSwap.CleanupPrivacy \
    SoraSwap.PrivateSampleExamples SoraSwap.FirstCustody \
    SoraSwap.FragmentBudget SoraSwap.FragmentWindows SoraSwap.FragmentSecrets \
    SoraSwap.BranchPartitionExamples \
    SoraSwap.FragmentOutput SoraSwap.FragmentExamples \
    SoraSwap.ProfileExposure SoraSwap.ProfileSettlement SoraSwap.ProfileReply SoraSwap.ProfileRecords \
    SoraSwap.CodeC10TagWords SoraSwap.CodeC10TagChecks SoraSwap.CodeC10InputChecks SoraSwap.NumericStageExamples \
    SoraSwap.CodeC10DisclosureChecks SoraSwap.CodeC10JournalChecks SoraSwap.CodeC10NestedChecks \
    SoraSwap.CodeC10ArgumentAdmission SoraSwap.CodeC10ArgumentIsolation SoraSwap.CodeC10ArgumentChecks \
    SoraSwap.CodeC10ChildIsolation SoraSwap.CodeC10ChildChecks \
    SoraSwap.CodeC10DeliveryOutput SoraSwap.CodeC10DeliveryChecks \
    SoraSwap.CodeC10RollbackTree SoraSwap.CodeC10RollbackFinish \
    SoraSwap.CodeC10RollbackHandoff SoraSwap.CodeC10RollbackChecks \
    SoraSwap.CodeC10CallChecks SoraSwap.CodeC10CallRestrictions SoraSwap.CodeC10ReturnChecks \
    SoraSwap.CodeC10PrincipalLedger SoraSwap.CodeC10PrincipalChecks SoraSwap.CodeC10PrincipalIsolation \
    SoraSwap.CodeC10PriceReceipt SoraSwap.CodeC10PriceChecks \
    SoraSwap.CodeC10HostEffects SoraSwap.CodeC10HostReaderPrivacy \
    SoraSwap.CodeC10IntervalOutput SoraSwap.CodeC10IntervalChecks \
    SoraSwap.CodeC10GuardedImage SoraSwap.CodeC10GuardedExecution \
    SoraSwap.CodeC10Guarded SoraSwap.CodeC10Sale \
    SoraSwap.CodeC10SaleOrder SoraSwap.CodeC10SaleHelper \
    SoraSwap.CodeC10SaleChecks \
    SoraSwap.CodeC10SpecialImage SoraSwap.CodeC10SpecialMachine \
    SoraSwap.CodeC10SpecialExecution SoraSwap.CodeC10SpecialEffects \
    SoraSwap.CodeC10Moves SoraSwap.CodeC10MovePrivacy \
    SoraSwap.CodeC10MoveChecks \
    SoraSwap.CodeC10MoveJournal SoraSwap.CodeC10MoveOpening \
    SoraSwap.CodeC10MoveEvidence SoraSwap.CodeC10MoveOpeningChecks \
    SoraSwap.CodeC10MoveReleaseHistory SoraSwap.CodeC10MoveRelease \
    SoraSwap.CodeC10MoveReleaseExamples \
    SoraSwap.CodeC10MoveStatePrivacy SoraSwap.CodeC10MoveStatePrivacyChecks \
    SoraSwap.CodeC10StateTrace SoraSwap.CodeC10ReserveTrace \
    SoraSwap.CodeC10ReservePacket SoraSwap.CodeC10ReserveStore \
    SoraSwap.CodeC10ReserveFunding SoraSwap.CodeC10ReservePrivacy \
    SoraSwap.CodeC10HubLayout SoraSwap.CodeC10HubBook \
    SoraSwap.CodeC10HubBacking SoraSwap.CodeC10HubPrivacy \
    SoraSwap.CodeC10HubQuote SoraSwap.CodeC10HubTransition \
    SoraSwap.CodeC10HubHistory SoraSwap.CodeC10HubReturn \
    SoraSwap.CodeC10HubProtection SoraSwap.CodeC10HubReceipt \
    SoraSwap.CodeC10HubCellChecks SoraSwap.CodeC10HubPrivacyChecks \
    SoraSwap.CodeC10HubReturnChecks SoraSwap.CodeC10HubChecks \
    SoraSwap.FundingIndex SoraSwap.FundingUnits \
    SoraSwap.FundingCausality SoraSwap.FundingJournal \
    SoraSwap.FundingPorts SoraSwap.FundingPath \
    SoraSwap.FundingRoute SoraSwap.FundingPassage \
    SoraSwap.FundingReport SoraSwap.FundingChecks \
    SoraSwap.CodeC10WriterFields SoraSwap.CodeC10WriterInventory \
    SoraSwap.CodeC10WriterPrivacy \
    SoraSwap.FeeHistory SoraSwap.DlmmExecutionBounds SoraSwap.DlmmReturn \
    SoraSwap.DlmmPayment SoraSwap.DlmmRules \
    SoraSwap.DlmmSeries SoraSwap.DlmmGross SoraSwap.DlmmLegExamples \
    SoraSwap.DlmmExposure SoraSwap.DlmmVerify \
    SoraSwap.DlmmPaymentExamples SoraSwap.DlmmVerifyExamples \
    SoraSwap.DlmmPosition SoraSwap.CodeC10DlmmSlot \
    SoraSwap.CodeC10DlmmHolding SoraSwap.CodeC10DlmmWitness \
    SoraSwap.CodeC10DlmmSlotChecks \
    SoraSwap.CodeC10Cells SoraSwap.DlmmCustody \
    SoraSwap.CodeC10DlmmLayout SoraSwap.CodeC10DlmmBook \
    SoraSwap.CodeC10DlmmFills SoraSwap.CodeC10DlmmSequence \
    SoraSwap.CodeC10CellsChecks SoraSwap.DlmmEdit \
    SoraSwap.CodeC10DlmmChanges \
    SoraSwap.DlmmSlots SoraSwap.CodeC10DlmmRoster \
    SoraSwap.VaultBatch SoraSwap.VaultAmounts \
    SoraSwap.CodeC10VaultBook SoraSwap.CodeC10VaultAudit \
    SoraSwap.VaultBatchExamples SoraSwap.CodeC10VaultPrivacy \
    SoraSwap.EdSentExample SoraSwap.AssetPermitQuotes SoraSwap.AssetRoutes \
    SoraSwap.CodeC10PrivateReads SoraSwap.CodeC10N3xLocality SoraSwap.CodeC10N3xViews SoraSwap.CodeC10HostCuts \
    SoraSwap.CodeC10Registry \
    SoraSwap.CodeC10ComputeFailure SoraSwap.CodeC10RoutePool SoraSwap.CodeEpochRows \
    SoraSwap.CodeEpochWindows SoraSwap.CodeEpochScanIsolation SoraSwap.CodeEpochClose \
    SoraSwap.CodeC10PoolKeys SoraSwap.CodeC10PoolSwap SoraSwap.CodeC10RoutedSwap SoraSwap.CodeC10DlmmInvocation SoraSwap.CodeC10DlmmJournal)
python3 -B scripts/check_asset_continuity.py
python3 -B scripts/check_fee_history.py
python3 -B scripts/check_exact_pips.py ../iroha
python3 -B scripts/check_profile_routes.py
python3 -B scripts/check_profile_login.py
python3 -B scripts/compare_owner.py ../iroha
python3 -B scripts/compare_scrub.py ../iroha
python3 -B scripts/compare_tags.py ../iroha
python3 -B scripts/check_private_records.py ../iroha
python3 -B scripts/check_bridge_comparisons.py ../iroha
python3 -B -m unittest discover -s tests -p 'test_bridge_comparisons.py'
python3 -B scripts/check_bridge_storage.py ../iroha
python3 -B -m unittest discover -s tests -p 'test_bridge_storage.py'
python3 -B scripts/check_keyed_rows.py ../iroha
python3 -B -m unittest discover -s tests -p 'test_keyed_rows.py'
python3 -B scripts/check_numeric_stages.py ../iroha
python3 -B -m unittest discover -s tests -p 'test_numeric_stages.py'
python3 scripts/check_c10.py --iroha-root ../iroha --build-root /path/to/build
```

The regression tests can also take a directory of compiled images with
`SORASWAP_C10_ARTIFACTS=/path/to/build/artifacts/compiled python3 -m unittest discover -s tests -p 'test_c10_*.py'`.
The synthetic cases exercise reserved bits, signed offsets, unknown host
operations, incorrect bindings, missing paths, wrong roles and modified
transfer instructions. The C10 runner also runs `test_fill_*.py` against
the same generation, including the pool's native record, budget and
source map.

## DLMM pool swaps and private results

The [generator](../scripts/check_c10.py) requires the pool in a complete
bundle. It audits 12 pool, three router and seven history and disclosure
theorems. They use the same local files, source policy, public directory and target table.

| Evidence | What it establishes |
| --- | --- |
| `poolImage`, `poolPrincipal` | The execution account, quote and three swap roots match the checked directory and access policy. The only reachable principal service from those writers is transfer. |
| `poolArithmetic`, `poolPlan`, `poolQuote` | Both price directions and the planner agree with the forward traversal under a valid index. Quotes have no asset actions. |
| `poolPosting`, `poolPrivacy`, `poolReject` | The posting loop reads the allocated rows in order. Varying unrelated memory preserves its result and read addresses. The first fee with zero shares terminates the read prefix. |
| `poolOrder`, `poolRollback`, `poolSettlement` | The planner's handle produces the recorded rows. The two decoded transfers settle the actual spend and payout. Failure preserves balances, cursor and fee inventory. |
| `routedSwaps`, `routedChild`, `routedCommit` | All three router call sites have checked pool destinations. The pool proposal supplies the inner transfers. All four legs must succeed for state changes to commit. |
| `poolKeys` | With the same arguments and host inputs, scratch changes preserve guest observations. Passing disclosure checks cover the returned bytes and their supplied context at every prefix. |
| `dlmmPrograms`, `dlmmHistories` | A checked router is present. Each swap in an audited history has a corresponding pool program and exact operation list. Replay reproduces the ledger, physical cursor and inventory. |
| `dlmmRelease` | The same state proofs used in verification supply the private paths and values to the disclosure check. All approving keys in the verified notices are included automatically. |
| `dlmmSigners` | For a reviewed history, each posted batch has an earlier release of the same request. Every approving key in the enclosing history is protected by the fragment check. |
| `dlmmPayout` | The quantity at the returned pointer equals the verified trader credit and meets the minimum. The check screens the pointer and pointed bytes together with adjacent reads. |
| `dlmmInvocation` | The signed payload initializes the approved writer. A routed swap must reach the selected pool through a live dispatch whose installed quantities match the approved amount and minimum. The same executions must issue the approved transfers, pass queue replay and return the verified payout. |
| `dlmmJournal` | The selected swap has an earlier signed browser request at its position in the full journal. The same service requests reproduce the balance and supply changes on both ledgers, including the trader’s credit. |

The [pool proof](CODE_POOL.md) uses separate instruction projections
with typed boundary values. The [router composition](SoraSwap/CodeC10RoutedSwap.lean)
uses a common venue, pool address and snapshot, valid list allocation
and linked share inventory. Host service semantics, address resolution,
authorization, history persistence and atomicity are premises. The
[return check](SoraSwap/CodeC10PoolKeys.lean) requires a complete
credential set for used and declared idle signers. It covers only the
specified private strings, encodings and observed bytes. It gives no
guarantee for unobserved logs, timing, hardware or cryptographic strength.

[History replay](SoraSwap/CodeC10DlmmReplay.lean) uses the opening
venue to construct the typed caller, vault, asset and router fields.
The [offline release check](SoraSwap/CodeC10DlmmRelease.lean) selects
one swap by index from the entire checked history. It requires
position and market proofs against the same sequence of state roots.
The [disclosure check](SoraSwap/CodeC10DlmmDisclosure.lean) scans every
contiguous fragment of the joined stream, including fragments crossing
read boundaries. If any approving key is missing, the release fails even
with empty signer events and no additional idle signers. See the
[scope and assumptions](CODE_POOL.md#data-and-key-boundary).

For pointer-valued swap results use
[CodeC10DlmmPayout.check](SoraSwap/CodeC10DlmmPayout.lean).
It uses the codec at the selected history index to read a quantity
from final guest memory. Missing rows, absent codecs, an inaccessible
envelope or a different amount cause rejection. This stronger check
includes the quantity bytes in the disclosure scan.

[CodeC10DlmmInvocation.check](SoraSwap/CodeC10DlmmInvocation.lean) also
constructs the invocation from the history. It selects a browser
payload for the posted ticket, checks agreement of duplicate sends and
installs the argument record. For a router method the caller specifies
the dispatch index and supplies the child environment. The checker
replays that site, matches its address to the pool in the state proofs,
installs the captured arguments and checks their values at child entry.
The [delivery proof](SoraSwap/CodeC10DlmmDelivery.lean) checks the same
quantity bytes at the pool return, after publication to the router and
at the router return. Both returned pointer tables and both quantity
envelopes are screened together. An accepted direct swap uses the browser
invocation itself.

The [service trace](SoraSwap/CodeC10DlmmTrace.lean) requires exactly
two principal transfers for a direct swap. A routed swap has one outer
transfer on each side of a single pool dispatch. The pool contributes
the two inner transfers. The [reader](SoraSwap/CodeC10DlmmOperands.lean)
uses each issuing guest's register bank and memory immediately before
that service. [Posting](SoraSwap/CodeC10DlmmPosting.lean) requires the
ordered operations to equal the approved batch, then replays the host
queue with the supplied origins, prices and limits.

The [packet check](SoraSwap/CodeC10DlmmPackets.lean) screens the original
return stream and a second stream with all four envelopes of each payment
inserted before the pool pointer. It returns only the original bytes.
[Journal replay](SoraSwap/CodeC10DlmmJournal.lean) proves the credit at
the corresponding position in the full signer ledger. The market and
signer ledgers can have different opening balances.

See the [operands and queue tests](../tests/test_c10_dlmm_operands.py),
[interleaved history test](../tests/test_c10_dlmm_journal.py),
[direct and routed tests](../tests/test_c10_dlmm_invocation.py) and the
[two-guest delivery fixture](../tests/test_c10_dlmm_delivery.py).

## Compiler comparison

Lean accepted **4,047 source obligations and 16,930 bytecode obligations**
for the 20 local C10 contracts. The comparison covered **370 of 370
public functions**. A separate source replay checked the same 4,047
obligations with arbitrary opening queued balances and supplies.
The checker matched 966 source clauses at their original locations.
All 20 compiled images and all four direct imports matched the comparison
reports byte for byte. These counts come from the current C10 exports.

All 20 contracts were compared again after the fixes of December 2026.
Cover, options and perpetuals were compared once more after they gained
the recorded reserve, the slot rule and the margin guarantees. The
images of the other 17 contracts did not change.
For the [epoch auction](AUCTION_RESUME.md) and
[perpetual funding](SoraSwap/FundingAccrual.lean) the comparison also
shaped the code: the price search takes at most two prices per call, and
the funding of an interval is one product and one division. Earlier
versions exceeded the limits of the path enumeration.

The [public access check](../scripts/check_asset_access.py) covered
all 87 entrypoints that can reach principal asset writes, including
through imports. Of these, 86 can transfer, four can mint, three can
burn and one can register an asset definition. These sets overlap.
The 87 entrypoints have 606 public postconditions with 1,299 checked
instances across their returns. As the [coverage table](ASSET_COVERAGE.md)
details, 80 have explicit final balance and supply conditions. Seven
delegate writes and require additional reasoning about their callees.

Run `make verify-lean-c10-compare` to require the checks above plus
Kotodama comparison of every public function. Use the Iroha checkout
with the C10 branch, store and return scheduling changes in
`crates/kotodama_lang/src/verify/bytecode` and the shared map traversal
in `crates/kotodama_verify/src/search.rs`. Rebuild `koto` from that
checkout and install both repositories' pinned Lean toolchains.
The local comparisons used the following build settings to reduce
proof search time. The standard compiler path for this checkout is
`../iroha/target/debug/koto`.

```sh
(cd ../iroha && NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked \
    --config 'profile.dev.package.kotodama_lang.opt-level=2' \
    --config 'profile.dev.package.kotodama_verify.opt-level=2' \
    -p kotodama_toolchain --bin koto)
```

The [driver](../scripts/verify_contract_proofs.py) uses the copied source
tree for both `koto verify --bytecode --include-artifacts` and a separate
`--queued-ledger` pass. It requires certificate replay, the reviewed
[obligation digests](contracts.toml), complete public names, the principal
asset postconditions and their call graph. Lean checks the catalog of
compared bytes against the local files, including imported images.
The driver rechecks the inputs before reporting success.

[ComparisonSupport.lean](ComparisonSupport.lean) proves the implication
reuse rule under Iroha's Kotodama semantics. A proof can cover a later
attempt with the same goal when each premise of the checked proof occurs
in that attempt. This works across batches and extensions of the same
formula table that preserve the previous nodes. The proof includes
counterexamples for dropping a required premise and changing the table.
The verifier still has to enumerate the actual paths and associate their
identifiers with the correct formulas. The Lean model takes that
association as input.

Comparison assumes the modeled host and initial storage, sufficient
runtime resources, authenticated deterministic dispatch, isolation and
no reentry. Queued effects exclude network and admission fees and
external triggers. Each child needs its own local proof. The caller treats
its result and effects as opaque under a common dispatch history.
This command cannot supply image observations for a deployment or replace
`make verify-lean-bytecode` and its additional module requirements.

For the separate caller and callee proofs, pass the retained build
directory to the [linked checker](../scripts/check_linked_bytecode.py).
Use the same compiler and checker as in the comparison.

```sh
python3 -B scripts/check_linked_bytecode.py ../iroha/target/debug/koto \
  ../iroha/formal/lean --build-root /path/to/build
```

The checker binds the pool, router, liquidity executor, sale factory
and hook proofs to the same compiled files. It also checks a second
hook specification for direct TWAMM payments without imported guarantees.
The optional build root selects both the compiled callees and their
manifests. Omitting it uses the repository build.

Lean accepted the following additional specifications on the isolated
C10 tree. The first five rows cover 110 public functions already in the
370 above. The last row checks the same hook bytecode again.

| Specification | Public functions | Source obligations | Bytecode obligations |
| --- | ---: | ---: | ---: |
| Pool | 29 | 1,584 | 1,189 |
| Router | 19 | 88 | 399 |
| Liquidity executor using pool guarantees | 9 | 5 | 171 |
| Sale factory | 32 | 109 | 1,856 |
| Hook with imported guarantees | 21 | 553 | 1,050 |
| TWAMM payments without imported guarantees | 21 | 419 | 1,050 |

The image check matched the five reports and their imported targets
to the compiled files, then passed again with the independent payment
report in place of the hook report. A separate source replay checked
five ordinary executor obligations. Hiding the pool left exactly three
executor claims about balances and supply unproved.

### Replaying the pool, auction, perpetuals and hook

The pool uses a short-circuit test when checking the price impact.
Depending on the layout, an arm either jumps to the common test or falls
through to it. The verifier counts from the arm to allow for that
optional jump.
Both arms must reach the proposed instruction with compatible frames.
Lean checked 1,569 source claims and 1,189 bytecode claims across 29
public pool functions.

The C10 comparison covers all 13 auction, 39 perpetuals and 21 hook
entrypoints. These runs replayed 825, 3,435 and 1,050 bytecode claims
respectively. The independent TWAMM payment run checked 419 source
claims against the same 1,050 bytecode claims as the hook. The
`native_twamm_tick` comparison checked all 50 of its claims, including
queued effects and map positions. On a repeated dispatch the verifier
joins both paths of a literal selection before testing the selected
integer. This preserves the source expression on the first iteration
even if no enclosing branch is needed there. Neither proof-search
limits nor checks on the resulting certificates were relaxed.

## Signed positions and rollback

After generating `C10Publication`, the [publication runner](../scripts/check_c10_publication.py)
checks [custody](C10PrincipalCustody.lean), [position and state](C10PrincipalChain.lean),
[successful output review](C10PrincipalPrivacy.lean) and
[native rollback](C10PrincipalRollback.lean) in order. The modules
depend on the generated C10 evidence. Importing the core library alone
does not run this part of the verification.

The [receipt guide](WRITER_RECEIPTS.md#one-position-through-native-settlement)
explains the successful and rejected cases. The
[privacy guide](PRIVACY.md#reconstructing-secrets-from-separate-outputs)
describes the extra local checks, their inputs and the observer model.

## Scope of the local result

The local C10 build used an Iroha checkout at `7e8dd27921`. Its compiler,
verifier and VM crates equal those at `73216ee07e` and `cf0ee26667`. The
20 files contain **99,746 instructions** and **370 public entrypoints**. The
certificate supplies 107 static paths from public roots to transfer,
mint, burn, registration or nested-call services. The reviewed
[origin sets](asset_roots.toml) count 87 distinct public writers across
the declared import graph. Some entries can perform several operations.

| Layer | What Lean checks |
| --- | --- |
| [Header](SoraSwap/CodeC10Header.lean) | The 48-byte C10 prefix, ABI, mode, section lengths, CNTR checksum, unique entry names and aligned byte PCs, and literal table extent. |
| [Words](SoraSwap/CodeC10Word.lean) | All admitted encodings, five-bit registers, reserved bits and signed offsets. Decoding followed by encoding recovers the exact word. SCALL uses all 24 bits. |
| [Control flow](SoraSwap/CodeC10Flow.lean) | A label at each word includes its own effects and every successor's effects. Calls include the continuation. [Byte replay](#strict-byte-replay) checks the protected stack and derives each symbolic step. |
| [Images](SoraSwap/CodeC10Image.lean) | The original little-endian words, valid entrypoints, closed syscall list, and a checked static path for every claimed operation bit. |
| [Source plans](SoraSwap/CodeC10Policy.lean) | Both directions of the correspondence between the public directory and the plans from the source scanner. |
| [Traces](SoraSwap/CodeC10Trace.lean) | A reached principal service requires a mutable caller with the corresponding permission. Supply operations require the listed issuer. Declared nested calls preserve those restrictions. |
| [Nested calls](SoraSwap/CodeC10Targets.lean) | All 14 call sites, five setup instructions, the binding loaded into register 11, method ordinals, three child image hashes, and 22 static paths from 14 public callers. |
| [Dispatch](SoraSwap/CodeC10Dispatch.lean) | Every reached call site has a unique table row. Its binding selects a child allowed by the source. Permission and read-only restrictions follow through arbitrary chains of those calls. |
| [Call chains](SoraSwap/CodeC10Chain.lean) | Every nested step carries the exact loaded child and entry selected by the parent binding. The kernel checks uniqueness of the 370 qualified names. No digest injectivity assumption is needed. |
| [Direct writes](SoraSwap/CodeC10Catalog.lean) | The source inventory has 34 transfers, four mints, three burns and one registration. Each write has a unique instruction address and a unique method and ordinal. |
| [Selection](SoraSwap/CodeC10Selection.lean) and [publication](SoraSwap/CodeC10Publish.lean) | The catalog has 159 named operands, 449 setup instructions and 586 publication instructions. Registration uses the checked SALE literal at index 69, fractional scale 28 and single issuance. |
| [Reached writes](SoraSwap/CodeC10Entry.lean) | Each physical asset instruction corresponds to a source write. The checker requires a balanced call and return path for every public entry and site pair it claims. The local generator supplies 109 such paths. |
| [Delegated writes](SoraSwap/CodeC10Delivery.lean) | A trace through any number of bound children has a terminal frame with the same operation permission, an identified source write and a sequential setup. The proof relates the incoming symbolic values to the publication log and the service registers. |

[The generator](../scripts/check_c10.py) proposes the labels and paths.
The Lean kernel checks the witnesses against the bytes. Even unreachable
words must decode and satisfy the service restrictions. A static path can
combine mutually exclusive data conditions. The existence of such a path
does not imply that a transaction will succeed.

## Strict byte replay

The generated `byteControl` theorem applies the [byte audit](SoraSwap/CodeC10ByteAudit.lean)
to the same loaded files, source plans and child table as `imageCoverage`.
Start at a certified entry and supply one register observation for each
instruction before the service. Each replay reads instructions from the
original file. It records the visited byte PCs in reverse order.

1. [Address conversion](SoraSwap/CodeC10BytePC.lean) excludes the 48-byte
   header from IVM memory and retains the directory before the instructions.
   Live word indices have distinct, in-bounds byte addresses. The end of
   code is outside the live range. For an expected address `p`, the runtime
   alignment mask accepts exactly the raw links in `[p, p + 4)`.
2. [One step](SoraSwap/CodeC10ControlStep.lean) evaluates equality, signed
   and unsigned comparisons, signed displacements and strict call and
   return rules. A private call saves the next byte PC and writes x1.
   A return checks the aligned x1 against the protected continuation
   or the outer sentinel. HALT is rejected. Services 2 and 4 stop the
   projection as aborts.
3. [Prefix replay](SoraSwap/CodeC10ByteTrace.lean) starts with the sentinel
   in x1 and checks each control decision. It reconstructs the current
   word, every saved continuation and the ordered visits. Returning from a
   helper does not restore x1 automatically. The next return must pass
   its own check. [Examples](SoraSwap/CodeC10ByteExamples.lean) exercise
   nested calls, misalignment and rejection.
4. [Asset routes](SoraSwap/CodeC10ByteAssets.lean) use that history for
   the exact setup of the terminal write. The proof identifies one source
   method and ordinal, derives permissions at both ends of the route and
   excludes writes through read-only entries. Each host dispatch must
   honor the selected child binding.
5. The [publication replay](#replay-public-signing-vectors) also checks
   `byteReceipts`. Its [native receipt proof](NativeC10ByteReceipt.lean)
   derives both the principal event histories and the nested dispatch
   histories from replays before applying the signed payment theorem.
   Host interpretation, complete captures, ledger alignment and signer
   checks remain premises.

The [predicate certificate](SoraSwap/CodeC10Predicates.lean) scans every
word, including unreachable code. In the reviewed build all 3,282
conditional branches test for zero or compare signed values. For the
precise two-run assumptions see [control observations](PRIVACY.md#control-observations).

The `byteControl` replay projects control only. Register observations outside the
constant x0 and the initial or just-written link are supplied. Other
instructions can change them. The model assumes the prepared cache and
memory match the file, faithful observations and successful non-control
checks, including gas, frame metadata, privacy checks and host completion.
The additional result check below requires a frame and its successful
write history at return. An accepted control projection
alone cannot establish a successful IVM execution or ledger commit.
[Runtime source checks](../scripts/check_code_flow.py) detect changes in
reviewed Rust fragments. The correspondence to the running VM remains
an assumption.

The transaction checks follow Iroha's borrowed admitted entrypoint
into the execution overlay. They cover the request header rules, the
credential checks they dispatch to, and the selection of a completed
root scope read for an unmetered ingress quote. The signed payment
results concern ordinary contract calls. They make no claim about
genesis scheduling, resource availability or the contents of a live
authorization view. The [registration check](../scripts/check_native_registration.py)
also pins the C10 register copies, wide instruction encoding and syscall
emission used to register an asset.

### Returning initialized bytes

The generated `frameReturns` theorem combines strict byte replay with
[result validation](SoraSwap/CodeC10FrameReturn.lean). Given the active
frame, successful writes since its creation and the observed registers,
`close` checks the return instruction and link, the restored stack pointer
in x31 and the declared result base and word count in x10 and x11.
Each accepted result word consists entirely of initialized bytes.

* [Bitmap arithmetic](SoraSwap/CodeC10Bitmap.lean) splits each half-open
  range at bitmap byte boundaries. Its masks cover exactly the requested
  guest bytes and fit in the allocated bitmap.
* [Region history](SoraSwap/CodeC10Region.lean) starts with a fresh zero
  bitmap. Overlapping stores accumulate coverage. Every accepted byte
  equals its most recent recorded value regardless of earlier memory.
* [Guest access](SoraSwap/CodeC10FrameAccess.lean) checks read-only
  arguments, write-only results, initialized stack reads and exclusions
  for the active frame and its ancestors. The host reads initialized
  result words through a separate trusted interface. A completed child
  makes exactly its returned range available to the parent's stack.
* [Examples](SoraSwap/CodeC10FrameExamples.lean) include a one-byte hole
  between stores, an overlapping final store, an old caller value,
  an ancestor table crossing and an incorrect result pointer.

The frame descriptor must be the one installed for the callable. The
model requires a complete newest-first list of successful writes with
their actual bytes and no intervening reset or unrecorded overwrite.
The runtime still validates types, ordinary memory permissions and
public visibility. Newly written data can itself be sensitive. These
results concern memory reuse, separate from the checks on public output.

## Computing a guest execution

The `guestCatalog` and `guestAssets` theorems use the same compiled
images as `byteControl`. [The catalog](SoraSwap/CodeC10GuestCatalog.lean)
checks every instruction in each image, including unreachable words.
It requires a supported effect, a matching literal descriptor for each
literal load, strictly increasing callable PCs in range and a callable
row for every public entry and every direct call. Coverage describes
what the interpreter can attempt. A step can still reject.

In the reviewed build, 99,746 instructions use 17 opcodes. The 621
callable rows cover 370 public and 251 private functions. There are
11,104 pointer loads and 2,621 integer loads. These counts refer to the
current bundle. Lean checks the proposed scan depths and row counts.

1. [CS1 decoding](SoraSwap/CodeC10Schema.lean) reads exactly the declared
   nodes and consumes the complete type description. The width proof
   runs in both directions. Products sum their children, each list uses
   one handle and Unit occupies one word. The supported named structure
   is the seven-field DLMM position. This is a width check. Value typing
   and the meaning of individual handles require separate checks.
2. [The directory](SoraSwap/CodeC10Directory.lean) reads CNTR field 9,
   converts the byte PC to a word index and checks the declared stack
   allocation. It builds argument and result ranges from x10 through
   x13 and checks both word counts. The stack origin comes from x31.
3. [The guest](SoraSwap/CodeC10Guest.lean) takes an entry, the prepared
   initial registers and memory, a gas limit and a host function. The
   gas limit determines the initial stack top. The host receives a
   service ordinal and number, registers and a permission-checked byte
   reader. It can reject or return register updates and stores. The
   [instruction model](SoraSwap/CodeC10GuestISA.lean) covers wrapping
   arithmetic, comparisons, literal values, aligned memory operations
   and services. Pointer addresses exclude the 48-byte file header.
4. [Memory access](SoraSwap/CodeC10MemoryPort.lean) checks reads and
   writes against the active frames. The interpreter computes the
   stack, store history and next registers. Child returns expose just
   the initialized result range to the parent. The root can release
   bytes only at a valid outer return with its original table. A run
   of length `n` reaches the boundary before the next instruction.
5. [Asset proofs](SoraSwap/CodeC10GuestAssets.lean) derive the control
   history from that run and apply the source and permission theorems
   at each computed service. A captured event must match the three
   live argument registers for a mint or burn, or the five for a
   transfer or registration. The proof then equates the typed request
   from the capture with decoding those live registers. Unused
   registers can differ.
6. The public signing vector replay also checks `guestReceipts`.
   [This theorem](NativeC10GuestReceipt.lean) requires computed guest
   prefixes for the dispatches and principal calls and derives the
   previous byte receipt premises. It preserves the order of captured
   inputs and proves the live decoder equality for every input.

[Two compiled examples](C10GuestExamples.lean) run in the public vector
replay. The N3x getter returns a supplied handle or reaches abort
service 4. The cover reserve example reaches a transfer with all five
registers checked, decodes its quantity and accounts, and exercises
both acceptance and host refusal. Host replies and handles are synthetic.
The [memory tests](SoraSwap/CodeC10MemoryChecks.lean) cover malformed
schemas, exact DLMM layouts and stack reuse.

The [privacy theorem](PRIVACY.md#guest-returns-and-credentials) allows
stale storage to vary throughout a run. The additional
`resultDisclosure` theorem covers an offline scan of exact returned
table bytes together with adjoining readbacks.

The model assumes faithful preparation of roots and inputs, host effects,
capture order, dispatch resolution, pointer interpretation and matching
VM behavior. It models frame permissions separately from ordinary heap
and device permissions. Gas charging, runtime admission of individual
values and memory protection tags can impose further restrictions.
Separate invocation witnesses do not prove that a recorder saw every
effect or that a transaction committed. Reviewed source hashes detect
changes in the Rust implementation. They provide no proof of equivalence
between Rust execution and Lean.

## Reconstructing frame bytes

The [second guest interpreter](SoraSwap/CodeC10FrameMachine.lean)
replaces the backing stack, root arguments and root results with zeros
in the memory array. It keeps the immutable input separately. Both
interpreters run the same instructions with the same host.

* [FrameSetup](SoraSwap/CodeC10FrameSetup.lean) derives the table bounds
  from successful signed argument selection and child installation.
  A general invocation must pass setup with both tables below the stack
  floor.
* [FrameLedger](SoraSwap/CodeC10FrameLedger.lean) tracks the active
  frame and suspended callers through writes, calls and returns. While
  a helper runs, its result area is the only part of its caller's
  protected memory that can differ from the saved bytes.
* [LastWrite](SoraSwap/CodeC10LastWrite.lean) selects the newest store
  covering each byte, including overlapping writes. The
  [reader](SoraSwap/CodeC10FrameReader.lean) uses the local log for
  stack and result bytes, the parent log for helper arguments, the
  separate input for root arguments and the ordinary heap elsewhere.
  The same access checks authorize or deny reads. On a successful
  return, [both logs](SoraSwap/CodeC10FrameWords.lean) reconstruct the
  same little-endian words across the frame change.
* `executed` and `returns` prove equality after projecting the byte
  machine's state and equality of the complete return values for any
  step count. [FrameCalls](SoraSwap/CodeC10FrameCalls.lean) preserves
  service order and child request bytes. [FrameTree.equal](SoraSwap/CodeC10FrameTree.lean)
  preserves the whole synchronous call tree and all rejections for
  every replay budget and list of host choices.

[FrameReceipts.compared](C10FrameReceipts.lean) proves equality of
the two native child receipt checks. For the compiled bundle,
`published` recovers the signed payment and settlement conclusions.
`responses` connects an accepted captured response to the same journal
and [signer checks](PRIVACY.md#reconstructed-guest-state). Each principal
registration, mint, burn or transfer and each dispatch on its path
has a witnessed instruction, step, register bank and byte and word
read ports in both executions. A child without an asset entry still
participates in the tree comparison.

[Helper examples](SoraSwap/CodeC10FrameChecks.lean) use synthetic
host replies. A helper patches overlapping bytes and returns a word
that its caller can read with the backing stack zeroed. In the negative
case one byte is unwritten. The old byte happens to match, but the
result is rejected. A [dispatch example](SoraSwap/CodeC10FrameDispatch.lean)
captures quantities 25 and 20, checks a child transfer's registers and
rejects a different address for the same owner, the wrong method, a
missing child, insufficient fuel and an incomplete child run.

[FramePayments.reserved](C10FramePayments.lean) uses the compiled cover
reserve entrypoint and synthetic host, decoder and balances. For every
choice of stale stack and result bytes, step 82 reaches the same
transfer at service ordinal 14. The model moves 25 units, leaves
supply at 25 and records a charge of 3. Starting with 24 units fails
the balance check. With the refusing host, the invocation produces
no principal journal.

These theorems compare Lean machines. They assume faithful host replies,
an exact catalog and capture, reviewed source bindings, valid queues and
matching opening state for the respective receipt checks. They leave
agreement with an actual runtime and physical memory handling open.

## Ordinary memory and OUTPUT

[OwnerReceipts.publish](C10OwnerReceipts.lean) is an additional offline
check on the signed response. Supply the heap limit and allocated length
in bytes for each source name. The checker clears OUTPUT and restricts
host reads before installing arguments in the root and each synchronous
child. It requires every guest in the resulting tree to finish with the
additional memory checks. A run accepted by the frame interpreter alone
can still fail here.

* [The memory map](SoraSwap/CodeC10OwnerMap.lean) checks the byte count,
  address arithmetic and the first region that covers the entire request.
  Even an empty request at a shared endpoint uses that order. Nonempty
  stores fit in the heap, OUTPUT or stack. The root argument and result
  tables must fit within allocated heap bytes, with an empty argument
  table also allowed at zero.
* [The interpreter](SoraSwap/CodeC10OwnerMachine.lean) checks the whole
  guest word, restricts the host byte reader and checks all stores in
  order. [The copy theorem](SoraSwap/CodeC10OwnerPort.lean) separately
  requires admission of the entire range for a bulk copy. Individual
  byte reads do not establish that a bulk request would succeed.
* [The history proof](SoraSwap/CodeC10OwnerEvidence.lean) connects every
  principal instruction and caller to its checked step. Across any two
  execution prefixes, code, INPUT, unmapped bytes and the earlier OUTPUT
  prefix remain unchanged. The append cursor can skip ahead. Each OUTPUT
  byte is either untouched zero or has a unique instruction and store
  that supplied its value. This buffer is distinct from the ABI result
  table and the captured response.
* [The reader check](SoraSwap/CodeC10OwnerCursors.lean) pairs each
  live principal visit with exactly one typed reader in execution order.
  Its absolute heap cursor must lie between the end of the installed
  allocation and the heap limit for that visit's source. This compares
  bounds. A faithful recording of the actual cursor is still required.
* [The reserve example](C10OwnerPayments.lean) runs the compiled
  `cover.policy_manager.fund_reserve` with a synthetic host and ledger.
  It verifies the same 25-unit transfer at step 82, rejection at a
  24-unit opening balance and no journal on host refusal. Allocating
  only 4096 heap bytes fails because the argument table starts at that
  boundary. The [isolation results](PRIVACY.md#memory-visible-to-a-host)
  explain exactly which initial bytes may change.

For [the signed 0.25-unit example](C10OwnerCover.lean), Lean checks
that the restricted host reads the same 85 amount bytes and reset
preserves the preloaded identities. The compiled execution completes
with both permission checks. The supplied reader cursor passes, and
moving it one byte outside either bound fails. Under the example's
ledger, caller and native receipt conditions the stricter checker returns
exactly the previous captured response. Ledger refusal yields no response.

[The comparison](../scripts/compare_owner.py) runs Lean and extracted
Rust functions on 773 synthetic ranges, including empty, oversized and
overflowing requests. It compares reads, writes, cursor decisions and
their composition with store checks on a 64-bit host. It assumes frame
admission and sufficient backing memory. Source review also pins the
reset during program installation. The comparison samples Rust behavior.
The universal theorems concern the Lean machines. They assume faithful
limits, image and host bindings, capture and initial state. Allocation
failures, diagnostic tracking, physical memory, protection tags and actual
chain execution require separate evidence.

## Checking privacy tags across program loads

[TagReceipts.publish](C10TagReceipts.lean) starts with an earlier VM
snapshot and a list of operations for each guest. It derives private
memory intervals, register data and register tags, then checks cleanup
and prepares the root and child programs. The history for an already
untagged ordinary snapshot must be empty. The private-mode variant
replays the supplied operations in execution order. See the
[operation model](PRIVACY.md#deriving-runtime-privacy-tags) for the
assumptions about capture, allocation and the host.

After preparation, the receipt verifier checks the same ordered native
operations, owner permissions, heap cursors and signer disclosures as
[ScrubReceipts](C10ScrubReceipts.lean). It additionally checks each
guest's complete service history. The accepted C10 header requires
mode zero. Neither GET_PRIVATE_INPUT nor PRIVATE_NUMERIC_VALCOM may
appear anywhere in such a history. Starting from the cleared tags,
[the instruction proof](SoraSwap/CodeC10TagOrdinary.lean) reproduces
the same ordinary guest state with clear runtime tags at every prefix.
For each principal and caller, this includes the bank and precise
service occurrence at the checked cut. Application labels in the typed
reader and the signer disclosure policy are separate constraints.

[TagCover.paymentSelected](C10TagCover.lean) starts with an untagged
register file and no private memory intervals. A synthetic host returns
a private heap pointer. The example spills it, loads it into a second
register and partially overwrites both private ranges with public
bytes. It also clears the original pointer and stack base. Lean checks
the input service number and canonical scalar instruction encodings,
including STORE64 and LOAD64. The three residual bytes and tagged
register are retired before loading the compiled reserve writer. The
program reaches the same 0.25 payment under ledger acceptance for every
84-byte input. A recorder with two free rows refuses cleanup.

[TagCover.integerPayment](C10TagCover.lean) specializes the same proof
to canonical V1 integers with a one-byte mantissa. At record index zero
and kind tag zero, the model checks the numeric frame and computes the
pointer envelope. The write spans 84 bytes and the heap cursor advances
by 88. Four padding bytes stay outside the private range. Even 87
available bytes force refusal. Distinct accepted integers differ in at
least one written byte, with 1 and −1 as explicit witnesses.

For the signed two-account fixture, [TagCover.settlement](C10TagCover.lean)
shows that successful selection with three free diagnostic rows and
a given final ledger is equivalent to the exact authorization, funding
and balance [postconditions](C10CoverBalances.lean). With 0.25 in the
sender account and matching permission, the reserve receives 0.25 and
supply is unchanged. With one unit of 10⁻²⁸ missing, permission denied,
or the sender already spent down to zero, selection fails and the
ledger stays unchanged. Two free rows prevent selection even when the
sender has sufficient funds.

## Field checks for V1 asset amounts

[NumericStage.same](SoraSwap/NumericStage.lean) proves that a reader
which checks the fields individually gives the same optional scalar as
the existing re-encoding check for every list of bytes and every
requested nominal kind. This includes rejection. The proof uses the
following V1 rules.

1. [Read the uncompressed header](SoraSwap/NumericWire.lean), including
   the exact schema, little-endian length, layout flag and CRC-64.
   The integer frame is at most 108 bytes. The decimal and quantity
   frames are at most 109 bytes.
2. Read a four-byte length and up to 64 signed little-endian bytes.
   [NumericSign.minimal](SoraSwap/NumericSign.lean) proves that the
   high-byte test rejects exactly the redundant encodings. Zero uses
   no bytes. The proof also covers the most negative 512-bit integer.
3. [Consume the complete body](SoraSwap/NumericBody.lean). Decimals and
   quantities have one scale byte at most 28. Only quantities require
   a nonnegative value. At positive scale the mantissa must have a
   nonzero final decimal digit. [NumericCanonical.exact](SoraSwap/NumericCanonical.lean)
   proves equivalence to the original text round trip. [NumericProbe](SoraSwap/NumericProbe.lean)
   proves the 128-bit remainder calculation on high-to-low 64-bit
   magnitude limbs implements that test and at most eight limbs suffice.
   The observer theorem concerns admission. It does not prescribe the
   error variant or the work already attempted on a malformed body.
4. [NumericPointer.same](SoraSwap/NumericPointer.lean) extends the result
   to the pointer envelope with its big-endian tag and length, version
   and complete payload digest. [NumericPrivate.selected](SoraSwap/NumericPrivate.lean)
   proves equivalence at any index of a private packet, including an
   incorrect discriminant or a missing row. Only a selected row is read.
   Both compact lengths fit in one byte for every successful V1 record.

[CodeC10NumericAsset.decoded](SoraSwap/CodeC10NumericAsset.lean)
characterizes exactly when the principal reader returns an amount.
The same ledger amount has just one accepted quantity envelope.
For each checked request, `indexed` locates the live guest and captured
state at the principal instruction, with the complete visible operand.
Mints and burns use register 12. Transfers use register 13. Registration
checks its constants without an amount. `settled` ties the ordered list
of these requests to the exact ledger effects of a successful settlement.

[NumericReceipts.responses](C10NumericReceipts.lean) joins this result to
the supplied writer capture, [private input replay](PRIVACY.md#staged-numeric-inputs-and-outputs),
return screening and signing key checks. For the signed reserve fixture,
[NumericCover.exactPayment](C10NumericCover.lean) starts with arbitrary
99-byte records, the size for a one-byte integer. Acceptance and the
target ledger are equivalent to successful decoding, the service budget
bounds and the authorization, funding and balance conditions. A failed
integer decode prevents selection at any record length. The successful
case ties the credited 0.25 to the actual transfer operand.
`NumericCover.extendedPayment` allows any tail of private records.
Only index zero can be consulted. The additional condition is transport
admission of the whole packet, even when later records are malformed.
The [erasure proof](PRIVACY.md#which-private-records-affect-a-response)
also covers nested publication attempts.

[SeedReceipts.responses](C10SeedReceipts.lean) adds the
[embedded seed scan](PRIVACY.md#signing-seeds-in-larger-base64-fields)
at every possible starting offset in the same writer response. The
result covers the approved ticket signer and every used or enrolled
idle signer while retaining the same ordered asset and settlement proof.

### Comparing the numeric decoders

Both C10 workflows run the [offline comparison](../scripts/check_numeric_stages.py).
For a standalone check run the following from this repository.

```sh
(cd formal && lake build SoraSwap.NumericStageExamples)
python3 -B scripts/check_numeric_stages.py ../iroha
python3 -B -m unittest discover -s tests -p 'test_numeric_stages.py'
```

The test set includes both extremes at all 64 signed widths, redundant
sign extensions with fresh checksums, scaled zero, negative quantities,
multiword decimal probes, malformed lengths, nominal type substitutions
and individual byte changes. The checker compares Lean values, kinds,
scales and refusals with the fixture expectations. It also checks
selected Rust source fragments.

To include a Rust run, build [the comparison executable](../scripts/numeric_stage_oracle.rs)
using the Iroha toolchain and libraries from a single build as described
in the file. Pass its path with `--oracle "$work/oracle"`. This compares
the same 2,013 synthetic cases with Iroha's frame and pointer codecs
and a fresh metered VM for each admitted private record. Both decoders
must agree with the expected nominal kind, mantissa, scale or refusal.
A Rust decode that changes the bytes on re-encoding fails the check.
Each private record runs alone and at indices 0 and 63 of a full
64-row packet. Unused rows are either empty or filled to 512 bytes.
The 513-byte record must fail admission in every layout. A separate
check rejects an oversized unused record and a packet of 65 empty rows.
Successful reads check the returned tag, address, envelope bytes,
gas and aligned cursor. For a malformed record that reaches the VM, the checker expects
the input trap with charged gas, a clear result tag and unchanged cursor.

The proof is between Lean definitions. Source checks and Rust comparisons
are evidence about the implementation on these cases. They do not prove
the complete Rust compiler, arbitrary Norito decoding, hash implementation,
memory permissions, observer timing or deployed execution.

## Paying after a private read

[InputCover.exactPayment](C10InputCover.lean) starts before the
GET_PRIVATE_INPUT debit with a raw V1 record. It specializes the
[private input checker](PRIVACY.md#private-input-records-and-gas) to
the seven operations in the spill example. The proof derives the
first store from the selected record, then checks the other six
operations against the earlier instruction and memory proofs.

For every valid integer with a one-byte mantissa, with three free
diagnostic rows, selection of the signed guest and the specified
ledger result holds **if and only if** the remaining service budget
is between 2,048 and 2⁶⁴ − 1 inclusive and the payment postconditions
hold. The fixture supplies the budget after other charges. It starts
with 65,536 heap bytes already allocated. Registers 10 and 11 start
at zero. Any reconstruction of this path requires a canonical integer
record. A malformed record, wrong kind or inadequate budget stops
reconstruction before selection.

The funded witness uses exactly 2,048 service units. Both 1 and −1
produce distinct record bytes, satisfy the response isolation relation
and select the same guest. The [ledger failures](C10InputCover.lean)
also hold with raw inputs. The proof uses a synthetic prior VM path
and the retained ordinary reserve image. It makes no claim that this
ordinary image itself requests a private value. The general receipt
theorem is conditional on the remaining publication checks.

## Reloading a guest for a payment

[ScrubReceipts.publish](C10ScrubReceipts.lean) starts one step earlier
than the [ordinary memory check](#ordinary-memory-and-output). For the
browser request and every synchronous call, supply the previous VM image,
the next program and the verdict for separate installation checks.
The verifier checks the old heap and stack geometry, canonical labels,
register zero and backing image size before cleanup. A malformed import,
failed cleanup or failed installation anywhere yields no response.

[Installation](SoraSwap/CodeC10ScrubInstall.lean) computes the seed from
the cleaned memory and registers. It ignores the supplied program's seed
bytes and register values. For the reviewed 48-byte C10 header it overlays
the new code region, clears any former code tail, resets the heap and
OUTPUT, preserves INPUT, and sets the stack pointer. A tagged stack byte
is zero. Public stack bytes are preserved. The old and new VMs must have
matching stack tops and heap limits. The heap model assumes the runtime
can skip clearing only if the whole heap is already zero.

[Tree preparation](SoraSwap/CodeC10ScrubTree.lean) reconstructs all launch
choices. The response theorem ties the resulting execution, principal
reader bounds, signed payment, native settlement and signer disclosure
check to those exact seeds. The guarantee is conditional on successful
receipt checks. It assumes a faithful old image and effective privacy
tags, a complete capture and accurate installation verdicts. Private
cleanup has its own atomicity proof. Later installation failures may
leave a partially loaded VM which must remain ineligible for execution.

[The reserve example](C10ScrubCover.lean) reuses a synthetic VM with
a tagged register, two private heap bytes and a private stack byte. The
original values can vary. A recorder with room for three rows accepts
cleanup, while two rows force refusal. The reloaded signed request reaches
step 82 and reads the same account, asset and quantity envelopes.
[The transfer proof](C10ScrubTransfer.lean) checks the resulting payment.
This example uses the existing signed delivery and simulated host replies.

[ScrubReplayed.publish](C10ScrubReplayed.lean) additionally reconstructs
memory and tags from a snapshot and successful writes for each VM.
It checks every write range, including overwritten and public writes.
An accepted response includes a proof of the origin of every nonzero
initial stack byte at the root and in each call. The ordinary receipt
checks still apply. [The reserve replay](C10ScrubWrites.lean) starts
without private memory tags. A private write overwrites an earlier
public value. With two range slots and three recorder rows the example
reaches the same 0.25 transfer if the ledger accepts it. One slot or
two rows are insufficient. A separate example rejects the whole tree
for a write to INPUT in a nested call.

See [private cleanup](PRIVACY.md#private-cleanup-before-vm-reuse) for the
diagnostic boundary and the comparison against Rust.

## Complete guest journals

The generated `guestJournal` theorem uses a [service history](SoraSwap/CodeC10GuestHistory.lean)
for each [invocation](SoraSwap/CodeC10GuestCalls.lean). An entry at
ordinal `j` exists exactly when execution steps through a service at
that ordinal before the final cut. The entry contains the live bank and
control history at that instruction. A failed or unfinished invocation
cannot contribute a successful journal.

[The call tree](SoraSwap/CodeC10GuestTree.lean) interleaves registration,
mint, burn and transfer with nested dispatch. At each dispatch, the
next child must finish and match the target row at the caller's PC.
Its effects precede the parent's next write. Even a child with no
writes must be present. For fixed executions and children, the ordered
journal and its caller paths are unique. A read-only root has an empty
principal journal. This refinement assumes synchronous children and
a faithful choice of their inputs and host responses. It does not infer
the children's initial state from a Rust host.

There are two ways to use the resulting register windows.

* [Direct replay](SoraSwap/CodeC10GuestDirect.lean) takes a typed pointer
  reader and an origin per write. Missing and extra settings fail.
  Given a valid opening queue and global requests, `guestLedger` relates
  every accepted posting to the write at the same index and its source
  permission. It also gives the queued instruction, registration domain
  where applicable, effective origin and quoted gas in order.
* [Captured replay](SoraSwap/CodeC10GuestJournal.lean) additionally
  assumes correspondence in order with the reviewed source history
  and prepared inputs. The live requests then project to exactly the
  source operations. Given a valid opening queue, a consistent native
  store aligned with the opening ledger and a passing payment package,
  [`journalReceipts`](NativeC10JournalReceipt.lean) binds the root to
  the configured endpoint at the opening store and derives the dispatch
  paths. Settlement with the approved call's
  admission function yields that call's operations, the history's final
  ledger, the observed queue suffix and the observed gas quotes.
  The executable `check` compares the endpoint name and verifies the
  payment package. The capture and state premises are separate.
  This theorem takes the initial guest arguments as inputs.
  [The next check](#signed-writer-arguments) constructs them for the
  root of a signed browser payment.

[Atomic settlement](SoraSwap/CodeC10GuestLedger.lean) requires decoding,
global scope, successful queue processing and admission of the entire
operation list by the reference ledger. For each asset, closing supply
plus burns equals opening supply plus mints. For each account, closing
balance plus debits equals opening balance plus credits. The policy
follows the ordered transitions and a backed opening ledger remains
backed. Rejection restores both opening states in this model. This
covers principal accounting. External fees, runtime storage rollback
and application-specific economic intent require separate checks.

[Journal tests](SoraSwap/CodeC10JournalChecks.lean) register an asset,
mint 10, transfer 4 and burn 1. Balances end at 6 and 3 against supply
9. A second mint can pass queue processing but fails one-shot issuance
and discards the batch. [Nested tests](SoraSwap/CodeC10NestedChecks.lean)
exercise two levels of dispatch and reject reordered or omitted children.
The [compiled cover example](C10GuestExamples.lean) also checks that
the complete 127-step execution has just one principal effect. Its
25-unit transfer succeeds with 25 available and fails with 24 under
the fixture's admission and pricing functions.

These theorems are conditional on the guest and capture assumptions
above. Neither a successful model run nor a computed set of call paths
establishes that a production host executed that tree or committed it.

## Signed writer arguments

The generated `abiChecked` theorem ties the signature list to all 87
public entrypoints in the source plans that can reach a principal
write. The [inventory](SoraSwap/NumericCoverage.lean) counts 196 fields
across 84 parameterized methods, with 68 quantities, 55 integers,
3 decimals, 7 accounts, 7 assets, 1 domain and 55 names.
The other three methods take no arguments.
For each signature, [`writerArguments`](SoraSwap/CodeC10ArgumentCatalog.lean)
checks the exact bytes of the optional named V1 schema on the first public
row matching the method. It checks the ordered CS1 leaf types and argument
count on the first callable row at the same instruction address. Directory
lookup must return that argument count, between 1 and 8,192 result words
and a stack frame aligned to 16 bytes and no larger than 65,536 bytes.

[`writerAdmission`](SoraSwap/CodeC10ArgumentAdmission.lean) proves that
a valid, typed request with a matching browser payload and source location
can always enter the first frame from fresh allocation cursors. This holds
for any initial memory and register bank, even at the minimum stack size.
The result covers initialization. Finishing a call also depends on gas,
host services, contract state and any further allocations.

The generated [`argumentReceipts`](NativeC10ArgumentReceipt.lean)
theorem applies these checks to the root selected for one payment.
Its `verify` function constructs the invocation before running the
journal receipt check.

1. [Select the browser payload](SoraSwap/CodeC10ArgumentSelection.lean)
   by the signer and request on the single posted batch. At least one
   browser delivery must match. Every match must reconstruct the same
   transaction bytes, including retries. [Reconstruction](SoraSwap/CodeC10ArgumentBrowser.lean)
   checks the root and method, the code hash against the guest image,
   and both the local payload and the submitted draft against the
   rebuilt transaction. The loader parses the optional argument record
   from the agreed executable.
2. [Place the fields](SoraSwap/CodeC10ArgumentHeap.lean) at disjoint
   eight-byte aligned addresses. Each envelope goes into INPUT if it
   fits. A spill to HEAP leaves INPUT available to the next field.
   The [loader](SoraSwap/CodeC10ArgumentStart.lean) writes a little-endian
   pointer table in HEAP, reserves the result table without clearing it and
   sets `x10` through `x13` to the two base and word-count pairs.
   An absent record gives a zero argument base and count. With at most
   13 envelopes of at most 336 bytes, 4,472 free HEAP bytes plus the
   result space suffice even if every field spills.
3. [Read back the values](SoraSwap/CodeC10ArgumentRecord.lean) through
   the registers and byte memory before the first instruction. Each
   pointer resolves to the exact signed envelope for its position.
   Decoding with the approved schema, identifier profile and chain
   recovers the typed value for each named field.
   [Reissuing the approval lines](SoraSwap/CodeC10ArgumentPayment.lean)
   with these values, the signer account and the same asset resolver
   yields exactly the ordered principal operations in the capture and
   the projected host receipt. Native settlement uses this same list.

[A synthetic DLMM swap](SoraSwap/CodeC10ArgumentChecks.lean) places an
asset identifier in HEAP, a quantity in INPUT and the last quantity in
HEAP. It checks the table bytes, readback and preservation of prior
allocations. The tests also cover exhausted capacity, an invalid cursor,
a truncated envelope and a reversed schema.

The [compiled cover example](C10ArgumentExamples.lean) parses a synthetic
transaction and loads a 25-unit reserve contribution with a full INPUT
window. The host reads the actual envelope through the guest port at
comparison and publication. Changing the contribution to 24 fails the
fixture's value check. With the 25-unit argument, the journal contains
one transfer. The reference ledger accepts it from a balance of 25 and
rejects it from 24. This fixture uses synthetic replies and public fields.
The publication replay checks it alongside the signed receipt theorem.

The receipt theorem requires a complete guest tree, a faithful ordered capture,
prepared host inputs, a valid opening queue and a consistent native
store aligned with the opening ledger and policy. The caller supplies
the allocation cursors, initial memory, other registers, step count
and host context. The [next theorem](#reconstructed-child-inputs)
computes the nested argument tables from the live parent registers.
The [privacy result](PRIVACY.md#memory-before-argument-loading) specifies
which old bytes can vary. A separate [offline output check](PRIVACY.md#checking-private-writer-fields)
uses selected names to check the actual signed field values and pointer
envelopes alongside the payment signer's credential checks.

## Reconstructed child inputs

The generated [`childReceipts`](NativeC10ChildReceipt.lean) theorem
checks a payment starting from the browser record, guest contexts and
host inputs. Its verifier reconstructs the nested execution tree and
principal list. It builds the observed events directly from the host
inputs and compares the lists in order, including missing and surplus
writes. The assumptions about a complete tree and principal order in
`argumentReceipts` become conclusions here.

* [`childSchemas`](SoraSwap/CodeC10ChildSchema.lean) covers all 14
  dispatch sites in the 20 compiled images. Six calls take two
  quantities, six take no arguments, one quote takes two quantities
  and an integer, and the pool quote also takes an inline Boolean.
  Lean checks the first matching public metadata and callable rows,
  field names and types, the target directory ordinal and the literal
  argument and result counts in the parent.
* [Request capture](SoraSwap/CodeC10ChildRequest.lean) replays the
  parent to the instruction that issued service `0xa9`. It checks
  `x10` against the address envelope and `x11` against the position
  and contents of the compiled binding. The remaining four registers
  give the argument and result tables and widths. The
  [reader](SoraSwap/CodeC10ChildCapture.lean) checks the accessible
  bytes of each numeric envelope and accepts only zero or one for
  the inline Boolean.
* [Child entry](SoraSwap/CodeC10ChildLaunch.lean) installs the captured
  fields in a new guest. Even aliased parent pointers get distinct
  storage. Reading the child's argument words and decoding its memory
  at step zero recovers the ordered scalars and optional flag. The
  proof bounds the modeled installation charge by 66,320 units and
  proves allocation and entry from fresh cursors under the descriptor
  and budget hypotheses. The bound excludes execution and the parent's
  dispatch costs.
* [Tree replay](SoraSwap/CodeC10ChildTree.lean) consumes one host choice
  per dispatch, including calls with no principal writes. It inserts
  each child's effects before the parent's next write. A missing,
  unused or mismatched choice fails verification. The replay depth
  budget is independent of guest gas. [Event comparison](SoraSwap/CodeC10ChildJournal.lean)
  checks the writing image, entry, site, prior instruction history,
  stack, publication values and released register frame. The receipt
  theorem carries the resulting order through to native settlement
  and the conditional output checks for the signer and selected fields.

[Compiled examples](C10ChildExamples.lean) exercise the router's call
to the pool's `execution_account` method. A separate synthetic register
fixture uses the compiled `swap_exact_in_base` binding to load quantities
25 and 19. [Additional tests](SoraSwap/CodeC10ChildChecks.lean) cover
pointer aliasing, inaccessible memory, type and width checks, result
capacity and gas. The examples use synthetic service replies and state.

The address registry, guest contexts, initial memory, other registers,
host replies, step counts, budget allocation and faithful source capture
remain inputs. The [delivery proof](#child-result-delivery) checks
the caller-visible return against the completed child.
The [Iroha source checks](../scripts/check_code_flow.py) detect changes
to reviewed code for dispatch, capture, installation and publication. They do not
establish equivalence of Rust execution and the Lean model.

## Child result delivery

The generated [`deliveryReceipts`](NativeC10DeliveryReceipt.lean)
theorem adds a check to the same payment, execution tree and native
settlement as `childReceipts`. It consumes a pair of caller HEAP and
INPUT allocation cursors for each dispatch. These are positions just
before the host publishes that child's result. The verifier computes
the pointers and values. Every nested dispatch, including a view
without principal effects, must pass.

1. [`deliverySchemas`](SoraSwap/CodeC10DeliverySchema.lean) checks
   the public return type name, public return schema and CS1 result
   nodes at the selected method's PC. The descriptor and the calling
   instruction's output count must agree. Of the 14 sites, eight
   return a quantity and four return an account. The remaining two
   return the six fields of `router_config` or the eight fields of
   `executor_config`. All leaves are pointers in this bundle.
2. [The completed result packet](SoraSwap/CodeC10DeliveryPacket.lean)
   determines the result words. The final guest read port resolves
   each pointer. [Capture](SoraSwap/CodeC10DeliveryValue.lean) checks
   accessibility and the complete envelope, including the digest.
   Quantities, integers and identifiers must re-encode canonically.
   Blobs use tag 6. The single-envelope size ceiling is the entire
   1 MiB HEAP. Overall record admission is still a host check.
3. [Publication](SoraSwap/CodeC10DeliveryWrite.lean) recomputes fresh
   allocations in field order, even for aliased child pointers. It
   requires the original `x14` table, `x15` width and unchanged
   registers 0 through 31. Every byte in the table and all new
   envelopes must be written during this service. No other store is
   allowed. [Frame preservation](SoraSwap/CodeC10DeliveryFrame.lean)
   proves that bytes outside those regions, including previously
   allocated bytes outside the result table, retain their values.
4. [Readback](SoraSwap/CodeC10DeliveryCheck.lean) executes the actual
   parent step at the recorded cut and reads its next state. Each
   result pointer must equal the recomputed caller address. The
   envelope reachable there must equal the typed child envelope at
   the same position. [Tree replay](SoraSwap/CodeC10DeliveryTree.lean)
   checks the exact number and order of publication cursors, rejecting
   missing and unused entries. The [privacy proof](PRIVACY.md#protecting-internal-results)
   covers changes to stale memory and an optional output policy.

In the [compiled example](C10DeliveryExamples.lean) the router calls
the pool's `execution_account`. Both guests finish in two runs with
synthetic replies. The matching account passes even though the pointer
changes from `0x120300` to `0x200000`. Replacing the account with a
different well-formed account passes the argument checks and fails
the return check. [Synthetic cases](SoraSwap/CodeC10DeliveryChecks.lean)
also test tuples, capacity, inaccessible bytes, changed registers,
incomplete stores and writes outside the permitted regions.

The proof assumes faithful service capture, including the caller's
allocation cursors. It checks published values against a completed
child. It does not establish that the runtime supplied the modeled
services, validated every public tag, enforced canonical record size
and gas limits, or committed or rolled back the correct effects on a
view, error or failed publication. Full Rust and chain correspondence
remain open.

## Nested rollback and asset receipts

The generated [`rollbackReceipts`](NativeC10RollbackReceipt.lean)
specializes the payment proof to the retained bundle. Its input is
the existing delivery verifier. There is no separate list of calls,
writes or rollback decisions to trust.

1. [The catalog](SoraSwap/CodeC10RollbackCatalog.lean) reads the
   dispatch kind and the first return schema node at the matching
   public method and PC. The 370 public entrypoints in the 20 images
   agree with their source modes. No root node is a `Result`. A nested
   `Result` inside a product would not select the error path. A
   missing schema, an outer `Result` or a disallowed child mode
   prevents certification of the bundle. All declared targets exclude
   initializers, and views can dispatch only to views.
2. [Tree reconstruction](SoraSwap/CodeC10RollbackTree.lean) consumes
   the same fuel and the same completed dispatches as the guest
   receipt. For each view, the bytecode authorization theorem rules
   out any principal effects, including in descendants.
3. [The nested interpreter](SoraSwap/CodeC10RollbackReplay.lean)
   executes each live window against the current queue. It snapshots
   the length before a child, keeps a committed suffix and truncates
   at a view. For every valid starting queue and any decoder settings,
   the resulting queue, definition marker, principal meter, quotes and
   failure decision agree with the original ordered replay.
4. [The compiled examples](C10RollbackExamples.lean) check an account
   returned through the router's pool view and a cover transfer. The
   view preserves any valid principal queue. In the two-account cover
   fixture the receiver gets 25, supply stays 25 and the charge is 3.
   A balance of 24 fails settlement.

The same theorem identifies the signed browser delivery and checks
[the entire payload](SoraSwap/CodeC10RollbackPayload.lean) on both
the local and draft bytes. Field 3 is a single contract call, field 5
omits the transaction nonce and field 8 omits attachments. Numbering
starts at zero. The nine fields consume the input. Consequently the
executor's test for a native instruction in the attachment list is
false, independent of how present actions would be decoded. This
result is specific to the verified browser profile.

The [prepared Torii request](SoraSwap/CodeC10RollbackHandoff.lean)
reads `transaction_payload_b64` from the signed HTTP body. It checks
the length, Base64 round trip, full native decode, re-encoding and
equality with the requested builder payload. Whenever selection succeeds,
the returned object encodes to the same local bytes used by the signer.
Consequently the absence of attachments holds for that encoding too.
The selected object type, decoder and encoder are parameters. The
theorem does not assume all submitted calls are admitted. The actual
signed builder, its attachment accessor and the executor must faithfully
use the selected object. The [payload](../scripts/check_call_payload.py)
and [Iroha source](../scripts/check_code_flow.py) checks track changes to
the reviewed implementation.

[General host rules](SoraSwap/CodeC10RollbackHost.lean) distinguish
a validated returned error from a failed publication. For an outer
`Result`, tag 0 is an error and tag 1 is a success. An absent or
invalid tag cannot certify the call. A returned error at the root
clears the queue. A view or returned error in a child discards its
writes and keeps reads. Failure before publication or failed custody
selects full rollback. A failure during cleanup prevents certification.
An outer rollback can discard a committed grandchild and leave a
conservative upper bound for the definition search. The original
instructions and all policy lookups are restored.

[The host model](SoraSwap/CodeC10RollbackFinish.lean) combines this
decision with [journal and read accounting](PRIVACY.md#state-and-reads-after-rollback).
It assumes successful cleanup, a valid append-only queue and complete
inputs for the modeled state changes. It proves restoration for arbitrary
write scripts. It does not derive those scripts from a Rust execution.
The receipt projection covers principal writes and their own output
reservations. It assumes no omitted intervening effects, a faithful
service record, a validated return, faithful decoding of the original
transaction and successful host finalization. Shared limits across other host output, full gas
charging, attachment state, external persistence and the correspondence
of the running VM to these models remain separate obligations.

## Child return admission

The generated [`returnReceipts`](NativeC10ReturnReceipt.lean) theorem
extends `rollbackReceipts` for a payment accepted by the return verifier.
It uses the same signed request, child invocations, typed deliveries,
principal queue and settled ledger. The checker takes one internal VM
snapshot per dispatch. It rejects missing or unused snapshots, a trace
in the wrong tree position and a child result that exceeds its budget.

### Caller memory checks

The [dispatch verifier](SoraSwap/CodeC10ReturnDispatch.lean) uses an
[admitted caller tape](SoraSwap/CodeC10CallAdmission.lean) for the
charge and initial child balance. In addition to the original typed
launch it checks effective private labels on every caller input and
uses the pre-publication cursor for the allocated heap boundary.
This requires the cursor, frame permissions and effective labels to
remain faithful to the caller during the suspended call. The literal
offsets remove the 48-byte C10 prefix.

[Application policies](PRIVACY.md#additional-application-policy) can
add private byte ranges or tags even in mode zero. Lean proves that a receipt passing the stricter
check passes the ordinary check with identical charges. See [caller privacy](PRIVACY.md#private-bytes-in-a-contract-call)
for the two conservative restrictions on implicit register probes.


### Which bytes are charged

[Argument charging](SoraSwap/CodeC10ReturnDispatch.lean) reads the
caller's descriptor index and argument tape at the dispatch. For a
60-byte contract address, the charge before child entry is 76 plus the
binding payload length, 64 times the callee artifact length and the
argument quote. An empty parameter list adds zero. Otherwise the quote
is 32 plus the framed argument schema length, 123 per field and the sum
of full pointer envelope lengths. Each field has a singleton 59-byte
value schema and one node. The inline Boolean has no envelope. The child
pays separately for [argument installation](SoraSwap/CodeC10ChildLaunch.lean).

[Return framing](SoraSwap/CodeC10ReturnFrame.lean) extracts the value
schema from the signature, computes its domain-separated hash and builds
the compact V1 record. [Length decoding](SoraSwap/CodeC10ReturnWire.lean)
covers one-, two- and three-byte prefixes within the record limit.
[Recovery](SoraSwap/CodeC10ReturnRecord.lean) proves that every accepted
encoding yields its schema digest and the original envelopes in order.
Equal encodings imply equal digests and equal envelope lists. This result
does not require distinct schemas to have distinct digests.

For the four return shapes in this build, let `n` be the slot count,
`N` the number of schema nodes, `S` the framed schema length and `B` the
sum of full envelope lengths. There are `n` leaf nodes plus one tuple
node when `n > 1`. Repeated pointers count at every occurrence.

| Work | Gas |
| --- | ---: |
| Capture | `64 + 8*n + S + 32*N + B` |
| Publication | `32 + 32*N + B` |
| Combined | `96 + 8*n + S + 64*N + 2*B` |

[The cost proof](SoraSwap/CodeC10ReturnGas.lean) gives necessary and
sufficient conditions for this size and gas check. The canonical record
must fit in 1,048,537 bytes. The combined charge must fit in the child's
remaining unsigned 64-bit allowance. The early lower-bound check alone
cannot establish the serialized size. The theorem concerns the gas and
length calculation. Typed access, allocation and permission checks have
separate conditions.

### What the bill proves

[Tree replay](SoraSwap/CodeC10ReturnTree.lean) checks the VM path that
reserves all available gas before calling the host. It verifies the
child's starting limit against the parent reservation less dispatch
work. A child's own calls fit between installation and its recorded
remaining balance. The next sibling can start with at most the preceding
refund. The enclosing debit includes child work once. Lean proves that
the sum of return charges throughout the tree fits within the sum of the
root's direct call debits, which fits within the root gas limit.

In the [compiled example](C10ReturnContext.lean), the router calls the
pool's `execution_account` with synthetic host responses. The 59,568-byte
pool artifact and 78-byte binding require 3,812,506 gas before entry.
The child gets 100,000 units and spends 40 installing its result table.
The [return example](C10ReturnExamples.lean) supplies a final balance of
501 units. Capturing the 137-byte account costs 300 and publication costs
201. The check rejects 500 units, an understated dispatch charge, a private
input register and private bytes in the child table, account or caller
destination. [The privacy conditions](PRIVACY.md#private-ranges-at-child-return)
explain which host facts the verifier needs.

The checker assumes faithful VM snapshots, code and registry bindings,
service responses and the meter readings between dispatches. It allows
other instructions to consume the intervening gas. It does not reconstruct
those charges, certify failure-path metering, include direct host calls
without a reservation or prove correspondence to the running VM.

### Compare the serializer with Iroha

Run the standalone [comparison](../scripts/check_return_records.py)
with cached offline Cargo dependencies and the local Iroha checkout.
`--target-dir` can select a Cargo cache under the repository's `tmp/`.

```sh
(cd formal && lake build SoraSwap.CodeC10ReturnTree SoraSwap.ArgumentHash)
python3 -B scripts/check_return_records.py ../iroha
python3 -B -m unittest discover -s tests -p test_return_records.py
```

[Native serialization](../scripts/native_return_records.rs) and
[Lean](ReturnRecordVectors.lean) compare four return and three argument
schema frames and hashes, 120 return sizes and cost calculations, 60
complete short records and 18 argument quotes. The long cases exercise
compact length transitions and both size cutoffs. The native probe
reconstructs gas from measured lengths and node counts. It uses synthetic
bytes for framing only. It neither executes a VM nor validates those
synthetic bodies as typed pointers.

## Direct asset inputs

The generated [`principalReceipts`](NativeC10PrincipalReceipt.lean)
theorem adds a check on every principal write of a successful signed
receipt, including descendant contracts. It uses the existing registry,
selector, request, ledger, rollback and gas proofs. Each nested call
must pass [both policies](PRIVACY.md#additional-application-policy).
In addition the verifier takes a list of records containing a heap cursor,
effective private byte ranges and register tags, in principal execution
order. Use one record per write, even for repeated identical writes.

[Traversal](SoraSwap/CodeC10PrincipalTree.lean) recovers the guest and
service cut from each history and checks the order against the journal.
The [reader](SoraSwap/CodeC10PrincipalBatch.lean) re-executes the guest
to that cut. It checks the live register window, frame permissions and
the complete TLV at each typed pointer. The image, host replies and
initial memory must be faithful. Pointers must be nonzero and reference
an entire code literal, allocated HEAP or INPUT. The profile accepts
canonical envelopes of at most 336 bytes.

| Operation | Registers checked | Required interpretation |
|---|---|---|
| Register | 10–14 | Asset, `SALE` blob, word 29 for scale 28, word 1 for Once, owning domain |
| Mint | 10–12 | Recipient, asset, quantity |
| Burn | 10–12 | Source, asset, quantity |
| Transfer | 10–14 | Source, recipient, asset, quantity, zero scope word |

[Decoding](SoraSwap/CodeC10PrincipalValue.lean) uses the same chain,
identifier profile and account and asset mappings as the receipt. A
quantity with mantissa `m` and scale `s` resolves to `m * 10^(28-s)`
ledger units. Lean checks that `m` is nonnegative and `s ≤ 28`.
A zero scope word requests the global route. Asset policy and the
ledger still determine admission. A nonzero scope is outside this
SoraSwap profile.

[The ledger proof](SoraSwap/CodeC10PrincipalLedger.lean) requires the
decoded requests to equal the journal requests in order, including
registration domains and absent dataspaces. Each origin stays with its
original instruction. Substituting the concrete readers preserves the
modeled queue, quotes and settlement outcome, including a refusal.
On success the balance, supply and policy equations hold for the
journal operations. The older typed capture and its preparation
conditions are still needed for the source and native transaction proofs.

[Principal packet capture](SoraSwap/CodeC10PrincipalPackets.lean) reads
each pointer from the actual service window, in ABI order. Registration
contributes the asset, display blob and domain. Mint and burn contribute
the account, asset and amount. Transfer contributes both accounts, asset
and amount. Scalar words remain subject to the ABI checks above.
[The name check](SoraSwap/CodeC10PrincipalNames.lean) renders each
captured account and asset with the selected codec and requires the
name assigned to the resolved index by the reviewed source capture.
A different spelling that resolves to the same index fails this check.

[CodeC10PrincipalDisclosure.checked](SoraSwap/CodeC10PrincipalDisclosure.lean)
takes the generated `guestJournal` theorem, a closed call tree, a reviewed
capture aligned with the tree, prepared host inputs and a valid opening
queue. Under those premises a successful offline check gives one record
per signed operation, the exact queue and charges, and balance, supply
and policy equations for the enclosing ledger. It proves rollback under
a refusing admission function. The returned value models the local
diagnostic transcript. The [wire and disclosure tests](../tests/test_c10_principal_disclosure.py)
check all four layouts, missing envelopes, duplicate index mappings
and splits between records.

`CodeC10PrincipalDisclosure.complete` proves that a successful concrete
reader and queue allow reconstruction of every record. The only
remaining checks are name agreement and the disclosure filter.
[The isolation proof](SoraSwap/CodeC10PrincipalIsolation.lean) proves
the same result, including a refusal, when only unused initial stack
or result bytes vary in the guest and its nested calls.

The [synthetic windows](SoraSwap/CodeC10PrincipalChecks.lean) cover all
four operations, wrong types, a short allocation, scope and private
bytes and registers. See [the disclosure boundary](PRIVACY.md#direct-asset-operations)
for what remains public.

The [compiled example](C10PrincipalContext.lean) replays the cover
policy manager's `fund_reserve` entry with synthetic host replies and
separate envelopes for the sender, recipient, asset and amount. It
reaches the transfer at step 82, adds the amount to the recorded
reserve and completes at step 127. The
[settlement check](C10PrincipalExamples.lean) moves 0.25 units from
account 0 to account 1 and preserves supply. The synthetic ledger
refuses a sender balance one ledger unit below that amount. A private
mark on the quantity's final digest byte prevents decoding. The mock
host uses a fixed queue quote and permits the operation. This example
does not claim a full signed receipt or live authorization.

## Direct asset gas

The generated [`priceReceipts`](NativeC10PriceReceipt.lean) theorem
specializes the signed receipt to the reviewed host meter. It uses
one [reading](SoraSwap/CodeC10PriceDebit.lean) per principal write.
Each contains the same policy record used by the direct decoder and
the remaining gas immediately **before** that SCALL. The nested call
grant records gas **after** its SCALL. Each SCALL costs 5.

| Operation | Host reservation | Host charge on success | Total spent including SCALL |
|---|---:|---:|---:|
| Register | 397312 + 64 × B | 200 | 205 |
| Mint or burn | 397312 + 64 × B | 150 | 155 |
| Transfer with zero scope | 180 | 180 | 185 |

For accepted registration, mint and burn, B sums the payload lengths
of the three typed pointers, counting each register separately. The
[header proof](SoraSwap/CodeC10PriceWire.lean) uses bytes 3 through 6
of each envelope. Words 29 and 1 fall below the first possible pointer.
Each payload is at most 297 bytes, so B is at most 891. The
[schedule](SoraSwap/CodeC10PriceSchedule.lean) reduces the saturating
reserve rule to the formula above and proves a maximum of 454336.
The balance after paying 5 must cover the reservation. A successful
write returns the excess, even when it uses the entire available
balance for the reservation.

[The plan](SoraSwap/CodeC10PricePlan.lean) interleaves writes with
dispatch, child execution and return in guest order. Each child
starts after installation and must leave the gas recorded for its
return. Its parent resumes with the refund after the return bill.
[Replay](SoraSwap/CodeC10PriceReplay.lean) rejects an increase between
adjacent readings or a missing or unused reading. [The bound](SoraSwap/CodeC10PriceReceipt.lean)
covers the ordered host charges in the receipt plus all direct and
dispatch SCALLs, dispatch boundary costs and recursive return charges.
It counts child work once. Unexplained decreases can cover intervening
instructions. The resulting lower bound on required gas leaves the
rest of the VM cost unspecified.

The model uses the reviewed IVM opcode and host rules and Iroha's
ordinary asset instruction prices. Its conclusions require accurate
readings, grant snapshots, memory and labels. The signed operation
list alone does not authenticate these inputs. The byte size of a
queued instruction and the queue limits remain parameters. The
[debit examples](SoraSwap/CodeC10PriceChecks.lean) also cover short
budgets, saturated arithmetic, repeated calls and modeled errors.
A failed host call without a measured cost spends the reservation.
The successful receipt theorem does not characterize malformed native
preflight reads or arbitrary VM failures. See the [privacy boundary](PRIVACY.md#direct-asset-operations).

The [compiled examples](C10PriceExamples.lean) use synthetic readings
with the cover transfer and a router query. The transfer accepts 185
and rejects 184, missing or extra readings and a marked amount byte.
The corresponding ledger receipt charges 180 and moves 0.25 units
without changing supply. The query checks a child grant and a
501-unit return bill with an empty list of principal charges. Neither
example authenticates the host replies or the supplied readings.

## Reconstructing host inputs

[The host receipt](NativeC10HostReceipt.lean) reconstructs the signed
root and its child calls, then compares the observations with the ordered
guest visits. [The builder](SoraSwap/CodeC10HostBuild.lean) constructs
one reader per visit from guest memory at that point, the register window,
identifier mappings and the corresponding policy. Missing or extra samples
or policies fail the check. The builder preserves the origins supplied
with the samples.

The `fromRows` verifier needs only the observations alongside the receipt.
It reconstructs each origin from the corresponding retained stamp. Every
stamp must have an active frame, a grant and authority equal to the
frame subject. The stamp omits the inactive sender field. The verifier
sets it to the invocation caller. This choice leaves the authority with
the active frame. The ledger instruction identifies the debited account
separately.

For an accepted receipt, `retainedStamps` identifies the stamps in order,
excluding the queue's older prefix. The `Origins` proof includes grant
path authorization and the launch check in the opening registry model.
For inputs with that evidence, `rowsComplete` characterizes recovery of
the same result by matching the observations and the sender convention.
Authenticating the supplied invocation, registry and retained rows still
requires external evidence.

For registration, mint, burn and transfer, [the agreement check](SoraSwap/CodeC10HostAgreement.lean)
requires a successful public decode and the exact corresponding host
request. It checks the registration constants and the transfer's null
scope argument. [The typing proof](SoraSwap/CodeC10HostInput.lean) also
covers the registration domain carried by the request. Two failed
decodes cannot satisfy the check.

[The effects proof](SoraSwap/CodeC10HostEffects.lean) shows that settlement
with these readers gives exactly the result of running the host batch
and then applying the ordered operations to the ledger, for every
admission rule and opening ledger. If either stage refuses, committing
keeps both the original queue and ledger. For a checked source with
matching events and concrete readers, `complete` proves equivalence
with the earlier preparation condition.

The generated `hostReceipts` theorem derives preparation from a successful
check. It still needs the reviewed source, matching catalog, valid initial
queue, consistent store, matching ledger and aligned policy. Acceptance
includes the existing native journal and price checks. It does not prove
that an external capture is genuine or that Iroha executes this model.
See [the privacy assumptions](PRIVACY.md#host-input-reconstruction).

In [the cover example](C10CoverAutomatic.lean), Lean reconstructs the reader
for the signed 0.25 payment. Replacing just the public interpretation of the
amount with 0.24 gives a valid but different transfer, so the builder
rejects it. Marking one required byte private also causes rejection.
[The host example](C10CoverEffects.lean) checks the queued instruction,
a charge of 180, rollback and refusal for a missing or restricted catalog
or a full queue. Given ledger success, `automatic` proves that the complete
receipt returns the expected result exactly when the native journal check
passes. The `fromRetained` proof also requires the example's one stamp
and caller ID 0. The example rejects a missing frame, a missing grant
and a claimed authority of 0 in place of the subject 1.

## Checking a captured payment response

[The output verifier](NativeC10ReceiptOutput.lean) runs `fromRows` and
selects two ordered sequences of slices from that same receipt. It puts
the entire guest result between them. The capture can use different read
boundaries. Every read must succeed and the concatenated bytes must match
exactly. Missing channels, short buffers and out-of-range slices cause
refusal. The generated `receiptOutputs` proof recovers the successful
native result, the payment record, its settlement and authority, and
the [privacy guarantees](PRIVACY.md#combined-receipt-output).

[The cover response](C10CoverResponse.lean) contains one byte from the
quote 180, eight zero bytes from the compiled guest, and the last byte
of a synthetic success status. [The end-to-end example](C10CoverOutput.lean)
splits the captured reads inside the guest result. Given a valid opening
queue, caller ID 0, ledger admission and a passing native journal,
`publishedResponse` proves the precise returned bytes. It derives the
stamp, gas and status from the journal. A changed first byte, disclosure
of the marked amount in either neighboring stream, or ledger denial
leads to refusal. The response policy has no effect on the public
transfer shown in the asset journal.

[The separate failure check](NativeC10FailureOutput.lean) takes the
observed native result. Its `rejected` theorem characterizes release
after successful host staging and translation followed by native handler
failure. It derives rollback to the opening store and an empty list of
committed events. A requested event slice is unavailable even at length
zero. An absent outcome or a successful transaction cannot enter this
failure path. A failed receipt check by itself gives no evidence of a
native error.

## Matching the operand capture to a native receipt

The C10 publication replay generates five additional theorems for
the compiled bundle. These checks operate on private evidence. They
return only the candidate response on success.

| Theorem | What a successful check establishes |
| --- | --- |
| [`principalOutputs`](NativeC10PrincipalOutput.lean) | The operand scan and the response use the same recovered inputs, signed invocation and guest tree. Settlement with the call’s own admission function reproduces the retained host rows, gas vector and application ledger. The native settlement accounts for auxiliary credits, debits and burns. |
| [`principalPositions`](NativeC10PrincipalPosition.lean) | Every signed operation has a packet at the same index, a host instruction with its production gas charge, a native handler step and a principal event at the corresponding rank in the full log. |
| [`accountOutputs`](NativeC10AccountOutput.lean) | A stricter policy excludes the account operands of the payment from the response in the [covered forms](PRIVACY.md#account-operands-in-receipt-output). |
| [`accountStreams`](NativeC10AccountStream.lean) | When a checked receipt is included in a combined release, its account, signer, password and argument policies cover the entire concatenated stream. |
| [`responsePrivacy`](NativeC10ResponsePrivacy.lean) | With the same public inputs and presentation, every native prefix and the reconstructed candidate agree across two reviewed runs. Successful releases give identical bytes even with different credentials or signing histories. |

The diagnostic stream consists of earlier reads, the dereferenced
operand envelopes in service order, the exact response and later reads.
The auditor supplies a second capture of this whole stream. Once a
review succeeds, `exactReads` permits a different split precisely when
all the replacement reads succeed and their concatenation is unchanged.
The byte and credential checks span the boundaries between these pieces.

A registration uses the asset, display name and domain. A transfer
uses both accounts, the asset and amount. Mint and burn use one account,
the asset and amount. The ABI check also validates the non-pointer
arguments. The positional proof preserves repeated operations. Its
`Posted` relation counts only principal events in the prefix of the
tagged native log. Auxiliary writes keep their actual positions, so
matching two equal payments at different indices cannot reuse one
principal event.

[The cover inspection](C10CoverInspection.lean) reconstructs four
operands and checks a 480-byte diagnostic containing a ten-byte
response. A failed read, an omitted operand capture and a synthetic
password split inside a Unicode escape are rejected. [The account
examples](C10CoverAccounts.lean) check the same response and reject
echoes of the sender payload, recipient envelope or printed recipient.
The closed examples use synthetic replies. Full publication additionally
requires the caller identity and a passing native journal check. These
theorems apply to the supplied execution and evidence. Failure of an
offline check makes no assertion about the transaction’s chain status.

## Signed cover reserve payment

[`CoverPayment.examplePayment`](C10CoverDisclosure.lean) is a closed example of
[`fund_reserve`](../contracts/cover/policy_manager.ko#L634). It transfers
0.25 units of the configured settlement asset from the signing account
to the reserve. Both start and end states are backed. The admission rule
in the example accepts only this transfer.

* [The wire proof](C10CoverWire.lean) pins the code hash to the compiled
  cover image. The [browser model](C10CoverBrowser.lean) constructs the
  request using the public RFC 8032 test controller and a synthetic
  network. [Both signatures](C10CoverSignatures.lean) verify independently
  of the simulated signing tools. [Launch](C10CoverLaunch.lean) checks
  the signed arguments against the actual image and the approval.
* [The source path](C10CoverModel.lean) resolves the unique transfer
  through `move_asset`. The signed amount supplies the quantity. The
  [guest](C10CoverContext.lean) reads it from the installed argument
  record. [Dispatch](C10CoverExamples.lean) reads the same envelope
  at `0x110000` from register 13. The [journal](C10CoverObservation.lean)
  checks the writer and operands against the computed guest execution.
* [The full table](C10CoverInventory.lean) pairs the 370 public entrypoints
  with their reviewed routes and checks the binding and amount inventory.
  [The source audit](C10CoverSource.lean) reconstructs the posted batch
  from the accepted request. [The capture](C10CoverCapture.lean) compares
  [all four operands](C10CoverOperands.lean) with [the machine reads](C10CoverReads.lean)
  and proves the public names are canonical for these mappings.
* [The price check](C10CoverReceipt.lean) uses that operation in the
  posted history. A reading of 185 covers 5 for the SCALL and 180
  for the transfer. [Negative cases](C10CoverGas.lean) include a short,
  extra, missing or excessive reading, a private byte in the quantity
  envelope and a 0.24 argument against replies fixed for 0.25.
* `completeIff` characterizes success for arbitrary starting and ending
  [two-account ledgers](C10CoverBalances.lean) and an arbitrary admission
  rule. It fixes every balance for every asset, preserves all supplies
  and policies, and preserves backing if it held initially. [`deniedIff`](C10CoverFunding.lean)
  covers refusal, absent asset and insufficient funds. No such case
  can yield a signed payment receipt, change the posted ledger or settle.

[The freshness proof](C10CoverFresh.lean) checks that one successful
payment passes the history check and any two postings of the same request
in one supplied history fail. `oneUse` starts with a backed balance of
0.50, so both 0.25 payments pass when checked separately. It proves the
combined history fails even with sufficient funds. This needs a complete
history and enforcement of the check before accepting it.

The [native replay proof](C10CoverJournal.lean) isolates the remaining
gate. Given a successful ledger step, the combined child and price check
returns this receipt exactly when `NativeC10JournalReceipt.check` succeeds.
The example supplies one approved ticket, the account and asset mapping,
host responses, an observation derived from the guest, and a gas reading.
It does not supply a full authenticated native journal, prove the truth
of those inputs or verify the Rust VM. The signature fixture is bound to
the compiled bytes. A change in the image requires a new synthetic signed
vector. See the [credential assumptions](PRIVACY.md#signed-cover-payment).

## From registers to native replay

The generated `hostQueue` theorem specializes [the queue refinement](SoraSwap/CodeC10HostAudit.lean)
to the checked images and source entries. It covers a contiguous sequence
of ordinary principal calls from a checked capture. The sequence can be
empty and can start with effects already in the queue. No other write
or change of query state may be silently skipped between calls.

1. [The frame decoder](SoraSwap/CodeC10HostFrame.lean) runs the selection and
   publication windows and reads public registers 10 through 14 as needed.
   It recognizes the four direct operations, including the single issuance
   of SALE with registration word 29 for scale 28 and the supplied domain.
   The transfer window produces zero in register 14. This omits a
   dataspace, which is distinct from explicitly supplying dataspace 0.
2. [The policy lookup](SoraSwap/CodeC10Queue.lean) searches backwards through
   the part of the queue that can contain definition changes. Lean proves
   equivalence to replaying the queue forwards, including deletion and
   redefinition. Lookup needs a query provider. A queued registration
   can establish global scope. Deletion prevents fallback to an older
   definition. An omitted dataspace cannot select a restricted balance.
3. [The host model](SoraSwap/CodeC10HostQueue.lean) stamps each effect with
   its authority, current frame and entrypoint authorization. A contract
   frame supplies the effective subject. Otherwise the sender supplies
   the authority. The model keeps the instruction's source and target
   accounts separate from this stamp.
4. [Output accounting](SoraSwap/CodeC10Retention.lean) tracks item and byte
   limits, including saturating addition and refusal after a failed
   measurement. A gas quote alone cannot establish retention. For limits
   below the unsigned 64-bit maximum, a clean meter initially within both
   limits, and a batch of `k` instructions, the extra charge is exactly
   `k` items and the sum of serialized instruction lengths plus `64 * k`
   bytes. [The batch criterion](SoraSwap/CodeC10HostLimits.lean) gives both
   directions, including policy checks and availability of every quote.
5. [Sequential submission](SoraSwap/CodeC10HostBatch.lean) either fails
   or returns the original queue followed by the specified effects in
   order, with one quote per effect. Truncating the successful extension
   restores the earlier items and every definition lookup. The lookup
   bound can change. This result describes the rollback operation and
   makes no claim about gas refunds or persistence of a failing syscall.
6. Replaying the appended suffix recovers the checked journal's complete
   application ledger. [The joint proof](NativeC10Host.lean), built by
   `make verify-lean`, translates retained instructions into Iroha's
   numeric events. It proves replay at every cut in the suffix, with
   agreement on specifications, supplies, and all mapped balances. It
   requires an initially matching safe ledger, distinct layout keys,
   global scope on touched accounts, the stated scale on new definitions,
   existing recipients and representable quantities along the trace.
   The kernel examples include a four-operation batch and failed replays.

The host input includes the actual authority and grant metadata, an
interpretation of typed pointers, and functions for pricing and serialized
length. The proof assumes successful ordinary syscall preconditions
outside those modeled checks, including mode and queue admission. It
excludes FastPQ batching. A successful queue append alone does not prove
authorization or execution by the native handlers. The numeric replay
uses the checked journal for earlier admission and omits fees, triggers,
domain ownership and other effects outside the principal events.
[The source checks](../scripts/check_code_flow.py) compare reviewed Rust
fragments covering dispatch, pointer decoding, quantity handling, policy,
asset constructors, queueing and output measurement. They detect drift.
They cannot prove equivalence of the Lean model and the Rust binary.

The [mixed observation proof](PRIVACY.md#queued-effects-and-gas-quotes)
describes the disclosed fields and byte-level assumptions.

## From retained instructions to committed Iroha events

[NativeC10Release.accepted](NativeC10Release.lean) joins the checked C10
capture and the native transaction. This is a conditional result. It
requires a successful checked application journal, a retained host batch,
and a successful native transaction over exactly the appended effects.
The opening native ledger and mint policy must agree with the application,
and the native store must be consistent. The layout identifies distinct
assets and balance keys, global scopes on touched keys, and scale 28 for
new SALE assets. [Opening routing](NativeC10Scope.lean) only constrains
previously defined assets used by the journal. A registration establishes
routing for subsequent operations.

[Dispatch](NativeC10Routing.lean) resolves each registration domain and
uses the stamped authority for the corresponding Iroha register, mint,
transfer or burn handler. Unresolved domains and unsupported instructions,
including data-space transfers, have no translation. [The execution proof](NativeC10Handlers.lean)
matches occurrences in order, including repeated instructions. It checks
the actor and grant in the state immediately before each principal debit.
SALE registration installs one mint. Issuing it exhausts the grant.
[The transaction proof](NativeC10Transaction.lean) locates the first
failed handler in a rejected program. All continuations of the failed
prefix leave the opening store and an empty committed trace in this
model. Charges imposed separately on rejected transactions are outside
this result.

[The prefix proof](NativeC10Audit.lean) replays the application ledger at
every boundary between handlers. [Settlement](NativeC10Settlement.lean)
accounts for every additional native write. The native closing balance
plus auxiliary debits equals the application balance plus auxiliary
credits. Native supply plus auxiliary burns equals application supply.
Auxiliary minting is excluded. Successful execution on both sides suffices
for this comparison. The earlier numerical replay also provides conditions
under which the principal events alone will succeed.

### Checking a protected account

Use [NativeC10Verification.verify](NativeC10Verification.lean) for a
supplied observation. Its public input contains the ordered operations,
registration domains and authority stamps. It checks that the three lists
describe the same batch, checks the layout on touched keys and checks
routing for existing assets. Using the opening host and native state,
names, literals, domain resolver and pricing, it reconstructs all packets,
queued rows, gas quotes and the native result. Acceptance requires exact
equality, including the order and boundaries of the packets and events.
For a fixed input at most one observation passes. The verifier takes no
private signing record.

[The example](NativeC10VerificationExample.lean) reconstructs the SALE
receipt and rejects changes to grant metadata, gas, packet boundaries or
event order. The inserted round trip fails with every spending allowance,
even though the observed byte slices agree.

The verifier also runs [NativeC10Protection.check](NativeC10Protection.lean).
This lower-level policy assumes receipt correspondence when used alone.
It rejects missing translations and handler errors. With checked capture,
prepared inputs, valid queue, consistent opening store and matching
ledger and mint policy, acceptance by the full verifier gives the
following guarantees.

- [The owner check](NativeC10Owners.lean) requires each protected principal
  debit to use the payer's effective authority. A delegated payment can be
  legal under Iroha and still fail this optional policy.
- [The charge check](NativeC10Charges.lean) computes gross debits from the
  committed log and compares them with the journal by physical balance
  key. It needs no caller-supplied division into handler steps. Protected
  keys have zero auxiliary allowance. Each other key has its own limit.
  The bound also applies to outgoing costs at cuts inside handler steps.
- [The debit proof](NativeC10Debits.lean) matches the ordered list and
  total of all positive debits on each protected key. If that account
  never appears as an effective actor, every log prefix leaves its balance
  at least as high as the opening balance. A later refund cannot hide an
  earlier charge. [The test case](NativeC10ProtectionExample.lean) inserts
  a round trip and checks both participants independently.

The checker needs authentic inputs. It cannot establish that a submitted
log, principal journal, domain resolution or authority stamp came from
the running chain. The joint proofs use Iroha's Lean handler definitions.
[Source checks](../scripts/check_code_flow.py) also track entrypoint
authorization, ordered queue processing, permission rechecks, executor
dispatch and application or discard of staged writes. A change in those
reviewed fragments requires review. Runtime equivalence, unrelated triggers,
unobserved effects and the SCCP vault binding remain separate obligations.

## Deployed authority and single requests

Both C10 targets check the embedded selector table against the public
source plan. [CodeC10Selectors](SoraSwap/CodeC10Selectors.lean) checks
names, byte offsets, invocation kinds, access rules and uniqueness. Each
named permission in these images has instance scope. The proof locates
its declaration in the contract header. The
[manifest check](../scripts/check_c10_selectors.py) separately compares
the contract name, code and ABI hashes, permission declarations and
ordered entrypoint descriptors with the build's JSON files. Both snapshots
must be byte-identical across replay. The command below runs just the
Python comparison for an existing build.

```sh
python3 -B scripts/check_c10_selectors.py --build-root /path/to/build
```

The joint build in `make verify-lean` checks two conditional receipt
theorems. Both require a successful checked C10 capture, prepared inputs,
a valid queue and a consistent opening store with matching balances,
scale and issuance policy. The application image certificate supplies
the coverage and selector hypotheses for the selected build.

- [NativeC10Deployment.accepted](NativeC10Deployment.lean) adds the
  [signed root](NativeC10Requests.lean), the writer at each journal
  position and live permission checks to the protected native receipt.
  The root address, method and account must agree with the approved
  request. The leaf name must match the captured writer.
  [Each retained trail](NativeC10Authority.lean) starts at the root.
  A child uses its immediate parent's subject as caller. The last
  subject matches the queued authority. Grant lookup uses the typed
  address and permission name, including direct and role grants.
  [The live check](NativeC10Live.lean) checks every trail at preflight
  and again on both sides of its native operation. For a registration,
  mint or burn, `Certified.issuance` gives the writer's instance-scoped
  `AssetOps` grant at both boundaries. Transfers follow the checked
  method policy. [Revocation](NativeC10Revocation.lean) proves rollback
  of the modeled principal store on a missing required grant or a
  changed binding, code identifier or reverse alias at a checked step,
  even at the final operation.
- [NativeC10Invocation.accepted](NativeC10Invocation.lean) additionally
  requires a nonempty journal and exactly one invocation attempt.
  [NativeC10Single](NativeC10Single.lean) counts rolled-back and empty
  attempts too. It recovers the same request, key and approval for every
  row, and proves exact operation order and the final ledger. The
  [route check](NativeC10Route.lean) takes one list of nested call sites
  per operation, empty for a direct write. Given a reached nested
  instruction for each captured site, the checked table supplies each
  callee, its ordinal and digest bytes. The proof connects the signed
  root to the exact captured writer image and entrypoint along the
  retained trail, before and after the step. It rejects missing or
  extra sites. [Synthetic examples](NativeC10AuthorityExample.lean)
  exercise the checks independently of a live chain.

For these two receipts, the caller must supply an authentic invocation history, frame and grant
directory, observed sites and states, and the mapping from each deployed
address and code identifier to a local image. The certificates do not
authenticate the observations, validate a deployed manifest signature,
or establish lifecycle admission or equivalence to a running node.
The rollback statement excludes separately charged rejection fees.
[Disclosure assumptions](PRIVACY.md#authority-and-route-observations)
apply to the additional public fields.

## Registered writers

The C10 image certificate also proves [CodeC10Registry.Verified](SoraSwap/CodeC10Registry.lean).
It computes the complete artifact digest of every file, checks uniqueness
within that list and proves that lookup by digest selects exactly the
matching file. This includes images with no incoming nested call. The
sidecar comparison requires the integer feature bitmap in the header.

[NativeC10Registered.accepted](NativeC10Registered.lean) specializes the
single-request checks to [captured registry records](NativeC10Registry.lean).
It requires the same execution and site evidence as the preceding receipts.
The following checks replace the supplied mapping from deployed addresses
to local images.

1. [Derive the address and protocol subject](NativeC10Address.lean) from
   deployment inputs, including the 32-byte network, dataspace, nonce
   and canonical deployer. The approved request, approval policy, registry
   and every selected deployment must agree on the same 32 network bytes.
   The verifier rejects a mismatch even with identical account display
   settings. The address preserves the dataspace. The
   derived subject is distinct from every modeled signing-key owner
   under the injective account encoding. The receipt uses the canonical
   Bech32m spelling. The Rust reader also accepts Bech32. For a private
   root, the address, transaction and world must share its dataspace.
   The global root has no such equality requirement.
2. [Validate the control record](NativeC10Lifecycle.lean), subject,
   account presence, revision and active code. The stricter receipt
   checks containment at the supplied height at opening and on both
   sides of each retained operation. A hold includes its start height
   and excludes expiry. This is an extra requirement wherever the
   runtime uses a snapshot without height. At opening,
   [admission](NativeC10Admission.lean) requires an absent pending marker
   for ordinary and view calls. A lifecycle hook requires its own pending
   kind and the current code. A failed decode cannot stand for absence.
3. [Look up the manifest](NativeC10Manifest.lean) by dataspace and code.
   The record must have the C10 profile with no competing baseline entry.
   The signed projection must agree on name, code, ABI, feature bits,
   instance permissions and ordered entrypoint names, kinds and access
   policies. Instruction positions come from the image. The publication
   check requires a bound single key or a listed multisig member and
   successful verification of the complete encoded body. A protocol
   controller cannot publish through this check.
4. [For each journal row](NativeC10Backed.lean), recover the exact writer
   and the immediate caller at each nested step. The native actor is the
   leaf's derived subject. The stored length and contents equal the
   captured writer image before and after the operation. The proof uses
   byte equality in addition to the digest. No general hash uniqueness
   assumption is needed. [Late refusal](NativeC10Refusal.lean) returns the
   opening principal store and no committed result even after a successful
   native handler, for the listed registration, routing, containment and
   publication failures. Separate rejection charges are outside this result.

The trusted inputs include authentic decoded records, height, network and
chain settings, deployment history, publisher controller and key binding,
the complete manifest codec and signature verifier. The receipt does not
fetch these records or prove that a node produced them. The
[offline policy examples](NativeC10RegistryExample.lean) use test
doubles. [Public address vectors](NativeC10AddressExample.lean) exercise
two dataspaces. See [registry observations](PRIVACY.md#registry-observations)
for the information needed to reproduce a decision.

## Publisher bytes and keys

[NativeC10Provenance.accepted](NativeC10Provenance.lean) checks a
registered receipt with the [image-derived encoder](NativeC10Publisher.lean).
It keeps the signer release, key exposure, network, principal settlement
and lifecycle conditions above. It also seals the root, even for an
empty journal. For each write it checks the leaf and every ancestor at
opening, immediately before the write and immediately afterward. The
dataspace, image and entire signed body must agree across those samples.
The provenance witnesses may differ.

The byte check has three independent inputs.

1. The [Norito frame](NativeC10Envelope.lean) carries all 14 fields in
   signing order. Lean checks the schema, flags, lengths, exhaustion and
   checksum, including agreement with the bit-level CRC calculation.
   [Compact fields](NativeC10Compact.lean) and [typed readers](NativeC10Values.lean)
   reject alternative length encodings, invalid UTF-8 and inconsistent
   vector counts on the fields they read.
2. The [selector projection](NativeC10Descriptors.lean) checks the name,
   code and ABI identifiers, feature bits, ordered instance permissions
   and every entrypoint's name, kind and authorization. The
   [fixture theorem](NativeC10Fixture.lean) works for every dataspace.
   For a checked message, encoding returns those exact bytes if and only
   if the supplied body is the expected one and the byte limit permits it.
3. The [image projection](NativeC10Projection.lean) reads the embedded
   interface, checks the ordered instruction positions against the
   compiler directory and removes those positions for publication.
   [State schema projection](NativeC10StateSchema.lean) reconstructs
   the ordered names and type strings from the embedded type trees.
   Other signed fields, including triggers inside descriptors, are
   compared as bytes. Their application semantics are outside this
   comparison. This profile requires nonempty entry and state tables,
   the checked ABI and zero feature bits. The state reader supports
   the seven scalar tags, tuples, named structs and maps used by this
   build, with a recursion bound of 256.

[NativeC10Archive.journal](NativeC10Archive.lean) joins these checks
at the same list index. With the Ed25519 policy, the complete signed
bytes in a successful journal must equal the exported bytes for the
corresponding image. The [controller proof](NativeC10Controller.lean)
uses public keys tagged with `ed0120` and exactly 32 payload bytes. It
checks a 64-byte signature through the supplied verifier. Single-key
authority requires the derived account identifier. A multisig publisher
requires membership of that key in its historical controller. This is
the manifest signer's membership rule. Transaction quorum is a separate
check. Protocol accounts cannot publish. The code uses the same
injective naming convention for the signing account and the writer.

A [bad publication](NativeC10Unpublished.lean) or failed publisher check
after a handler restores the opening principal store and physical marker
map and returns no receipt in the hook model. This includes the final
handler. An over-budget input fails the local check. A capacity failure
in Iroha can defer the attempt. The local check alone supplies no chain
verdict. See [publisher history privacy](PRIVACY.md#publisher-history).

### Replay public signing vectors

Run `make verify-lean` to build the joint proof dependencies and
`make verify-lean-c10` for a fresh compiler directory. Keep the directory
printed by the second command. The [Rust exporter](../scripts/c10_publication_vectors.rs)
contains a build command for the matching Iroha toolchain and its
`iroha_data_model`, `ivm_artifact_admission` and `norito` libraries.
Use library paths from one build. After compiling the exporter, run
these commands from the SoraSwap root with `build` set to that compiler
directory and `work` set to the exporter's work directory.

```sh
"$work/export" "$work/frames" "$build"/artifacts/compiled/*/*.to
python3 -B scripts/check_c10.py --iroha-root ../iroha --build-root "$build" \
  --publication-frames "$work/frames"
```

The exporter requires a new output directory. It admits unsigned
images through Iroha's artifact verifier, projects the resulting typed
manifest to C10, and checks the individual field serializations against
the native signing frame. Its 16 MiB ceiling is a fixture setting.
The [Lean driver](../scripts/check_c10_publication.py) checks the
complete ordered bundle and compares the inputs again after replay.
It uses one Lean process per image to bound peak memory. The normal
selector checks still compare the compiler sidecars. The exporter
does not use a JSON encoding of the signing payload.

Repeat this replay whenever a compiled image changes. Neither Lean gate
runs it, and its cover, hub, pool and router examples name instruction
and literal addresses of the current images. An outdated address either
fails a check or starts a search that does not end. The
[driver](../scripts/bounded_run.py) therefore measures each Lean process
from outside, including swapped pages, and stops it at 16 GB. Lean's own
`-M` limit is not enough because it misses most of that growth.

These checks need no signing secrets and send nothing to a node.
They prove agreement on the supplied bytes. The trusted inputs include
compiler and artifact admission, the origin and completeness of the
captured state and provenance, historical accounts and member lists,
and correct cryptographic verification. The selected Rust source checks
detect changes in reviewed code. They do not establish a general
refinement from Rust, the IVM or a live network to the Lean model.

## Delegated payments

A browser can approve a deposit from its own account while the native
transfer runs under the contract's protocol account. The direct-owner
check above rejects this case when the payer is protected.
[The payment check](NativeC10Payment.lean) offers a separate policy for
this route. Both policies remain available. No change to on-chain
authority or to the deployed contracts is implied.

For a [checked browser call](NativeC10Package.lean), the payment policy
uses the following evidence.

1. The [user signature check](NativeC10User.lean) joins the browser
   release to its exact ticket, public key, transaction signature and
   canonical HTTP signature. The private key-pair and exposure checks
   stay at the signer. A public verifier needs a trustworthy result from
   that boundary. The [publisher check](NativeC10EdPublisher.lean)
   requires both the supplied verification result and the Lean Ed25519
   check for each observed publication attestation.
2. The [payer rule](NativeC10Consent.lean) protects the caller even if
   omitted from the account list. Only that caller can pay from a
   protected balance. No protected key can incur an auxiliary debit.
   Unprotected keys retain their individual auxiliary limits.
   [Public key lists](NativeC10UserSet.lean) may contain duplicates.
   Identifying the exact listed key from the account additionally needs
   the executable `agrees` check at the ticket key.
3. The [grant check](NativeC10GrantCheck.lean) replays the native
   handlers. With `strict = true`, each positive caller transfer or
   burn requires the corresponding exact asset permission, directly or
   through a role, at the store just before that handler. With
   `strict = false`, the [native authorization rules](NativeC10Delegation.lean)
   can also accept other grounds, including a definition-wide grant.
   [The writer proof](NativeC10Delegated.lean) uses the same call index
   for the physical key, grant, protocol account and signed image.
4. [Every positive protected debit](NativeC10Approval.lean) has a funded
   ledger position, an approval line and a source binding. The amount
   explanation distinguishes a signed quantity from a computed value.
   [Conversely](NativeC10Deposit.lean), every positive caller payment in
   the approved journal has a unique physical offset and prior ledger.
   `funded` decides whether any such payment exists. Repeated identical
   payments use different positions. A self-transfer counts in full.

[Histories](NativeC10History.lean) chain the closing store and application
ledger into the next call on the same network. Each log prefix respects
the [cumulative gross bound](NativeC10Series.lean). The additional
[history check](NativeC10Fresh.lean) compares both requests and signed
HTTP messages at account level, even across different profiles.
It permits several debits in one approved batch. Its scope is the
supplied history. Omitting an earlier receipt removes it from that
comparison. See the [disclosure checks](PRIVACY.md#payment-histories)
for the exact observation boundary.

`make verify-lean` includes the joint proofs. Running the optional
[signing-vector replay](#replay-public-signing-vectors) also instantiates
`paymentReceipts` on that build's image table, selectors and exact
publisher messages. It also instantiates
[`assetHistories`](ASSET_COVERAGE.md#registered-c10-histories) on the
same bundle. This covers registration, mint, transfer and burn at their
positions in a checked history, including the remaining issuance budget.
Both results are conditional. The command does not supply signed user
requests or certify that any such run occurred.

[Grant examples](NativeC10DelegationExample.lean) and
[payment examples](NativeC10PaymentExample.lean) exercise successful
native transfers and burns, wrong scopes, a second payer, missing funds
and rollback. [History examples](NativeC10FreshExample.lean) distinguish
repeated operations from request or message reuse. These synthetic
checks exercise the individual policies independently of registration.

## Lifecycle completion and asset settlement

[NativeC10Completion](NativeC10Completion.lean) models the pending
Hajimari or Kaizen hook on one physical state path. At both ends of
the queue, the active code and exact pending transition must match.
A Kaizen upgrade also checks every added scalar from the authenticated
upgrade plan at both boundaries. Overlay values take precedence over
stored values, including explicit deletions. The root and each effect
receive authorization checks before and after the effect.

[NativeC10Hook.registered](NativeC10Hook.lean) uses the native certificate
returned by the registered receipt. It selects the root entry and derives
the marker path from the exact address bytes using Iroha's marked digest.
The hook replay uses the same dispatch, native handler and prefix stores
as the asset proof. A hook needs this additional completion check before
publication. An ordinary call does not use the hook completion path.

- On success, the hook publishes the certified final principal store and
  exact ordered event trace, and removes the selected marker. Another
  successful hook at that path requires a newly present marker, even if
  the hook kind or transition changes.
- A failed completion retains the opening store and marker map with no
  published trace. This includes stale transitions, a returned error,
  a trap, a no-op, a failed durable authorization or failed publication.
  Separate rejection fees remain outside the model.
- The empty-queue theorem requires a valid opening root and covers
  hooks with no principal operations. A successful removal leaves other
  paths at their post-queue values. Preservation from opening additionally
  requires queued effects to preserve those paths.

The [completion examples](NativeC10CompletionExample.lean) exercise both
hook kinds. A [synthetic handler example](NativeC10HookExample.lean) uses
a registration, mint, transfer and burn and checks final authorization
failure. The proof assumes faithful physical marker reads, the supplied
overlay and its authorization, upgrade plan, scalar validator, return
outcome and enclosing commit decision. The trusted inputs must include
effects outside this principal queue. There is no claim that the Rust
storage engine implements these abstractions.

## Incoming values and host observations

[The activation inventory](SoraSwap/CodeC10Recipes.lean) covers 21 writes
across the bridge, n3x hub, RWA market and vault manager. It assigns 48
incoming register, stack or indirect operands, including the eight uses
of the n3x transaction authority. The other inputs of those writes come
from named scalar fields or explicit context reads during setup.

* [The value model](SoraSwap/CodeC10Values.lean) uses signed C10 memory
  offsets. The [inductive check](SoraSwap/CodeC10Track.lean) tests the
  proposed facts on every outgoing edge, including both branches when a
  condition is unknown. It begins just after a checked frame allocation.
* The 13 activations have 20 combinations with required fields present
  and 13 cases with a required field absent. [Positive paths](SoraSwap/CodeC10Walk.lean)
  witness the former. A missing required field prevents the associated
  selection in this model. [Decreasing ranks](SoraSwap/CodeC10Ranks.lean)
  exclude cycles within each activation. A private call represents a
  successful return according to the ABI.
* [Field checks](SoraSwap/CodeC10Data.lean) bind 17 fields and two zero
  defaults to literal payloads. [Typed dependencies](SoraSwap/CodeC10Resolved.lean)
  record the argument indices, lookup keys and private result positions.
* [Private lookups](SoraSwap/CodeC10PrivateReads.lean) link both
  bridge writes and the RWA redemption payment to the return slot of a
  helper in the same image. For each optional read the proof covers
  both outcomes and fixes the slot value at every modeled normal return.
  The bridge uses `RouteLocalAsset[route]` with `ListingFeeAsset` as
  the fallback. The market uses `RedemptionMarket[id]` with `id` as
  the fallback, then reads `MarketNavAsset` at the resulting key.
  Agreement of the published asset with that lookup requires a faithful
  argument and slot handoff, typed reads from the same snapshot, and
  the stated memory and publication semantics. A rejected call need
  not reach a return.
* [N3x authority](SoraSwap/CodeC10Authority.lean) tracks the value
  returned by the authority service to the user position in the log
  and service arguments at eight writes. The check follows register
  23 through calls at 257 and 264 in `burn_and_redeem` and register
  8 through calls at 862 and 889 in `deposit_and_mint`. It checks
  the register saves and restores against the decoded instructions.
  Deeper calls can change the register while its value is in the
  frame. This projection assumes normal call and return control,
  isolation of the saved slot from indirect pointers, nested frames
  and host effects, and faithful interpretation of register writes.
* [N3x amounts](SoraSwap/CodeC10N3xAmounts.lean) check the caller
  instructions through the copy of the last result, helper entry and
  exit instructions, and the route to the return. The call at 889
  passes three deposit inputs to 1964 and returns four values. The
  call at 264 passes one burn input to 2651 and returns six values.
  `n3xAmountSites` witnesses the hub image and covers the mint and
  three redemption principal sites. `slots` links **every** result,
  including the fee positions, to the corresponding source quote.
  For an accepted operation and a positive selected amount, `delivered`
  proves membership in the ledger plan and equality of the rendered
  operation, publication and service operands. A zero redemption leg
  need not execute. [Image tests](../tests/test_c10_n3x_amounts.py)
  check both methods and reject nine changes to the caller or helper.
* [N3x calculations](SoraSwap/CodeC10N3xCompute.lean) discharge
  `Computes` for the extracted evaluator. The checker decodes 11
  programs, their CS1 argument and result types, 15 state fields and
  nine numeric literals from the same C10 image. It compares both arms
  of symbolic branches and checks the mapping between program labels
  and physical locations. `agreement` proves equality to the source
  quote on success and rejection, including the fee slots, for arbitrary
  initial scratch values. This assumes one consistent snapshot, matching
  asset scales, the specified call convention and exact host arithmetic
  including rounding. [Tests](../tests/test_c10_n3x_compute.py) exercise
  seven changes to branches, calls, calculations, payouts, fields,
  literals and result types.
* [N3x ledger plans](SoraSwap/CodeC10N3xPlan.lean) use the extracted
  results in the source caller model. The generated `n3xPlan` certificate
  supplies the calculations and amount checks for the same hub image.
  `exactPlan` and `execution` cover the complete result including
  rejection. `rollback` covers a failed ledger operation at any position.
  `accounting` gives the balance equation for each account and asset.
  Starting with the custody and fee invariant, `history` preserves it
  across any finite sequence of deposits and burns. For each asset,
  a non-vault account can lose at most the sum of the principal amounts
  requested for that account with the required flags. Repeated basket
  assets count once per leg. An outside account that never acts has
  unchanged balances.

  `delivered` links a positive amount at a reached site to the successful
  batch and its observed arguments. It requires matching argument and
  return storage (`Handoff`), authority preservation, faithful reads and
  publication and the modeled atomic ledger. The
  [physical call proof](#n3x-caller-and-committed-history) derives
  `Handoff` from the verified windows and local step conditions. The
  actual service admission, host failures and resource limits remain
  outside this result.
* [N3x batch order](SoraSwap/CodeC10N3xBatch.lean) applies `covered` to
  `validActivations` and `n3xPlan` for one bundle. The 11 sites are
  four writes for deposit and mint, four for burn and redemption and
  three for the fee claim. The proof checks their asset, recipient,
  amount and transfer scope dependencies. `lines` shows that the
  ordered site list, skipping zero transfers, reproduces every accepted
  ledger batch. Fee claims and tolerance changes use the source caller
  model. `ordered` shows agreement of the two observed argument lists
  with the batch for reached sites under the specified read and
  publication semantics. `independent` allows different scratch values,
  unused inputs and pointer representations with the same public
  interpretation. The [caller proof](#n3x-caller-and-committed-history)
  derives the service order in the C10 control model.
  [Examples](../tests/test_c10_n3x_batch.py) cover all 11 sites, a
  failed mint, excessive burn, empty transfer and repeated fee claim.
* [The two-run theorem](SoraSwap/CodeC10Activation.lean) compares the
  ordered publication arguments and the final service registers. For a
  fixed write and read profile, identical interpreted dependencies give
  identical observations under the stated memory and pointer assumptions.
  It does not cover other host events, timing, or data already present in
  a dependency. The authority, accounts and quantities can be observed.

[Coverage](SoraSwap/CodeC10Coverage.lean) checks disjoint membership and
both inclusions between the four groups and the complete catalog. Each
reached direct service has a unique matching card. For the 118 inputs
that come from before the local setup, the four groups account for 48,
58, eight and four respectively. The remaining 41 operands are read
inside setup. Each group has different assumptions.

* [Helper arguments](SoraSwap/CodeC10Helper.lean) cover 15 transfers.
  The capture and register checks account for 56 parameters, including
  repeated uses. Cover and options additionally read named asset fields.
  [Computed inputs](SoraSwap/CodeC10Computed.lean) replay the margin
  collateral selection and the perpetuals quantity check. The
  [failure branches](SoraSwap/CodeC10ComputeFailure.lean) check the
  error table, guards, publications and six abort arguments. The failing
  perpetuals path publishes its amount. Neither failure segment contains
  an asset service or nested contract call. Host replies and memory
  interpretation are assumed. The proof ends at the abort instruction.
* [DLMM routing](SoraSwap/CodeC10RouteLink.lean) checks seven functions,
  both directions, the three bound child sites and the return buffer.
  The [pool evaluators](#dlmm-pool-swaps-and-private-results) supply
  the reply required by the receipt proof. With distinct roles, a
  matching snapshot and successful admission, the trader spends the
  requested input and receives the quoted amount at or above the minimum.
  The router's net change is zero.
* [Launchpad issuance](SoraSwap/CodeC10Issue.lean) retains the last 14
  symbolic states before mint setup. The asset is the same argument at
  registration and mint. The [frame proof](SoraSwap/CodeC10Launch.lean)
  connects domain, factory account, supply and metadata to their slots
  under the host interpretation. Successful service execution and the
  issuer's right to mint require the ledger checks.

## Guarded transfers and launchpad receipts

The generated `guardedPrograms` certificate checks nine of the 15 private
transfer helpers. The [image checks](SoraSwap/CodeC10GuardedImage.lean)
bind the owner, four arguments, frame, quantity zero, unit result count,
error number and table. Each image supplies a 68-word body and a six-word
abort handler. The C10 reader recomputes the pointer digests. Lean
checks the reviewed table digest, checksum, variant name and number.

| Module | Entry word | Transfer word | Abort handler |
|---|---:|---:|---:|
| Epoch auction | 2842 | 2895 | 32 |
| SCCP bridge | 3026 | 3079 | 83 |
| DLMM pool | 4257 | 4310 | 96 |
| DLMM hooks | 1722 | 1775 | 36 |
| Conditional escrow | 1185 | 1238 | 414 |
| Farm | 1556 | 1609 | 593 |
| Intents | 1565 | 1618 | 148 |
| Sale factory | 7082 | 7135 | 955 |
| Referral | 1573 | 1626 | 205 |

The [interpreter](SoraSwap/CodeC10GuardedExecution.lean) follows the
branches from helper entry. It checks frame restoration on return and
the error arguments on abort. With nonnegative quantities and accurate
comparisons, zero skips the account test. A positive self-transfer
aborts. A positive amount between distinct accounts emits one global
payment. The [batch proof](SoraSwap/CodeC10Guarded.lean) then requires
ledger authorization and funding. A refusal rolls back the batch.
See [what the host learns](PRIVACY.md#transfer-helpers-and-sale-creation).
These proofs start at private helper entry.

### Coverage of all 15 private transfers

`specialPrograms` checks the other six helpers against the same images.
The [inventory proof](SoraSwap/CodeC10SpecialImage.lean) matches the
two groups to the 15 transfer sites and their source parameter and term
lists. The specialized programs add 507 body words and 30 handler words.
The [C10 interpreter](SoraSwap/CodeC10SpecialMachine.lean) follows jumps
and branches, reads the ABI inputs and state, checks the result frame,
and records publications, lookups, allocation, conversion and transfer
events. The [execution proof](SoraSwap/CodeC10SpecialExecution.lean)
covers all 64 combinations of the six decision flags per helper, including
disagreement between the first collateral check and second read.

| Helper | Entry | Payment | Condition for emitting a transfer |
|---|---:|---:|---|
| Cover | 1996 | 2049 | Distinct accounts, using the settlement asset |
| Launchpad seed | 461 | 501 | Positive amount and distinct accounts, otherwise skip |
| Margin | 1958 | 2042 | Collateral and vault present, collateral fetch succeeds |
| Operators | 1273 | 1322 | Distinct accounts |
| Options | 4884 | 4941 | Positive amount and distinct accounts, using the settlement asset |
| Perpetuals | 9022 | 9104 | Positive whole amount, distinct accounts and successful conversion |

The conditions describe emission. The ledger still checks each
operation. In particular, the margin helper checks the presence of the
market vault. It does not equate either endpoint with that vault.
[Register decoding](SoraSwap/CodeC10SpecialEffects.lean) requires the
correct transfer PC and global scope. A missing collateral asset or a
failed conversion cannot supply a default value on a send.

`movePrograms` supplies both certificates to the [batch proof](SoraSwap/CodeC10Moves.lean).
For any sequence of these calls under a fixed host, the actual decoded
operations in the model match the source projection. Acceptance requires
all guards to pass, sufficient funding and grants at each intermediate
state. A rejected call restores the opening ledger. Every accepted
batch preserves asset policies and supplies and accounts for the
debits and credits of every wallet. The amount for a successful
perpetuals conversion is the positive whole number times 10²⁸ under
`Host.Sound`.

`moveExamples` uses [synthetic calls](SoraSwap/CodeC10MoveChecks.lean)
to transfer one unit through each helper. The first fourteen transfers
can succeed before the last grant fails. The proof also checks insufficient
funds, failed collateral fetch, failed conversion, skipped payments and
[disclosures](PRIVACY.md#transfer-helpers-and-sale-creation).

These checks require the private caller's arguments and faithful
storage and comparison replies. The batch uses a fixed read environment.
It is a test of the helper interface. No single public route through
all 15 bodies is assumed. The general caller computation, changing
storage across calls, live host behavior and native SCCP settlement
binding remain separate obligations.

### Signed transfer rows and storage openings

`moveReceipts` specializes [the indexed receipt theorem](NativeC10MoveReceipt.lean)
to the same files, source bindings and publication records as
`receiptOutputs`. For each split of a successful, single-invocation
journal, the length of the preceding rows indexes all four lists.
Lean locates the captured event, host effect, native command and
native receipt row at that index. It checks the native actor and the
following correspondence.

| Journal action | Native command data |
|---|---|
| Register once | Asset definition and resolved registration domain |
| Mint | Global destination key and exact quantity |
| Burn | Global source key and exact quantity |
| Transfer | Global source key, destination account and exact quantity |

The actor is the retained host authority. The signing user can authorize
a call that runs as a contract. The theorem preserves the existing
receipt's deployment, signer, admission, settlement and response checks.
It also identifies the exact browser approval, ABI writer and ordinal
for every row. Equal payments at different positions retain their own
prefix and suffix and their own ledger step.

For each of the 15 private helpers, [the journal proof](SoraSwap/CodeC10MoveJournal.lean)
uses the captured image, instruction offset, parameter list and transfer
terms. At the approved ticket and index, the account, destination,
asset and ledger quantity recovered by the source reader agree with
the journal for **every** choice of defaults outside that ticket.
`Replay` characterizes precisely which market, whole amount and host
replies reproduce the transfer and its intermediate ledger state.
A posted row alone does not establish these replies.

[The optional local check](SoraSwap/CodeC10MoveEvidence.lean) takes a
writer name, ledger operation and evidence for one position. Use the
name and operation from the indexed receipt. `openRow` selects the
helper by name, rejects other writers and non-transfers, and builds
the call directly from the operation. For perpetuals it takes the
integer quotient of ledger units by 10²⁸. A passing check proves a
positive, representable whole amount that converts back to **exactly**
the row quantity. The proof binds the integer and quantity envelopes.
A remainder or numeric overflow fails the check.

[The storage proof](SoraSwap/CodeC10MoveOpening.lean) uses the current
literal indices for cover (45), options (40), market collateral (24)
and vault presence (21). A successful margin transfer checks collateral,
vault presence, then collateral again for the supplied market. Only the
asset is decoded. The vault payload does not determine either account.
A missing or malformed asset cannot authorize a transfer of asset zero.
The verifier checks a point proof for every required opening path,
without duplicates or extras. Earlier writes and deletions take effect
before the helper reads. Repeated reads share an opening.

`Opened` relates this additional check to each approved helper row.
Given the supplied root's store, the size bound and the state journal's
no-conflict premise, a successful check gives the exact read sequence
and replays the payment from the signed row's pre-state to its post-state.
`moveOpenings` runs [positive and negative examples](SoraSwap/CodeC10MoveOpeningChecks.lean)
against the certified programs. They include staged deletion and
replacement, malformed assets, missing and duplicate proofs, a change
to the vault payload and the signed integer boundary.

The [signed cover example](C10CoverMove.lean) uses the contract
address from the request and the same asset resolver as the journal.
It opens a synthetic store containing the typed settlement asset,
replays the 0.25 payment from the backed opening state to the expected
closing state, and retains the response protection theorem. Removing
the sole point proof causes rejection. This example uses a local state
commitment and public test credentials.

The receipt theorem does not require a successful `openRow` for every
payment. The market, contract addresses, state codec, resolver, prefix
and root still need a faithful binding to the actual invocation. Neither
the check nor a valid opening establishes that a caller supplied the
right prefix. The general caller and live IVM correspondence remain open.

### Cover funding from one state root

`reserveReceipts` applies [the native release theorem](NativeC10Reserve.lean)
to a single `cover.policy_manager.fund_reserve` call. Its inputs include
the pre-execution commitment and two point proofs. The checker derives
the account, asset and amount from the guest and posted call. It accepts
no separate storage prefix, account index, market or list of commands
from the person supplying the proofs.

1. [Trace the guest](SoraSwap/CodeC10StateTrace.lean) with the state
   before and after each service. Projecting the trace gives the same
   history used by the principal receipt. Each edge has a reached
   instruction, service ordinal and successful step.
2. [Check the route](SoraSwap/CodeC10ReserveTrace.lean) through the
   127 steps of the current image. The 20 service calls include the
   state reads at steps 19 and 56 and the transfer at 82. Check the
   literal names and schema pointers, the handles passed to unpack,
   the fields in the returned tables and the transfer registers.
   After the transfer the entry reads the recorded reserve, adds the
   transferred amount and stores that sum at step 115. `increased`
   proves that these are the same amount and the same sum. No other
   state write and no nested call occurs. The point proofs in step 4
   cover the two reads before the transfer. They do not open the
   recorded reserve.
3. [Load the four operands](SoraSwap/CodeC10ReservePacket.lean)
   under the principal policy of the single price reading. The amount
   bytes must also equal the initial argument bytes. Require exactly
   one positive global transfer between distinct accounts. The amount
   must match the posted quantity and the sender must parse to the
   signed user's account and resolve to the debit index.
4. [Build both records](SoraSwap/CodeC10ReserveStore.lean) from
   the destination and asset envelopes. Scope `CoverAccount` and
   `CoverSettlementAsset` to the signed address. Check a minimal set
   of distinct paths against one root, decode both scalars with the
   receipt's profile and network, and resolve them to the credit index
   and asset of that same transfer.
5. [Replay the helper](SoraSwap/CodeC10ReserveFunding.lean) from
   this snapshot and the posted opening ledger. The theorem gives
   authorization, sufficient funds, registration, exact balance changes
   at every account and asset, unchanged supply and policies, and
   preservation of backing. The final ledger equals the posted result.
   [Screen the response](PRIVACY.md#cover-reserve-responses) before
   returning the captured bytes.

The [two-record example](C10CoverPoints.lean) uses one synthetic tree.
It rejects a missing point and a substituted destination even if the
claimed index changes with it. [Service observations](C10CoverEdges.lean)
and [the transfer frame](C10CoverFrames.lean) connect that example to
the retained guest. [The signed 0.25 payment](C10CoverState.lean)
satisfies the additional checks. Its native release still requires
the existing native journal check, valid queue and matching caller.

For two accepted payments, `CoverState.uniqueTransfer` fixes the entire
operation list when the ticket, network, profile, signing account, identity
readers and those two storage values agree. The other records, guest
captures, price policies and opening evidence can differ. With the same
initial ledger, `CoverState.uniqueResult` proves equality of every closing
balance, policy and supply even with different admission functions.
`CoverState.fixedPayment` applies this to the public example. These are
comparisons of successful runs. They do not imply that a second submission
of a request will be accepted.

The proof assumes an authentic initial commitment, a store size below
2^64 and no conflicting tree frames in these proofs. It requires
faithful captures, identity resolution and host semantics. The guest
receives opaque state handles. The theorem checks the handle flow and
authenticates records reconstructed from the published fields. It does
not establish which bytes a live host kept behind each handle, prove
the Rust implementation correct or authorize deployment.

### One sale creation

`saleReceipts` specializes [the response check](NativeC10Sale.lean) to
one committed `launchpad.sale_factory.create_token_sale` call. The
[review](SoraSwap/CodeC10Sale.lean) selects the posted approval, requires
exactly one captured domain matching its signed `owning_domain`, and
replays the sale step. The step checks the configured factory, owner,
role, time, inventory, caps, price, parameters and operation list.
The approval must be the same one selected for the native receipt.

For a fresh token the [ordered instructions](SoraSwap/CodeC10SaleOrder.lean)
register SALE with 28 fractional places and single issuance, then mint the
initial supply to the factory. The factory retains the claim and seed
inventories. Only a positive remainder goes to the treasury. Every other
principal wallet for that token stays empty and every other principal
asset stays unchanged. The [helper replay](SoraSwap/CodeC10SaleHelper.lean)
checks the original admission function at each intermediate ledger,
including the change from `.once` to `.closed` before the optional payment.
No later commit in this ledger can increase the supply. The native
result records `.never` and reconciles balances and supply with auxiliary
debits, credits and burns. Its response has the same credential and
private field checks as `receiptOutputs`.

[The examples](SoraSwap/CodeC10SaleChecks.lean) issue ten units. A split
of six and three leaves one for the treasury. Denying that leg restores
the opening ledger. A split of six and four succeeds even if transfers
are denied. The review also refuses altered, missing or repeated domains,
duplicate batches and a previously used sale. These are synthetic checks
of the sale and helper layers. The full receipt theorem assumes an
accepted capture, a ready manager state with the same opening ledger,
trusted resolution, the existing source interpretation and native
alignment. It replays the helper with approved inputs and truthful
comparisons. It does not derive every internal caller argument from
raw machine memory or establish a live deployment.

## N3x caller and committed history

The generated `n3xCaller` certificate joins `n3xPlan`, `n3xTrace`,
`n3xGuards` and `n3xExecution` for the same compiled hub. Positions are
word offsets in its 3,060-instruction text. A transfer is omitted when
the corresponding quantity is zero.

| Entrypoint | Initial assertion | Possible writes in program order |
| --- | --- | --- |
| `burn_and_redeem` | Positive payout at 287 | Burn at 310, transfers at 348, 386 and 424 |
| `claim_fees` | Positive reserves at 678 | Transfers at 746, 784 and 822 |
| `deposit_and_mint` | Positive mint at 926 | Transfers at 967, 1005 and 1043, mint at 1063 |
| `set_target_tolerance_bps` | Source authorization and range checks | None |

**All paths in the model.** The [control proof](SoraSwap/CodeC10N3xTrace.lean)
checks the directory, forward branches, error paths and helper closure.
Each step appends the decoded principal or dispatch service at the
current word. Private calls push the return address and returns pop it.
Under the [comparison semantics](SoraSwap/CodeC10N3xGuards.lean),
a false initial assertion rules out both a write and a normal return.
Any finite execution emits a prefix of the site sequence, with no
repeated site. A normal return gives the entire sequence.
[Packet recovery](SoraSwap/CodeC10N3xExecution.lean) uses each observed
word and service number to select its publication and frame. For a
prepared input and faithful observations, even a partial log renders the
corresponding prefix of the ledger plan. A service visit alone does not
establish a successful ledger operation.

**Witnesses.** The [return proof](SoraSwap/CodeC10N3xReturn.lean)
checks balanced control paths through nested helpers. The
[caller replay](SoraSwap/CodeC10N3xCaller.lean) checks all eight
combinations of omitted legs for each of the three writers. The 24
paths cover the control choices, including combinations that the
source checks may reject. For every prepared trading input, `together`
selects its path, replays a single register and stack history from the
caller entry, and uses those banks for the assertion, all three transfer
decisions and every emitted selection. The
[symbolic observer](SoraSwap/CodeC10N3xObserver.lean) recovers scalar
names and typed dependencies from the image and that history. Both
argument lists match the plan. The tolerance setter has a separate
return witness and cannot emit an asset write.

**Private quote calls.** The generated `n3xABI` certificate extends
the same hub's `n3xCaller` proof. The [ABI check](SoraSwap/CodeC10N3xABI.lean)
decodes each window, including the call and return instructions. The
following offsets are inclusive.

| Helper | Argument setup | Call | Prologue | Output and restore | Return | Caller copies |
| --- | --- | --- | --- | --- | --- | --- |
| Redemption | 258–263 | 264 | 2651–2665 | 2849–2869 | 2870 | 265–270 |
| Mint | 882–888 | 889 | 1964–1980 | 2303–2324 | 2325 | 890–897 |

The [memory proof](SoraSwap/CodeC10Memory.lean) relates aligned 64-bit
operations to little-endian byte reads and writes. The
[prologue](SoraSwap/CodeC10N3xStack.lean) moves one or three caller
arguments into the helper, saves the return address, output pointer
and ten registers, and adjusts the stack pointer. The
[body proof](SoraSwap/CodeC10N3xBody.lean) checks the permitted direct
stores and both incoming setup steps of each nested call. Under the
returning call and host effect rules, writes within the active frames
stay out of saved cells. The [epilogue](SoraSwap/CodeC10N3xTable.lean)
returns six redemption words or four mint words and restores the saved
registers. The [handoff](SoraSwap/CodeC10N3xHandoff.lean) proves that
every copy equals its corresponding pre-store word and that the caller
retains its authority register.

[Instruction paths](SoraSwap/CodeC10N3xPath.lean) use the branch condition
and bind each nested result at its call label with a checked width. The
[arithmetic proof](SoraSwap/CodeC10N3xDynamic.lean) gives a completed
symbolic path exactly for an accepted quote. Every such path reaches
the first output instruction with the expected result expressions.
[Value tracking](SoraSwap/CodeC10N3xLineage.lean) follows quantities
through register copies and aligned stack slots within the current
frame. The [entry proof](SoraSwap/CodeC10N3xEntry.lean) initializes
this relation from the checked prologue and supplied arguments.
Two more certificates inspect the same compiled hub.

* `n3xSites` checks [memory accesses and nested calls](SoraSwap/CodeC10N3xSites.lean)
  on both arms of each conditional. [Access](SoraSwap/CodeC10N3xAccess.lean)
  derives frame alignment and bounds and proves that updating a nested
  result label leaves retained expressions unchanged.
* `n3xChecks` adds the [branch checks](SoraSwap/CodeC10N3xCondition.lean).
  Each register hint must follow from decoded instructions on all
  incoming paths. The proof uses the register's actual zero test,
  including after XOR with one.

[Replay](SoraSwap/CodeC10N3xReplay.lean) starts with the caller's
registers and byte memory. `quote` executes the checked windows and
runs the body with 500 units of fuel, including the final stop check.
The [decoded instruction](SoraSwap/CodeC10N3xRuntime.lean) determines
the next event. Each step consumes one unit of the successful scan.
On success, `executes` supplies the execution, register restoration and
decoded result of every copy. The [rejection proof](SoraSwap/CodeC10N3xFailure.lean)
locates the first abort or failed nested call and shows why no table
returns. A reply with the wrong width counts as a failed call.

[Settlement](SoraSwap/CodeC10N3xSettlement.lean) checks permissions,
reads the four or six slots in order and uses the plan consumer and
ledger. `observed` proves agreement with the quote response, including
rejection. `execution` proves equality with the specified transaction for
every outcome. `accounting` and `rollback` give the balance equations
and the unchanged state after a failed ledger operation.
[Delivery](SoraSwap/CodeC10N3xDelivery.lean) links a positive amount
at a selected writer to the matching operation and packet under the
existing authority, read and publication rules.

**Runtime assumptions.** The [machine](SoraSwap/CodeC10N3xMachine.lean)
models the decoded instruction subset with total byte memory and
aligned 64-bit accesses. The proof requires a correctly based and
bounded frame, supplied arguments, matching scales and a consistent
handle decoder. Register zero must read as zero and decoded Boolean
registers must contain the corresponding bits. The host interprets
literals and aligned reads through state or asset descriptors. Returning
services and nested calls must satisfy their value and preservation
rules, including the nested evaluator's result and output area. The
host must propagate failed calls. The assumptions apply at reached
steps. The implementation of host services, nested machine execution,
memory faults, gas and unrelated traps remain outside the proof.
The [ABI](../tests/test_c10_n3x_abi.py), [instruction](../tests/test_c10_n3x_effects.py)
and [execution tests](../tests/test_c10_n3x_replay.py) exercise these
boundaries with compiled and synthetic inputs.
The compiled history fixture tags nested outputs by their producing
instruction addresses. It checks all ten copy positions and then maps
the markers to example quantities for a mint, a failed redemption and a
successful retry. Its scripted replies test the wiring independently of
the pricing proof.

The [byte execution history](SoraSwap/CodeC10N3xHistory.lean) uses
each trade's input image at the book reached by the previous requests.
It requires the helper assumptions only for trades that pass the
caller's permission and vault checks. Fee claims and tolerance settings
use the existing source semantics. `journal` proves equality with the
following model, including the position of each failure.

**Repeated requests.** The [journal](SoraSwap/CodeC10N3xJournal.lean)
records which requests succeed and concatenates their operations.
Starting with the custody invariant, arbitrary sequences of all four
requests preserve vault balances, supply backing, the tolerance limit
and the fee equation. Fees already paid plus reserves equal accumulated
mint and redemption fees. Each outside account's loss is bounded by its
authorized principals, counting repeated asset IDs once per leg.
`accounting` gives exact balance and supply changes. If a ledger step
fails after a successful prefix, `rollback` shows the rest of the
history starts with the unchanged book, ledger and paid amount.

The [mixed journal example](../tests/test_c10_n3x_batch.py) checks
eight attempts, including a denied mint, a retry, an excessive burn,
a non-owner fee claim and a repeated claim. Four attempts commit and
produce 11 operations, five units of paid fees and zero remaining
share supply or fee reserves.

[Two-run agreement](SoraSwap/CodeC10N3xLocality.lean) includes the
acceptance bit of every request. Under matching request and permission
inputs, [ledger locality](SoraSwap/LedgerLocality.lean) propagates
agreement through each prepared batch, including failed attempts. The
opening fields that have to agree and the condition on external
authorization decisions are listed in [the privacy notes](PRIVACY.md).

**Disclosure.** [The offline check](SoraSwap/CodeC10N3xDisclosure.lean)
joins fields across packets and calls in publication, frame and combined
order. On approval, `committed` connects the journal to the symbolic
packets and protects each byte prefix for the covered signers and listed
private values. `disclosure` also allows a final interrupted execution.
An observer who sees other attempted writes, diagnostics or private
memory requires additional coverage. See [privacy assumptions](PRIVACY.md)
and the [compiled and synthetic tests](../tests/test_c10_n3x_trace.py).

[Public recovery](SoraSwap/CodeC10N3xPublicLog.lean) characterizes
structured packets with fixed names and transfer scope. When the
displayed account and asset names resolve, two projections agree exactly
when their ordered operations agree. [Decimal formatting](SoraSwap/AssetMagnitude.lean)
is injective for every natural quantity. Parsing a formatted quantity
recovers it exactly when it has a representation at some scale up to 28
with mantissa below `2^511`. The `operation` theorem applies this to every
member of a successful ledger batch satisfying `FitsTrace`.

For a [hub journal](SoraSwap/CodeC10N3xAmountsRead.lean), the custody
invariant, matching scales and opening `Capacity` imply this decimal
condition for every committed amount. Capacity requires a backed ledger
and each collateral supply other than the hub token to be less than
`2^511` times its tick. A scale-safe opening ledger suffices. The basket
cap alone leaves accrued fees unbounded, as shown by the
[reserve example](../tests/test_asset_magnitude.py). With resolvable
names, the operation tags and either field list recover all committed
operations. With the opening ledger, replay reconstructs the closing
balances, supplies and issuance policies. Recovery does not grant
authorization. Rejected attempts and unstructured byte concatenations
are outside this reconstruction.

These results assume the source authorization and state-update rules,
consistent pre-state, matching scales, exact host arithmetic, symbolic
publication and atomic ledger admission. The physical proof starts after
the permission check and assumes valid accessible memory, aligned frames
that fit in the address space and a faithful input decoder. The step
effects, origin of each new decoded value and nested calls' output bounds
remain runtime obligations. The proofs do not establish that every IVM
execution supplies these conditions or model gas exhaustion and traps.

## n3x receipts and fee history

The generated `hubReceipts` theorem applies [NativeC10Hub.sound](NativeC10Hub.lean)
to the same registry, signing bytes and receipt proof as `moveReceipts`.
It describes **successful single-invocation releases** through the extra
`NativeC10Hub.release` check. An ordinary receipt alone gives no such
guarantee. [Attachment](SoraSwap/CodeC10HubReceipt.lean) joins the caller
grant, signed ticket, recorded operations and final ledger to these checks.

1. [Open the hub](SoraSwap/CodeC10HubLayout.lean) at the signed contract
   address. Each commitment needs an ordered proof for every one of the
   22 scalar slots. The decoder checks typed KRV1 records. The
   [book](SoraSwap/CodeC10HubBook.lean) and [backing check](SoraSwap/CodeC10HubBacking.lean)
   reconstruct the initialized configuration, asset scales, targets,
   balances, supply and fee reserves. Vault requirements include every
   leg resolving to the same asset.
2. [Reprice the request](SoraSwap/CodeC10HubQuote.lean) with the opening
   book and ledger. The witness must match the full operation sequence,
   positive return quantity and every closing field, including unchanged
   terms and identifiers. [The transition](SoraSwap/CodeC10HubTransition.lean)
   fixes the operations and quantity for the same authenticated opening
   and request context. The three methods are `deposit_and_mint`,
   `burn_and_redeem` and owner-authorized `claim_fees`.
3. [Read the result](SoraSwap/CodeC10HubReturn.lean) through the one-slot
   return table of that invocation. The table must be eight bytes wide,
   aligned and readable. The pointed envelope must be accessible and
   decode to the quoted quantity in the executed guest's final memory.
   Screen the [assembled response](PRIVACY.md#n3x-hub-responses) before release.
4. Chain calls at the same address by sharing the actual intermediate
   store and ledger. [History.accounting](SoraSwap/CodeC10HubHistory.lean)
   preserves names and terms, and preserves ledger backing given a
   backed opening. The opening cumulative payout plus all payouts in
   the history plus remaining reserves equals cumulative mint and
   redemption fees. `cannotClaimTwice` rules out two consecutive accepted
   claims. A later claim can succeed after fees accrue again.

[HubCaller.confirm](C10HubCaller.lean) is an additional check on an
attached receipt. It reads the completed invocation's principal and
dispatch history, including program counters and service numbers, and
compares it in order to the sites selected by the quote. For an image
in the compiled registry, `HubCaller.matched` proves equal lengths,
strict instruction order, no repeated sites and exact pairing with the
recorded ledger operations, including omitted zero legs. The same
compiled image has a normal symbolic caller path with that sequence and
matching symbolic publication and frame arguments. `HubCaller.principal`
excludes dispatch and registration in the invocation. The symbolic
witness does not identify every intermediate register or host buffer
with the execution capture. The kernel fixture checks all eleven
positions for the example below.

The kernel checks [economic examples](SoraSwap/CodeC10HubChecks.lean),
[physical cells](SoraSwap/CodeC10HubCellChecks.lean), [returns](SoraSwap/CodeC10HubReturnChecks.lean)
and [response cases](SoraSwap/CodeC10HubPrivacyChecks.lean).
The [four-root fixture](C10HubStateTree.lean) and [history run](C10HubStateHistory.lean)
also execute at Lean elaboration time. They use synthetic request bodies
and eleven ledger operations. Depositing 10, 10 and 20 mints 36 units.
Burning those units returns 35 in total, then the owner collects 5.
This runtime check exercises the transition verifier without a live signature.

The transaction boundary must supply the true before and after commitments,
stores smaller than 2^64 entries, and conflict-free point proof frames.
The native capture, caller directory, identifier resolution, precision,
access permissions and final memory classifications must correspond to
that same execution. History allows the resolver and permissions to vary
between entries. The proof covers the hub projection. It leaves the
correspondence of individual host reads and writes, changes outside those
22 fields and native rollback to the execution layer. `CodeC10HubQuote.atomic`
establishes rollback for a failed modeled ledger batch. Administrative
changes such as `set_target_tolerance_bps` are outside this history.

## Funding across native receipts

For a successful batch, `FundingJournal.admission` gives an exact test for
the principal ledger. At every account and supply cell, each unit of a
debit must have an opening unit or an earlier credit. The grant, policy,
registration and amount checks in `FundingAdmission.permits` must pass
at each intermediate state. The result is the computed book. A missing
unit rules out success and leaves the committed ledger unchanged, even
when a later credit would cover the total.

`FundingIndex.find` selects a zero-based offset from cumulative amounts.
`FundingCausality.draw` uses only the prefix before the debit. This
implements FIFO without expanding a quantity into a list of units. No
two debits in a cell consume the same offset. A self-transfer must have
funds before its own credit. Appending a successful batch preserves the
assignment for each earlier debit, even across a change of grant.

`FundingReport.report` applies to every indexed operation. A registration
has zero quantity change. Mint and burn account for the matching supply
and owner entries separately. A transfer joins equal offsets for the same
asset on the two accounts. `FundingRoute.route` and `root` are inverse
on the opening or minted units and the closing or burned units.
`FundingPassage.inspect` gives the endpoints of the path through a
specified transfer offset. Strictly increasing operation positions bound
the traversal, including a transfer back to the sender. The choice of
FIFO gives one deterministic allocation of fungible units. It assigns no
on-chain token identities. Backing requires a backed opening ledger.

In the generated publication proof, `fundedHistories` applies this report
to all batches of a verified `NativeC10History.Span` in order. Each
position is tied to the corresponding selected native principal event
and its signed explanation. `NativeC10Conservation.Closing` reconciles
the nonempty history with the native store, including auxiliary effects
outside the principal allocation. Gas and auxiliary movements do not
create principal funding paths.

`writerHistories` uses `NativeC10WriterHistory.Linked` to pair a native
record and a released response with the same run, view and ticket. Each
step shares the ledger, native store, network and signer population with
its continuation. The result includes the report above, exact readback
and a protected receipt at every batch index. Each receipt retains its
own approval lookup and stateful grant checks. A supplied hub proof
requires the matching authenticated transition from `CodeC10HubReceipt`.
See [signed writer responses](PRIVACY.md#signed-writer-responses) for the
publication conditions. These are conditional checks on captured
executions. Source coverage alone cannot establish route-specific prices,
state openings, or that a live host actually ran these checks.

## Native custody at payment boundaries

[WriterCuts.boundary](C10WriterCuts.lean) splits a linked history at any
batch index. The halves meet at the same native store and application
ledger. The packet split follows the number of packets in the first
rows. An interior boundary inherits the next receipt's opening match.
The last receipt has no successor to supply that match.

For a nonempty linked history [NativeScope.finalIff](C10NativeScope.lean)
characterizes agreement at the end. On the chosen asset definitions
there must be no extra burn. On each chosen balance key the extra
debits and credits must cancel. Keys include the account, definition
and partition. The proof uses the allowed auxiliary event kinds and
the opening match of the linked history.

`NativeScope.check` requires at least one batch. It tracks each
principal operation’s asset and participating wallets, plus the
explicit scope for idle balances and collateral. It rejects positive
auxiliary debits and credits on watched keys, including a self-transfer
or a charge followed by a refund, and extra burns of watched assets.
Fees can still move on unrelated keys. `everyCut` proves agreement at
every prefix of the physical journal. `atPosting` locates the two
states surrounding one selected operation and proves its native step
and continuation. Prefix replay computes balances. Authorization
comes from the original linked history. `NativeScope.secured` requires
both that history and successful release with the writer output checks.

[VaultReserves](C10VaultReserves.lean) groups live shares and unpaid
obligations by underlying asset and custody account. `sharedExample`
checks two one-unit liabilities with only one unit held. Both
individual checks pass while the grouped check fails. With two units
the grouped check passes. [VaultCustody.boundaries](C10VaultCustody.lean)
combines opening coverage, the committed directory replay and native
agreement. At each batch boundary, including the close, the share
balances over the modeled accounts sum to native issuance and the
custody balance covers the combined debt. The surplus cannot fall
below its opening value. The directory's restrictions on operations
sharing custody still apply. `VaultCustody.release` also requires the
stronger check throughout each call. `atLeg` identifies an individual
payment within a vault notice.

[VaultInFlight.secured](C10VaultInFlight.lean) checks every physical
prefix against the notices with completed principal operations. Between
the [incoming transfer and share mint](C10VaultDepositLeg.lean) of a
deposit, the native account must also hold the full incoming amount
above those debts and the opening surplus. The amount counts once at
its custody key and share supply has not changed yet. After the mint,
the issued shares enter the debt total. The same release and receipt
boundaries carry the [credential checks](PRIVACY.md#secrets-split-between-receipts).
The theorem uses a logical prefix of the directory for this accounting.
It does not require the host to commit a storage root in the middle of
a call. The `stages` example checks all five cuts in the four-event
journal, including the unpaid redemption after the burn.

[DLMM](C10DlmmCustody.lean) connects the checked pool books to native
closing balances for base and quote, with position entitlements and
fee pots. [n3x](C10HubCustody.lean) connects an evidenced final hub
call to closing issuance and reserves, counting shared collateral
definitions once. These endpoint results require agreement on their
own scope. They do not establish an independent market value for
collateral or exclude temporary charges. Use the stronger journal
check to exclude such charges.

[CustodyExamples](C10CustodyExamples.lean) runs a synthetic deposit,
request and claim through both ledger models. It checks each native
payment prefix, closing solvency, a refunded outflow and a share burn.
The examples isolate ledger arithmetic. The general results still
require authentic inputs, complete account and vault coverage, correct
asset mapping and the relevant state commitments. No release check
here establishes that a live node supplied those inputs or ran it.

## User balances at every native event

[UserLegs.secured](C10UserLegs.lean) covers any nonempty linked
writer history accepted by `WriterCredentials.release`. Split the
tagged ledger immediately before or after any event. Count the
principal events on the left and replay that many operations of
the posted batches. For each mapped asset key whose account is in
the protected set, Lean proves all of the following.

- The native balance is the resulting principal balance plus incoming
  auxiliary credits. Auxiliary debits are zero, even when a refund
  would have restored the final balance.
- The ordered positive debits and their total equal those of the
  mapped principal prefix. Repeated operations retain their order.
- If the next event debits a protected key, it is a principal event.
  Its [authorization](NativeC10HistoryApproval.lean) includes the
  writer, signed request, charged account and applicable permission
  check. Every signer identified this way has the output protections
  of [WriterCredentials](C10WriterCredentials.lean).

The caller supplies the protected account set, ledger mapping and
execution evidence. For any mapped key, [NativeLegs.atCut](C10NativeLegs.lean)
gives an exact equation. Adding auxiliary debits to the native balance
gives the principal balance plus auxiliary credits. Adding auxiliary
burns to native supply gives principal supply.

## Enrolling wallets from a writer history

[WalletBalance.policy](C10WalletBalance.lean) extends an existing
protection policy. The [roster](SoraSwap/SignerRoster.lean) collects
every send and detached signature from the **whole** history. It adds
the global idle list and the idle list of every writer receipt. A profile
that signs late is protected from the first event. Exposure events grant
no authority. [WalletRegistry](C10WalletRegistry.lean) proves the
resulting account set is the smallest extension covering that roster.
The public projection uses the supplied profile indices, public keys
and owner encoding. Permutations and duplicates leave it unchanged.

Use this policy for all records in the linked history and for
[WalletScreen.release](C10WalletScreen.lean). The private check binds
each listed verification key to its stored seed and checks that any two
listed keys with the same owner are equal. It also accepts a separate
policy if that policy covers every enrolled owner. Missing coverage,
an inconsistent profile or two distinct enrolled keys sharing an
account block release. This test requires no global injectivity assumption.

[WalletBalance.automatic](C10WalletBalance.lean) combines the following
guarantees for a nonempty linked history that passes this check.

* Every enrolled account has the mapped balance and exact principal
  debits of [UserLegs](C10UserLegs.lean) at every native prefix.
* For **any** asset key at that account, a positive debit is principal.
  [WalletHistory.authorized](C10WalletHistory.lean) supplies the approved
  payment and a signed batch. Every matching signer in the payment
  evidence uses the enrolled verification key. Profile numbers can differ.
* If no active profile shares that key, or no posted batch tag names a
  profile with that key, [WalletBalance.atPrefix](C10WalletBalance.lean)
  and [WalletTotals](C10WalletTotals.lean) give an empty outgoing list,
  zero total debit and an exact balance equal to the opening amount plus
  every credit. This also holds for empty histories and assets outside
  the layout. A later refund cannot erase an earlier debit from this test.
* The [output check](PRIVACY.md#enrolled-keys-across-writers) applies to
  the same roster, including a profile declared in just one receipt.

[WalletAdmission.secured](C10WalletAdmission.lean) gives a sufficient
condition for short responses. If all five checked outputs have fewer
than 43 bytes, the added Base64 check always passes. The original
release must still succeed. The linked signing report supplies the
active bindings, leaving the extra idle bindings and the account
agreement check. A synthetic empty history passes with two enrolled
profiles sharing one key. A separate example checks four concatenated
copies of the ten-byte cover response against the added seed filter.

[Examples](C10WalletExamples.lean) exercise shared keys, a detached
signature with no matching batch, row enrollment and a missing guard.
The proofs require faithful records, complete event and ledger inputs,
the intended owner encoding and a trusted profile directory. An idle user
omitted everywhere has no automatic coverage. A user sharing a signing
key cannot infer exclusive control from an unused profile number.
The offline policy does not install a guard on the chain.

## Charges between any two events

[WalletPositions.interval](C10WalletPositions.lean) takes two cuts in
the native ledger, anywhere from the empty prefix to the end. It keeps
the opening, intervening and remaining replays together. The cuts can
fall inside a call or span many batches, including batches signed by
different people. The theorem covers every asset definition and balance
scope at each enrolled account. It also covers empty intervals and empty
histories.

[WalletSlice](C10WalletSlice.lean) pairs each operation with its batch
before flattening. The number of principal events before the interval
determines the starting index. The number inside determines the length.
Auxiliary events consume no positions in that sequence. For a positive
native debit, [debitAt](C10WalletPositions.lean) retrieves the operation
at the exact index, its batch tag, the matching signer and the approved
payment. Equal transfer amounts and repeated operations keep their own
positions. The signer's key receives the full output checks.

[WalletActivity](C10WalletActivity.lean) proves that the actual ordered
charges and debit total equal the charges and amounts from that slice.
The closing balance plus all principal debits equals the opening balance
plus all principal and auxiliary credits. [WalletSources](C10WalletSources.lean)
extracts sources of positive transfers and burns. Absence of a key from
this list is **equivalent** to having no outgoing events, zero debit and
a balance containing every credit. In particular this holds if the key
is outside the layout or no batch in the slice names its verification
key. A signature in a different part of the history grants no permission
to charge the key inside this interval.

The [vault examples](C10WalletIntervalsExample.lean) isolate a share
mint followed by a burn. They check an unrelated balance scope, positive
self-transfers and a fully refunded transfer. Zero quantities test the
source extraction independently of native admissibility. The
[statement projection](PRIVACY.md#wallet-statement-observations) states
which facts determine the reported amounts.

## Signed operations and browser receipts

[WireCertificate.atOperation](C10WireCertificate.lean) starts from a batch
index and an operation index within that batch. It requires a linked
history for the compiled writer set and a successful
[WireTaira.release](C10WireTaira.lean). It produces the native event,
ledgers before and after the event, the signer, the verified request and
the original call's decision for that operation. The converse
[atEvent](C10WireCertificate.lean) starts from any principal event in
the supplied history. [WireLocation.unique](C10WireLocation.lean)
identifies both indices, including when several calls or operations
have the same amount. Auxiliary events remain in the physical history
and do not consume a principal index.

[WireAdmission.admitted](C10WireAdmission.lean) recovers the original
call's admission function, runs the earlier operations with it, and
proves it grants the operation at the resulting application state.
The rest of the call also succeeds. Failed calls and empty calls
contribute no operations. The separate [accounting replay](C10WireOperations.lean)
checks ledger rules at every principal index. Its simplified admission
function is sufficient for computing states. The permission conclusion
uses the original function.

| Operation | Application and [native effects](C10WireEffects.lean) |
| --- | --- |
| Register once | The definition was absent. Registration installs the selected numeric specification and changes the application policy to single issuance. |
| Mint | The quantity is positive and permitted by the policy and numeric specification. The destination balance and supply increase by that quantity. A single issuance closes the policy. |
| Burn | Both the source balance and supply cover the positive quantity. Both decrease by that quantity. |
| Transfer | The source funds the full positive debit. The destination receives the full credit. Supply stays fixed, including for self-transfers. |

Each successful step preserves balances outside the touched keys and
the supply and specification of other definitions. Backing is preserved
from a backed initial state, with a duplicate-free native key list
covering all touched keys. Native and application balances can differ
by the auxiliary flows in the corresponding [ledger cuts](C10NativeLegs.lean).
For a protected account every positive principal debit identifies the
signing key's account. The proof allows multiple profile indices to
refer to that key.

[WireHistory.complete](C10WireHistory.lean) constructs an ordered list of
verified observations for every linked history with a typed network.
[WireHistory.sound](C10WireHistory.lean) ties each accepted observation
to the recorded request body, registered deployment address, method,
account, payload and both signature checks. [WireOrder](C10WireOrder.lean)
uses freshness over this history. A full body, timestamp and nonce
can occupy only one slot across accepted lists for the same batches.
An omitted or extra observation fails the length check. This statement
does not prevent replay against an independent history.

The Taira check requires the modeled testnet selection with chain
`fc56984b-2be7-431d-840e-21514d1883f0`, account discriminant `369`
and [the exact network identifier](SoraSwap/WireNetwork.lean).
The [cover payment example](C10WireCover.lean) uses a synthetic network
and demonstrates both successful verification and refusal after a
failed payment, duplication or signature substitution in the trace.
[WireExamples](C10WireExamples.lean) rejects that synthetic request
under the Taira network. The offline evidence gate also requires the
[disclosure checks](PRIVACY.md#browser-receipts-and-original-sends).
It assumes complete and accurate execution, event, deployment and
client records. It establishes no live chain identity, remote acceptance,
native SCCP settlement or implementation equivalence.

## Failed attempts and retries

[FirstRejection.first](SoraSwap/FirstRejection.lean) finds the unique
first rejected operation in a failed asset batch. It returns the
zero-based index, the operation and the tentative state immediately
before it. Every prefix ending before that operation succeeds. Every
prefix containing it fails. The proof identifies a refusal by the
admission function or a failed ledger rule for registration, mint,
burn or transfer. The entire application batch rolls back, including
any successful prefix. [AttemptGate.release](C10AttemptGate.lean)
returns the original wallet output. Removing the failed invocation leaves
that output unchanged when the other inputs are fixed.

[AttemptRollback.trim](SoraSwap/AttemptRollback.lean) removes rejected
and empty invocations. It preserves the final application ledger,
operation journal, posted batches, observations and the list of events
preceding each posting. A send or disclosure before a failed call stays
in that list for a later retry. [AttemptLift](SoraSwap/AttemptLift.lean)
recovers the original call and its prefix from a committed batch.

The offline gate computes postings from the supplied attempts and
checks the receipt list against these postings. For each successful
nonempty call, [EarlierSend](C10EarlierSend.lean) requires the exact
capture, including its HTTP signature, from a matching browser send
before that call. This ordering check alone permits a send that preceded
a denied attempt. [Block membership](#committed-transaction-membership)
additionally rules out a second inclusion of the same transaction.
[EarlierValid](C10EarlierValid.lean) constructs a list
satisfying public verification and that ordering for a linked history.
The [delay example](C10AttemptExamples.lean) shows why checking membership
in the complete send log alone cannot establish the order. Moving the
send past the call leaves the final log and postings unchanged and
fails the earlier-send check.

Given a linked history for the trimmed steps and acceptance by the gate,
[AttemptOutcome.classify](C10AttemptOutcome.lean) distinguishes empty,
rejected and committed calls in the original sequence. Only a successful
nonempty call advances the receipt index, by one. For every operation in
that call, [AttemptOperation](C10AttemptOperation.lean) relates the
operation to the original signer, request, earlier send and principal
event. Admission is checked at the state after all preceding operations
of the same call. [AttemptInterval](SoraSwap/AttemptInterval.lean)
identifies the postings belonging to any consecutive range of steps.

The failure condition here is rejection by `Ledger.run`. The proof
assumes accurate records and the existing compiled execution link for
committed calls. It does not classify all VM or Torii errors or rule out
fees, auxiliary events or other side effects of failed submissions.
The [observation checks](PRIVACY.md#observations-before-payment) apply
even when a range has no posting.

## Payments across histories

[SerialRelease.release](C10SerialRelease.lean) checks a sequence of
histories starting from an application ledger and a private list of used
transactions. It returns the next checkpoint and one wallet byte stream
on success. This is an additional offline policy. The ordinary HTTP
verifier and independent runs starting from different snapshots do not
enforce this policy.

### What consumes a payment reservation

[TransactionReceipt.verified](SoraSwap/TransactionReceipt.lean) identifies
the verification key and both signed messages in each accepted receipt.
The reservation uses the canonical public key and the marked 32-byte
[transaction signing digest](SoraSwap/PayloadHash.lean). The gate checks
that the signing message computed with the supplied hash function agrees
with the concrete Lean digest on each observed transaction payload.
It does not assume that two different payloads have different digests.
A repeated key and digest are refused even when other fields differ.

[TransactionOnce.reserve](SoraSwap/TransactionOnce.lean) checks uniqueness
over the old list followed by all incoming transactions. A duplicate
either within the new list or in the old list rejects the whole update.
[TransactionPosition](SoraSwap/TransactionPosition.lean) proves that
different profile indices using the same verification key cannot spend
the same transaction twice. Reusing an identical verified request body
also fails, even under different HTTP headers. The proof allows multiple
signatures for a message. [TransactionBatch](SoraSwap/TransactionBatch.lean)
shows that changing the choice of valid receipts for the same batches
does not change the resulting checkpoint list.

One reservation covers a whole committed batch, which may contain many
operations. A rejected or empty invocation contributes no payment
reservation. Its [block ID](#committed-transaction-membership) may
already have been recorded.
[TransactionJournal](SoraSwap/TransactionJournal.lean) advances both
balances and the list from the same opening checkpoint. The next
snapshot contains exactly the old entries followed by one entry per
posted batch. [SerialGate](C10SerialGate.lean) also requires the original
client, send, credential and publication checks for that history.

### Composition and recovery

[SerialRun.locate](C10SerialRun.lean) gives the balances and list at
each boundary. [SerialChronology](C10SerialChronology.lean) proves
that the earlier browser sends remain valid when histories are joined.
Each part needs its own preceding send. The combined release additionally
checks the complete history under the combined policy, including
[output across histories](PRIVACY.md#output-across-histories).

[SerialTrace.Consecutive](C10SerialTrace.lean) requires the native closing
store of one history to match the next opening store. It requires linked
compiled evidence for the committed steps of each part. From these
premises, Lean constructs a single linked execution.
[SerialOperation.atOperation](C10SerialOperation.lean) identifies the
original authorization, native ledger effect, receipt and unique
position in the updated list for every operation. The converse
[atEvent](C10SerialOperation.lean) starts at a principal native event.
The ledger effect and signer claims need this execution evidence.
The transaction list and global byte screens can be checked without it.

[SerialRecovery](C10SerialRecovery.lean) models an interruption before
the checkpoint write, a lost response after the write and a normal
delivery. Before the write, this payment check alone permits a retry.
After the write, a retry containing that payment fails even after arbitrary
intervening jobs. The proof assumes a single serialized writer, atomic
persistence of both fields and use of the latest authentic checkpoint.
It provides no persistence mechanism or protection against concurrent
writers, forks, storage rollback or an incomplete starting record.

The [funded example](C10SerialRetry.lean) has enough balance to pay twice.
Public verification would still accept the repeated receipt. Keeping the
reservation blocks it. Clearing only the used list permits another
payment in the model. [Other examples](C10SerialExamples.lean) exercise
a modified HTTP header and a distinct transaction from the same signer
at the reservation check. [The two-denial fixture](C10SerialFixture.lean)
runs the complete offline gate with synthetic credentials, preserves a
prior reservation and refuses a recorded key exposure.

## Bridge retirement path

[BridgeAdmission](C10BridgeRetirement.lean) ties a selected
[retirement](BRIDGE_REGISTRY.md#reconciling-native-releases) to the
restored `finalize_inbound` ticket. It checks the bridge address, signer,
role, resolved vault, route, message ID and canonical gross amount.
Given the admission and decoding premises, the generated
`writerAdmission` theorem supplies the first guest frame for the same
signed submission. The example admits one whole unit to the vault and
rejects a different recipient, the net amount and an unscaled quantity.
`sameRetirement` identifies the decoded call and permit with the
[shared inputs](SoraSwap/BridgeVaultExample.lean) to the synthetic
[native retry](NativeBridgeExamples.lean). That example exercises
decoding and accounting. The signature premises apply separately.

[BridgePath](C10BridgeControl.lean) identifies the unique loaded file
and root via the compiled bundle's name inventory. The root starts at
byte 6464, word 1616. The nine half-open word ranges in `region` are
a witness. [BridgeControl](SoraSwap/BridgeControl.lean) checks the
decoded instructions and their successors against the artifact. It
checks callees and return continuations and retains both successors
of every branch except the following two.

| Word | Required observation | Next word |
| --- | --- | --- |
| 1772 | Register 10 is nonzero | 1773 |
| 1822 | Register 17 is zero | 1832 |

[BridgeGuest](SoraSwap/BridgeGuest.lean) reads the two predicates
from the guest registers before taking those steps. On any prefix
accepted by the monitor, the ordinary execution reaches exactly the
same state. No visited instruction, including the current one, calls
transfer, mint, burn, definition registration or a nested contract.
The kernel checks both branch outcomes and rejects a witness missing
word 1832. It also confirms the mint at word 1902 and the transfer at
word 3079 are real instructions in this image.

[BridgeComparisonPath.retirement](C10BridgeComparison.lean) now derives
both branch tests from ordinary guest execution under the following
conditions. The theorem links the selected permit, signed browser delivery,
first frame, completed guest invocation and disclosure check.

* [BridgeRecipient](SoraSwap/BridgeRecipient.lean) locates the recipient at
  index 2 of the signed arguments. It proves that the word at the opening
  argument pointer plus 16 addresses the canonical envelope for the
  resolved account. The address is at least 0x100000. The account directory
  must agree with the canonical encoding on resolved names.
* [BridgePredecessors](SoraSwap/BridgePredecessors.lean) checks all 4,451
  words. Every incoming edge to either sequence's interior must come from
  the preceding instruction. The proof rules out calls into the interior
  and return addresses saved there. The kernel also checks literal 4 in the
  compiled table as a canonical integer zero.
* The [input conditions](SoraSwap/BridgeRecipient.lean) apply at every
  visit before completion. At word 1768 the helper's stack slot must
  contain a pointer to the registered domain and the guest must see the
  file's literal bytes. At word 1814 register 9 and its readable account
  bytes must still match the signed argument. Register 5 must identify the
  registered vault. The complete account envelopes must fit in the address
  interval from 0x100000 inclusive to 0x210000 exclusive. Allocations,
  ownership and the authenticity of the registry remain external.
* [BridgeReview](SoraSwap/BridgeReview.lean) checks these inputs and
  the replies at words 1771, 1815, 1818 and 1819 during a single replay.
  The check succeeds exactly when the original guest returns the same
  result and the required conditions hold along that execution. It
  compares each register change with the [reference replies](SoraSwap/BridgeOperands.lean)
  and rejects any store by those four services. It leaves all other
  instructions and host replies unchanged.
* [BridgeComparison](SoraSwap/BridgeComparison.lean) follows the
  load, literal pointer, copies, two publications, comparisons and XOR.
  It derives register 10 equal to one at word 1772 and register 17 equal to
  zero at word 1822. The account pointers can differ. Equality uses their
  validated canonical envelopes.
* [BridgeExecution](SoraSwap/BridgeExecution.lean) proves that every
  prefix through the checked invocation's step count passes the monitor.
  A completed invocation that passes this review has an
  empty journal of transfers, mints, burns, registrations and nested calls.
  Ordinary storage writes and fees are outside that journal.
  [Memory and disclosure checks](PRIVACY.md#bridge-retirement-deliveries)
  apply to the same invocation.

The kernel executes the two short sequences in the compiled image with
synthetic memory. Domain zero continues to word 1773 and domain one goes
to 1890. Equal accounts at distinct addresses go to 1832 and different
accounts go to 1823. The review rejects the other domain, the different
vault, an extra register update and an unexpected write, even when the
last two return the expected Boolean. These examples start at the
comparison sequences. A complete successful replay is a premise of the
retirement theorem. Run `make verify-lean-c10-compare` for the compiled
specialization and examples in the ordered publication checks.

[Source checks](../scripts/check_bridge_comparisons.py) detect changes in
the reviewed Iroha dispatch, integer and public TLV validation, comparison,
register access and publication code. They do not prove refinement of the
Rust implementation or the deployed binary. The proof still relies on
memory ownership, resource checks, the integer and hash libraries, and
the actual storage binding. It does not prove liveness or durable write
equivalence. The [native batch proof](NativeBridgeBatch.lean) requires
authentic SCCP observations, an independently approved schedule and native
routes that all pay XOR. The C10 checks cannot see the native asset. The
[registry review](BRIDGE_REGISTRY.md#vault-coverage-at-every-step) checks
it. A
governed SCCP settlement adapter is still missing.

## Bridge storage and replay

[BridgeStoragePath.retirement](C10BridgeStorage.lean) adds a private
storage review to the [comparison proof](#bridge-retirement-path). One
index in the approved batch selects the payout, the signed browser
delivery and the opening balance. For each asset key, earlier
retirements in that batch reduce the amount available at this index.
The same guest invocation must pass the comparison, storage and
[disclosure](PRIVACY.md#bridge-retirement-deliveries) checks.

The [plan](SoraSwap/BridgeStoragePlan.lean) follows control flow through
the 834-word region of the retained bridge image. Its invariant counts
pending services in the current function and each saved continuation.
The [trace](SoraSwap/BridgeStorageTrace.lean) captures the operands and
readable memory on both sides of each tracked service. The projection
omits ten specific service IDs for helper work such as path construction,
encoding and allocation. Every other service must occupy a slot in the
following schedule. An extra query, scan, deletion or unknown service
would break the schedule on a reviewed return.

| Guest word | Service | Required observation |
| --- | --- | --- |
| [25 ordered sites](SoraSwap/BridgeStorageWire.lean) including repeats | GET | Each reply matches its opening, including absence. |
| 1782 | quantity comparison | Positive amount at most the available reserve, returning one. |
| 1795 | subtraction | Available reserve minus the scheduled payout. |
| 1813 | SET | The returned quantity in `AssetLockedTotal` for this key. |
| 1851 | SET | Integer one in `ConsumedInbound` for this message. |

There is no DELETE in this projection. [Wire checks](SoraSwap/BridgeStorageWire.lean)
bind field names and schemas to the image. Guest paths use the encoded
map key. Physical paths also include the contract address hash.
[Read checks](SoraSwap/BridgeStorageReads.lean) require one proof per
distinct physical key in first-use order at one pre-call root. They
compare the path and returned bytes at every occurrence. An omitted
proof cannot supply a default. [Typed checks](SoraSwap/BridgeStorageTerms.lean)
bind the authority, enabled route, registered asset, pause state, local
domain, freshness and reserve. [Origin](SoraSwap/BridgeStorageOrigin.lean)
recovers the exact vault account envelope used in the comparison from
the route record or, on proven absence, the treasury. A local domain
requires absence or a stored zero.

[Audit](SoraSwap/BridgeStorageAudit.lean) combines the reads with the
[arithmetic and write checks](SoraSwap/BridgeStorageDelta.lean).
[Journal](SoraSwap/BridgeStorageJournal.lean) proves that the shared
state verifier accepts all 27 storage events with exactly these opening
proofs. Replaying the events produces the two-record overlay.
[Effect](SoraSwap/BridgeStorageEffect.lean) proves its decoded balances
and consumption flag agree with the selected retirement. Other physical
keys are unchanged. A later review cannot accept the same message while
the marker remains, even on another route or after unrelated updates.

For a separately authenticated later root, `BridgeStorageJournal.confirm`
checks the reserve and message proofs in that order. With valid proofs
for the two distinct paths it succeeds exactly when both records match
the proposed bytes. This checks two cells. The relation of either root
to a finalized transaction, persistence across restarts, absence of
other committed changes and the governed native settlement adapter
require independent evidence. Theorems assume a correctly scoped
contract, authentic registry and resolution, valid codecs and memory
model, adequate resources, complete observations and the size and
no-conflict conditions of `CodeC10Cells.Trust`.

[Kernel examples](SoraSwap/BridgeStorageChecks.lean) use synthetic
memory and point proofs to exercise the read and write checks.
[Source checks](../scripts/check_bridge_storage.py) pin the corresponding
Iroha path, dispatch, framing and value handling. Neither supplies a
live delivery or proves the Rust host refines the model. Run
`make verify-lean-c10-compare` for the ordered checks.

## Certified keyed State

Two questions need separate evidence. Was a specific signed request
included successfully in the selected block? Do the complete opening and
closing tables agree with its proposed effects and the surrounding
journal? The checks below require independent chain selection and
private access to the relevant originals.

### Block and transaction selection

The [native adapter](../scripts/keyed_state_receipt.rs) requires a
`VerifiedSumeragiBlock` and `SelectedStateSchemaV1`. Supply an independent
network, height of at least two, header hash and schema digest. The reader
checks Global scope and takes both `parent_world_state_root` and
`world_state_root` from this execution. The first covers the published
parent state entering the block. The second covers the execution result.
Substituting the previous block's execution result for the parent would
skip publication. Later publication and recovery need separate evidence.

`Receipt::authenticate_ordered` verifies successful external transactions
and their input and output membership, then compares the adaptive payload
and detached transaction signature to the expected bytes. The HTTP
signature belongs to a different message. The reader returns strictly
increasing Network input indices. Governance rows can shift the output
indices. Matching counts and distinct payloads are mandatory. An empty
selection authenticates the pinned block alone.

[KeyedJournal.certified](SoraSwap/KeyedJournal.lean) uses those native
facts as premises. For each successful nonempty principal invocation it
recovers the preceding browser delivery, its credential check, the
permitted operation list and the matching record at the batch's exact
ordinal. It checks both signed fields and the network. It also proves
[accounting against the same two roots](ASSET_COVERAGE.md#certified-asset-tables).
The selected sequence may have gaps. Its completeness, the trusted
registry, the transaction-to-effects mapping and the native verifier's
correctness remain external obligations.

### Blocks containing only audited transactions

For a block consisting entirely of successful, nonempty principal calls,
use `Receipt::authenticate_complete` and
[KeyedCoverage.block](SoraSwap/KeyedCoverage.lean). The stricter check
compares both authenticated leaf counts with the batch count. At each
ordinal from zero, both the Network input and typed output must occupy
that exact position. An empty list requires both commitments to be empty.
An extra internal output, an unrelated transaction, a failed call or a
shifted position makes this profile inapplicable. Use selective checks
for mixed blocks and retain the explicit coverage obligation.

This establishes coverage of the two transaction trees, conditional on
native authentication. It does not reconstruct the instructions inside
an output, detect canceling changes between endpoints or prove that a
host emitted every observation.

### Complete and selective reads

1. [KeyedWorld](SoraSwap/KeyedWorld.lean) models the native schema,
   framed hashes, subtree counts and branch directions. The proofs
   assume binding between the finite sets of frames used by the witness
   and actual world. They make no global injectivity assumption.
2. [KeyedRank](SoraSwap/KeyedRank.lean) derives the terminal row and its
   rank from the path and authenticated counts. [KeyedPoint](SoraSwap/KeyedPoint.lean)
   distinguishes absence from a present empty value using valid routing.
3. [KeyedRange](SoraSwap/KeyedRange.lean) checks consecutive ranks, both
   boundaries and at most 8,192 originals per half-open interval.
   [KeyedPages](SoraSwap/KeyedPages.lean) proves full coverage for adjacent
   pages from the empty lower key through the unbounded end of one table
   in one ordered world. Empty intervals also require evidence.
4. [KeyedImage](SoraSwap/KeyedImage.lean) checks that re-encoded cells equal
   all originals in order. For `world.smart_contract_state` this uses the
   compact path length and eight-byte little-endian vector length. The
   native source supplies valid canonical StatePath text. Lean checks
   the 1–16,384 byte bound and proves the encoding distinguishes paths.
   The two asset tables use bare keys and values.
5. [KeyedDelta](SoraSwap/KeyedDelta.lean) checks each read in order and
   compares every old key, new key and attempted write. This catches a
   missing insertion even if both extracts omit the key. Acceptance
   implies exact replay including deletions, and preservation of every
   unwritten key.

[KeyedStatePath.retirement](C10KeyedState.lean) checks a single approved
bridge delivery against the same successful transaction and embeds the
25 reads and two writes in the surrounding contract journal. The reserve
and consumed marker have the decoded post-call values at block end if
no later write replaces either record. Authenticated endpoints alone
cannot identify the author of an interior write or exclude canceling
changes. The proof requires the complete, correctly ordered capture.
[BridgeCheckpoint.Position](SoraSwap/BridgeCheckpoint.lean) fixes the
two books and the exact lock debit for that payment index. The
[native proof](BRIDGE_REGISTRY.md#returning-to-signed-operations) uses
the same index in the supplied retirement sequence. The additional
[write screen](PRIVACY.md#bridge-retirement-deliveries) must pass for
the joined request, result, paths and final value bytes.
The governed native SCCP settlement binding remains open.

For a smaller disclosure, [KeyedPosting](SoraSwap/KeyedPosting.lean)
checks exactly two scoped originals against the selected result.
[Selected row privacy](PRIVACY.md#selected-keyed-rows) describes what
this projection reveals. The current native point provider requires
authorization and retained certified Global state. Complete ranges
require independent access to the state owner. Keep the captures private.

### Certified asset events

A successful transaction result includes callback steps, independent
batch outcomes, optional fees and contract emissions. These fields alone
do not enumerate every ordinary asset instruction. The complete execution
also commits to the ordered external `EventBox` stream. The following
audit reads the latter, including events outside the selected operations.

1. [EventTree](SoraSwap/EventTree.lean) hashes each bare adaptive original
   using the marked native digest, wraps its typed hash in the application
   leaf domain and merges completed subtrees in order. It promotes an
   unpaired right edge without duplication. The proof preserves every
   occurrence and its order through the frontier. The checker compares
   both the leaf count and the root, with no commitment for an empty
   stream. Binding is assumed for the finite frames of the presented
   and actual trees.
2. [EventWire](SoraSwap/EventWire.lean) reads the compact envelope, the
   two shared data wrappers, direct or domain-scoped routing and the
   fields of each supported event. Every selected original must encode
   back to the same bytes. [EventInclusion](SoraSwap/EventInclusion.lean)
   proves that a wrapped asset or definition cannot pass as unrelated.
   [EventProjection](SoraSwap/EventProjection.lean) recovers the original
   positions and rejects malformed quantities and unsupported asset events.
   The interiors of unrelated families remain opaque.
3. [EventJournal](SoraSwap/EventJournal.lean) checks each contiguous group
   against the ledger at that operation, including intermediate supply
   and wallet creation. Unrelated events may occur between groups. A
   gap within a group or leftover asset records fails the check.
4. [EventCoverage.checked](SoraSwap/EventCoverage.lean) uses one certified
   execution for the inputs, outputs, event commitment and keyed tables.
   [EventLink.signed](SoraSwap/EventLink.lean) identifies the original
   bytes of each event in the group for any operation of an approved
   successful call. [EventIdentity.unique](SoraSwap/EventIdentity.lean)
   proves uniqueness of the recovered operation list under fixed reverse
   lookup and partition resolution.

The [native event reader](../scripts/keyed_asset_events.rs) extends the
verified block receipt. It checks the commitment over all originals
before filtering. Both transaction profiles require the entire relevant
event projection to agree with the journal. An unrelated asset change
in a mixed block can therefore prevent acceptance even when a selected
transaction has a valid inclusion proof.

Event matching uses order and contents. Asset events lack a transaction
identifier. The private trace, authorized key directory, permits, emission
semantics and actual native execution must be independently established.
A matching stream alone cannot prove that a specific internal call caused
a change or that the host emitted a record for every state mutation.
See [event accounting](ASSET_COVERAGE.md#event-accounting) and
[private wallet statements](PRIVACY.md#certified-wallet-statements).

### Transaction quantity evidence

The [strict quantity review](SoraSwap/QuantityCoverage.lean) checks the
[certified event profile](#certified-asset-events) and adds evidence for
the transaction that moved each quantity. Use it only with complete
private records from the same execution.

1. The trusted reader selects the network, height, block header and State
   schema. [Receipt](../scripts/keyed_state_receipt.rs) requires a verified
   Global block and checks the complete ordered list of successful Network
   transactions. It matches the canonical payload and primary signature to
   each expected delivery. Iroha verifies the signature or multisig bundle
   and threshold. The bound witness must also identify the primary
   signature, which is the first member's signature for multisig.
2. [Receipt::quantity_effects](../scripts/keyed_effects.rs) checks the D7
   source archive with Iroha's verifier against the block's ordinary writes
   root. It requires complete coverage and one routed execution call per
   committed input, in order, with the same execution call hash. It checks
   each original tape's full context, length, canonical digest and
   ordinals. An entry with no effects has no statement. Retirement and
   additional protocol entries cause rejection.
3. Supply the verified entries and their original quantities to Lean in
   the same order. Supply complete keyed ranges for balances, definitions
   and `world.axt_asset_incarnations` at both roots. The importer must
   preserve the bytes and group the fields exactly as in
   [QuantitySource](SoraSwap/QuantitySource.lean) and
   [QuantityFact](SoraSwap/QuantityFact.lean). Native signature, archive,
   inclusion and projection correctness are premises of
   `QuantityCoverage.Authentic`. Lean checks the projected positions and
   arithmetic. It relies on the native verifier for the D7 digest.
4. Select the allowed instructions and the execution plan independently
   for each signer and request. The plan pins the lane and dataspace,
   the optional statement's slot, permission root and transaction set,
   and the authority and authorization context of each quantity effect.
   [QuantityAuthority.plans](SoraSwap/QuantityAuthority.lean) computes
   the expected authority digest from the native account's
   `Encode::encode` bytes. For a contract call, obtain the approved
   frame's subject via `ContractAddress::subject_id`. It can differ
   from both the requester and the debited wallet. The authorization
   context still needs trusted policy or independent replay evidence.
   Copying it from the submitted tape cannot establish consent.
   [Registration](SoraSwap/QuantityLifecycle.lean) also requires the
   registration-time header hash and ordered lifecycle ordinals. A caller
   must obtain these from the execution owner. Other lifecycle transitions
   can consume ordinals, so counting asset registrations alone is unsafe.
5. [QuantityLink.signed](SoraSwap/QuantityLink.lean) relates the original
   signed delivery, actual admission, intermediate balances, effect and
   ordered event group. [QuantityOrigin.recover](SoraSwap/QuantityOrigin.lean)
   runs the argument in reverse. Under these premises, an execution
   identity and effect ordinal identify one original at one position.
   See [quantity accounting](ASSET_COVERAGE.md#transaction-quantity-accounting)
   and [private results](PRIVACY.md#private-quantity-reviews).

Every selected Network transaction must have a successful nonempty
principal batch. A registration-only batch can have an empty quantity
tape. Unrelated calls, failed transactions, missing tapes and unplanned
fee movements can prevent acceptance. Do not infer an empty list from an
unavailable archive. This offline reader requires authorized access to
originals. It does not fetch them through Torii, establish that a public
network retains them, or authenticate an internal contract call stack.

### Ordinary authorization

Two offline checks narrow the [transaction quantity review](#transaction-quantity-evidence).
They require independently approved arguments and subjects for the same
signed request. Deriving the expected plan from observed effects would
defeat the authorization check.

1. [PurposeCoverage](SoraSwap/PurposeCoverage.lean) expands each approved
   instruction into its ordered effect rows. [PurposeFrames](SoraSwap/PurposeFrames.lean)
   models ordinary user transfers under transaction authorization with
   enforced control and implicit receipt. Six length-delimited Norito
   frames commit to the debit authority, transcript, source, controls,
   subject and ordered bindings. An atomic batch shares one context.
   The context of each independent success covers its single leg.
   Repeated identical legs under one subject can share context bytes.
   Execution identity and ordinal separate these rows. Mint and burn
   use different tags in a single supply frame. [PurposeBinding](SoraSwap/PurposeBinding.lean)
   proves that valid original bytes determine the instruction.
   [PurposeSeparation.unambiguous](SoraSwap/PurposeSeparation.lean)
   extends this to whole ordered instruction lists given hash binding
   on the compared originals. Failed independent legs leave no quantity
   effect and need separate outcome evidence.
2. [PurposeContract.review](SoraSwap/PurposeContract.lean) additionally
   requires an ordered principal host input for every operation in each
   selected call. This profile admits direct transfers, ordinary mint
   and burn, and registration. It excludes native batch instructions.
   [PurposeExecution](SoraSwap/PurposeExecution.lean) matches an actual
   effect to a signed call and conversely locates every monetary operation
   in that call. [Registration and issuance](ASSET_COVERAGE.md#ordinary-principal-operations)
   have separate owner and issuer checks.
   [PurposeRetention](SoraSwap/PurposeRetention.lean) requires the
   verified images, event trace, matching host decoding, valid initial
   queue and successful host run. It then proves reachability from the
   executing image's entry and the retained position after the prior
   queue prefix. The host directory must authenticate the contract
   instance, active subject and context, entry grant and canonical
   account bytes independently. The review alone cannot attest host
   provenance, a child call's parent or the completeness of execution.

The [native helper](../scripts/keyed_purposes.rs) compares a complete
call from `Receipt::quantity_effects` with independently supplied
`Plan::account` or `Plan::contract` values via `verify_call`. Resolve
physical wallet IDs against the correct dataspace before constructing
the plan. A scoped transfer can fail the joint review when the original
event only names an unqualified wallet. Keep such a case unsupported.
Reject unsupported policies, unexpected fee or protocol effects and
missing archives. Bound the workload before processing. The Lean frame
proofs require compact fields under 16,384 bytes and lengths fitting the
checked encodings. The native helper checks effect order, grants and
arguments. The full Lean model separately checks arithmetic, state,
signatures and events. The [one-use read model](PRIVACY.md#one-use-wallet-statements)
requires the stricter contract review.

### Native contract grants

The joint profile checks which deployed subject authorized an ordinary
principal movement. Use it with the [ordinary authorization](#ordinary-authorization)
review and a trusted historical reader. The Lean model checks two
representations of the same execution.

1. [GrantRecord](C10GrantRecord.lean) specializes the native receipt to
   the retained compiled images and strict debit checks. [GrantSeries](C10GrantSeries.lean)
   relates a native history to ordered transactions. Each accepted call
   starts at the previous native store and the ledger after just its
   predecessors. The receipt needs checked execution, authenticated
   signatures and historical observations. Its verification Boolean
   alone cannot establish these premises.
2. [GrantWriter](C10GrantWriter.lean) identifies the actual instruction,
   its writer, contract path, active subject and handler boundaries.
   [GrantAddress](C10GrantAddress.lean) checks deployment derivation on
   [synthetic inputs](SoraSwap/GrantVectors.lean).
   [GrantBook](SoraSwap/GrantBook.lean) derives the subject directory
   from execution. [GrantReview](C10GrantReview.lean) checks the network,
   ordered event sites, origin stamps and subject bytes at every occurrence.
   An incoming directory cannot change this decision. A conflicting
   assignment to a reused numeric subject fails the table comparison.
3. [GrantLayout](C10GrantLayout.lean) checks the physical global wallet
   bytes, scope, account and both registry indices at every touched key.
   It uses all 16 identifier bytes in big-endian order as the native Lean
   definition name. It checks the compact framing and proves that the
   name reconstructs the complete 32-byte physical key. The opening
   record, when present, and the required closing record must each
   carry the global balance policy. This also covers registration
   without requiring a wallet change.
   [GrantPayment](C10GrantPayment.lean) joins each original quantity
   effect to its signed operation, actual writer and authority digest.
   Its converse covers each monetary operation. Registration follows
   the separate lifecycle trace. [GrantDebit](C10GrantDebit.lean)
   derives the protected payer's signing identity and exact pre-apply
   permission. See [operation coverage](ASSET_COVERAGE.md#native-contract-grants)
   and [private reads](PRIVACY.md#owner-only-native-statements).

The caller must obtain the complete authenticated execution, historical
stores, D7 originals and registration inventory for the same chain,
transaction order and state interval. Supply a backed opening ledger,
mapped invocations, correct account encoding, numeric scales, the
protected population and the expected signing and spending policies.
Use the same naming convention when importing the native state and
permissions. The native ledger model uses natural numbers as names.
The on-chain wire format keeps its compact byte representation. The model relies on the
stated finite hash bindings, signature assumptions and VM semantics.
Equality of endpoint roots or a successful grant table comparison alone
cannot establish these facts. No live execution or successful end-to-end
witness for the whole joint profile is supplied here.

The [offline Rust reader](../scripts/keyed_grants.rs) implements part of
this comparison in `Receipt::contract_grants`. It checks a direct signed
contract invocation, expected code, deployment, manifest, revision,
lifecycle, alias observations and ordered parent to child callers. It
checks supplied frames at dispatch and before and after the instruction.
It supports ordinary Kotoage entrypoints with `Anyone` or a named instance
grant. A malformed candidate can stop its permission scan. The broader
native model also treats other entry kinds and distinguishes malformed
payloads from deferred decoding. The reader must authenticate the path,
historical data, globally unique alias bindings, publisher, role assignments
and complete operation list independently. Separately check handler
permissions, spending limits, registration coverage, journal arithmetic
and the event and state proofs. Bound input sizes and keep this evidence
private. The Rust comparison does not construct a Lean history witness.

### Registration history

The [joint native review](C10GrantReview.lean) now requires a private
[execution capture](SoraSwap/LifeClock.lean) for the complete signed
cut after genesis. Keep the execution-time header hash separate from
the finalized block pin. Use the same provisional header for the whole
cut. Every signed call needs one capture with its execution identity,
including those with no registration and those with no quantity effect.

Iroha's `next_lifecycle_transition_seed` starts at zero in a transaction.
Both registering an asset and staging a pending contract lifecycle
transition consume the current position and advance it with checked
`u64` arithmetic. The trusted reader must supply **every consumption in
order**. Use `none` in a Lean seed only for an observed pending contract
transition. A registration must include its host index and full physical
definition key. Reject unknown or unavailable observations. A missing
trailing pending transition cannot be detected from endpoint roots.
The source comparison pins the reviewed consumers and checks their
reference counts across the native core. This detects drift in the
reviewed code and cannot authenticate a historical trace.

1. [LifeBlock](SoraSwap/LifeBlock.lean) checks the execution identities,
   capture count and calls. [LifeColumn](SoraSwap/LifeColumn.lean)
   matches each registration to the host instruction, lifecycle seed and
   approved policy. For a call that registers an asset, the policy
   must name that same execution header. The D7 payment index advances
   only for monetary operations. One pending contract transition before
   the first registration gives that registration seed index one even
   when its payment index and host index are zero.
2. [LifeRun](SoraSwap/LifeRun.lean) replays the exact order. Only an
   absent key can be installed. Every payment must present the token
   already live at that step. [LifeInventory](SoraSwap/LifeInventory.lean)
   checks equality of the complete definition and incarnation key sets
   at each endpoint and proves the replay result equals the entire
   closing token table. [LifeCodec](SoraSwap/LifeCodec.lean) checks the
   UUIDv4 framing and the token's length, marker and nonzero payload.
3. [LifeRegistration](C10LifeRegistration.lean) starts with a new table
   entry and recovers the unique registration, its signed call, caller
   grant, actual writer and stored owner. [LifeReader](C10LifeReader.lean)
   uses this history for [owner statements](PRIVACY.md#owner-only-native-statements).
   This lane excludes retirement and replacement. Uniqueness concerns
   the creating operation for a given physical key in this cut.

The [Rust comparison](../scripts/keyed_lifecycle.rs) exposes
`Receipt::contract_lifecycle`. Supply verified pages of
`world.asset_definitions` and `world.axt_asset_incarnations` at the same
two roots, the execution header hash, all seed captures and all ordered
steps required by `contract_grants`. The reader checks the two key sets,
derives tokens and replays typed definition records. Registration starts
with zero supply and `Mintable::Once`. The created event may carry an
alias. The stored definition clears that field. The reader checks
pre-apply bytes, mintability, supply changes and complete closing records.
Unsupported consumers, unmodeled definition writes or missing evidence
can prevent acceptance. Verify alias indices, balances, event proofs,
historical permissions and capture provenance independently. Keep record
originals and intermediate inventories private.

The [Lean example](SoraSwap/LifeSamples.lean) uses the synthetic native
registration at ordinal 258 after 258 pending positions. It checks the
registration, seven-unit mint, two-unit self-transfer and two-unit
burn against the lifecycle, arithmetic and ordinary authorization
checks. [Negative cases](SoraSwap/LifeChecks.lean) cover substituted
clocks and identifiers, missing tokens, reordered effects and duplicate
registration. The Rust tests construct a matching registration and
same-call mint. The examples use synthetic projections and supply no
live signature, complete native history or finality certificate.

### Private reader export

[Receipt::export_review](../scripts/keyed_export.rs) builds a private
message for the verifier. It runs the native delivery, quantity, grant
and lifecycle checks, verifies the events and checks the opening and
closing asset pages. It returns no partial message on failure. The
caller supplies a byte limit and separately bounds the work of
collecting, encoding and authenticating native inputs.

The domain is the ASCII string `soraswap:certified-asset-review:v1`
followed by a zero byte. Every byte string and list has a shortest
unsigned LEB128 length. Lengths count bytes or elements respectively.
Natural numbers use the same encoding. Booleans and option tags use
one byte, zero or one. The [field order](SoraSwap/ExportFields.lean)
and [effect layout](SoraSwap/ExportEffects.lean) preserve the following
groups in sequence.

| Group | Contents in order |
| --- | --- |
| Cut | Network, height, certified header, schema, Global flag, parent and result roots |
| Deliveries | Both counts, then rows of input index, signed payload, signature and typed output index |
| Events | Original adaptive event bytes in execution order |
| Images | Opening balances and definitions, closing balances and definitions, opening and closing incarnations. Each cell retains its key and value |
| D7 archive | Entry index, identity, lane, dataspace and optional statement. Each statement keeps its index, slot, roots, digest and ordered effects |
| Clock | Execution header and ordered per-transaction identities and seeds, including pending transitions |
| Authority | Ordered transactions, host effects and paths. Each frame carries address, subject, caller, code, revision, entrypoint and optional permission |

[ExportRecord](SoraSwap/ExportRecord.lean) proves round trips, uniqueness,
exact input consumption and separation from the modeled transaction and
request signatures and wallet challenges. [ExportGate](SoraSwap/ExportGate.lean)
checks the message budget, public key, detached Ed25519 signature, full
expected cut, counts, order and lifecycle identities. Select the expected
cut and a dedicated public key independently. The detached signature
covers the entire message. Signing and key custody remain external.

[ExportProof](SoraSwap/ExportProof.lean) reconstructs the evidence and
checks binding on the finite event frames. The six State range witness
lists travel separately. The proof requires authenticated ordered worlds
and trusted witnesses. The review checks pages against those roots and
compares the exported cells. It also requires an authentic reader
delivery, faithful historical observations and the native execution
history for the same cut. Verifying a signature alone cannot establish
those facts.

[ExportPath](C10ExportPath.lean) checks every position and caller against
the native invocation. [ExportWriter](C10ExportWriter.lean) connects
those paths to [all four principal operations](ASSET_COVERAGE.md#exported-operations).
[ExportServer](C10ExportServer.lean) uses only the installed evidence,
clock and native directory for the [owner statement](PRIVACY.md#private-export-replies).
Keep these messages and signatures inside the trusted service.

The [public fixture](SoraSwap/ExportSample.lean) reproduces the 2,150
bytes emitted by the synthetic Rust projection. Lean checks the exact
bytes and signature. [Negative cases](SoraSwap/ExportChecks.lean) include
a one-bit permission change, a substituted root, a short budget and
noncanonical encodings. Node independently verifies the signature in
[the reader tests](../tests/test_keyed_rows.py). The fixture contains
dummy payloads and cells. It demonstrates interoperability only. The
Rust implementation and its correspondence for arbitrary inputs still
require independent assurance. No live receipt or production signing
key is used.

### Native writer correspondence

The [reader check](../scripts/check_keyed_rows.py) pins the complete
Rust writer source. The [extractor](../scripts/check_emission.py)
reads the ordered field writes and the reviewed loop and variant forms
from that source. It compares the resulting [Lean program](SoraSwap/EmissionProgram.lean)
byte for byte with the file used by the proofs. This check runs without
a fixture argument. To inspect the translation from the repository root,
run `python3 -B scripts/check_emission.py | diff - formal/SoraSwap/EmissionProgram.lean`.

[EmissionInput](SoraSwap/EmissionInput.lean) describes the projected
fields at the writer boundary. [EmissionOps](SoraSwap/EmissionOps.lean)
distinguishes 32-bit indices, 64-bit integers, size fields and unsupported
alternatives. [EmissionBuffer](SoraSwap/EmissionBuffer.lean) models the
masked and shifted bytes, checked length additions, output budget and
reservation decisions. Each completed prefix has exactly its intended
bytes. Failure identifies the first refused append in a well-formed
program. A failed write returns no message.

[EmissionPages](SoraSwap/EmissionPages.lean) proves the checked sum
of the page counts and keeps the original order across page boundaries.
[EmissionEffects](SoraSwap/EmissionEffects.lean) checks the individual
balance legs and supply changes. [EmissionPaths](SoraSwap/EmissionPaths.lean)
checks the seed and grant variants, including rejection of unsupported
consumers and runtime lifecycle permissions.
[EmissionLayout](SoraSwap/EmissionLayout.lean) reassembles the whole
record using the independent decoder's format.

For all projected inputs, [EmissionWriter](SoraSwap/EmissionWriter.lean)
proves that a successful write decodes to the intended record and fits
the output budget. With representable fields, supported variants,
aligned counts, a 64-bit budget and successful reservations within
budget, the exact encoded size determines whether the writer succeeds.
[EmissionIdentity](SoraSwap/EmissionIdentity.lean) proves that equal
successful outputs determine all retained fields and the six ordered
cell lists. Repagination alone cannot change the bytes or the sequence
of requested writes.

[EmissionRecovery](SoraSwap/EmissionRecovery.lean) checks the converse
at admission. The reader reconstructs one page per image, pairs each
call with its grant paths, restores the 32-byte trace identities and
requires exact re-encoding. The check succeeds exactly when some modeled
writer could have emitted those bytes. For example, an unsigned integer
larger than a native slot can fit the generic codec. The [reader](SoraSwap/ExportGate.lean)
now rejects such a slot even with a valid signature. [EmissionExample](SoraSwap/EmissionExample.lean)
proves the two-page synthetic message fits an exact 2,150-byte budget
and fails one byte below it.

The [source theorem](SoraSwap/EmissionSource.lean) links a recorded
writer invocation to the issued document. [EmissionReader](C10EmissionReader.lean)
uses that invocation to recover the [native operations](ASSET_COVERAGE.md#exported-operations)
and [wallet disclosure](PRIVACY.md#private-export-replies).
A possible encoding proves no issuance, authenticity or freshness by
itself. The caller authenticates deliveries, page proofs, historical
execution and key custody separately.

The proof targets the 64-bit writer model. It assumes the projection
of native fields, adaptive byte encodings, reviewed Rust control flow,
primitive operations and source translation are faithful. The reserve
predicate takes requested sizes as inputs. The existence of a successful
modeled reservation gives no allocator or platform capacity guarantee.
The proof excludes resource costs outside the writer and equivalence
of arbitrary compiled Rust or deployed machine code. The message omits
page proof material, page bounds and other native metadata outside
the emitted fields.

### Complete receipt selection

The [native adapter](../scripts/keyed_state_receipt.rs) supports both
ordered selection and full coverage. [ReceiptOrder](SoraSwap/ReceiptOrder.lean)
proves that an ordered selection succeeds exactly when lengths agree,
each transaction passes verification, payloads are distinct and the
returned Network indices strictly increase within the 32-bit range.
This allows gaps. An empty selection gives no evidence of an empty
block.

[ReceiptSelection](SoraSwap/ReceiptSelection.lean) checks the global
scope, height, block header, network and selected schema against the
independent pin. For each transaction the model requires a successful
inclusion check, an external entry, the bound authority witness,
equality of canonical payload and primary signature, and a Network
index. The full check compares the two commitment counts and every
typed output proof position to the corresponding Network position.
Its success is equivalent to exact coverage in order. A governance
row that shifts the output position cannot pass this profile.
Both commitment counts must be zero for an empty complete selection.

[ReceiptSource](SoraSwap/ReceiptSource.lean) additionally checks the
two State roots, the D7 call count and the ordered execution call
hashes, including calls with no monetary effects. All call identities
must be distinct. The proof derives the transaction counts, successful
deliveries and ownership links needed by [EmissionSource](SoraSwap/EmissionSource.lean)
from the verified selection. [ReceiptWallet](C10ReceiptWallet.lean)
uses the resulting authenticated log to identify the exact committed
transaction behind each disclosed debit. Multiple debits may belong
to one transaction.

The [gate](SoraSwap/ExportGate.lean) independently rejects repeated
payloads and call counts too large for the D7 reader. These are
necessary conditions visible in the message. The full receipt
verification also needs private inputs absent from the export.
[Examples](SoraSwap/ReceiptChecks.lean) exercise an accepted pair,
gaps, shifted proof positions, mismatched pins, changed signatures,
unverified transactions, reordered D7 calls and duplicate payloads.
A repeated payload with a different signature fits the writer budget.
The gate rejects it for every reader policy and signature.

The [source check](../scripts/check_keyed_rows.py) pins the complete
adapter. Selection is a manual model. It assumes faithful native
projections, canonical adaptive encodings, correct verifier and
authority-witness results, and agreement of the observed execution
identities with the original calls. The backend still has to authenticate
the block, events, complete archive, grant observations and page
witnesses. The test verifier uses synthetic answers.

### Replaying the keyed checks

`make verify-lean-c10-compare` includes the Lean modules, native source
checks and mutation tests. To separately reproduce the synthetic Rust
comparisons in zsh, use a coherent Iroha debug build with exactly one
rlib for each listed dependency and the checkout's Rust toolchain.
These steps create a fresh local directory. They use no live rows,
transactions or signing secrets.

```zsh
(
  set -eu
  export SORASWAP_IROHA_ROOT="${SORASWAP_IROHA_ROOT:-$PWD/../iroha}"
  mkdir -p tmp
  work=$(mktemp -d "$PWD/tmp/keyed-check.XXXXXXXX")
  deps="$SORASWAP_IROHA_ROOT/target/debug/deps"
  compiler=$(cd "$SORASWAP_IROHA_ROOT" && rustup which rustc)
  flags=()
  for crate in hex iroha_crypto iroha_allocation iroha_data_model iroha_model_base iroha_primitives norito blake3; do
    libs=("$deps"/lib"$crate"-*.rlib)
    [[ ${#libs[@]} = 1 ]] || exit 2
    flags+=(--extern "$crate=$libs[1]")
  done
  "$compiler" --edition 2024 -D warnings -L "dependency=$deps" "${flags[@]}" \
    --test scripts/keyed_state_receipt.rs -o "$work/test"
  "$work/test"
  "$compiler" --edition 2024 -D warnings -L "dependency=$deps" "${flags[@]}" \
    scripts/keyed_asset_vectors.rs -o "$work/generate"
  "$work/generate" > "$work/vectors.txt"
  "$work/test" --test-threads=1 --nocapture --quiet > "$work/events.log"
  sed -E 's/^\.+//' "$work/events.log" | grep -E '^(time|transfer|scope)\.' > "$work/events.txt"
  "$work/test" --exact effects::tests::effect_vectors --nocapture | grep '^d7[.]' > "$work/effects.txt"
  "$work/test" --exact effects::tests::effect_vectors --nocapture | grep '^authority[.]subject=' > "$work/authority.txt"
  "$work/test" --exact purposes::tests::purpose_vectors --nocapture | grep '^purpose[.]' > "$work/purposes.txt"
  "$work/test" --exact grants::tests::grant_vectors --nocapture | grep '^grant[.]' > "$work/grants.txt"
  "$work/test" --exact export::tests::export_vector --nocapture | grep '^export[.]message=' > "$work/export.txt"
  python3 -B scripts/check_keyed_rows.py "$SORASWAP_IROHA_ROOT" \
    --vectors "$work/vectors.txt" --event-vectors "$work/events.txt" \
    --effect-vectors "$work/effects.txt" --authority-vector "$work/authority.txt" \
    --purpose-vectors "$work/purposes.txt" --grant-vectors "$work/grants.txt" \
    --export-vector "$work/export.txt"
  (cd formal && lake build SoraSwap.KeyedPosting SoraSwap.KeyedAssetChecks \
    SoraSwap.KeyedCoverage SoraSwap.EventLink SoraSwap.EventChecks \
    SoraSwap.QuantityOrigin SoraSwap.QuantityChecks \
    SoraSwap.PurposeExecution SoraSwap.PurposeChecks SoraSwap.PurposeRevocation \
    SoraSwap.GrantChecks SoraSwap.LifeChecks SoraSwap.ExportChecks SoraSwap.EmissionSource SoraSwap.ReceiptChecks)
)
```

The [world examples](SoraSwap/KeyedWorldChecks.lean) check the same two
synthetic roots as Rust. The [asset examples](SoraSwap/KeyedAssetChecks.lean)
check native quantity and definition bytes, invalid encodings, wallet
selection and transaction order. [Event vectors](SoraSwap/EventVectors.lean) cover five time-event tree
sizes, the transfer tree, direct and scoped envelopes and seven asset
event forms. [Quantity vectors](SoraSwap/QuantityVectors.lean) compare
81 native fields, including a self-transfer, a mint followed by a burn
and a separate registration hash. They also check the authority digest
against a synthetic contract subject. The [deployment vectors](SoraSwap/GrantVectors.lean) compare eight fields through the authority digest. The native ordering test uses a synthetic callback. No
example authenticates a live consensus certificate.

[Purpose vectors](SoraSwap/PurposeVectors.lean) compare 42 native fields
for direct, atomic, independent, mint and burn instructions.
[Combined examples](SoraSwap/PurposeChecks.lean) replace the synthetic
D7 placeholder contexts with the corresponding native test contexts
and also check rejection of a placeholder. This substitution is for
artificial fixtures only. [Reader tickets](SoraSwap/PurposeTickets.lean)
include a public Ed25519 signature over a synthetic 270-byte challenge
and reject a changed result root. The [interoperability test](../tests/test_keyed_rows.py)
rebuilds the challenge with Python and verifies both results using
Node.js. Run it separately with
`python3 -B -m unittest discover -s tests -p 'test_keyed_rows.py'`.

## Tickets for native events

[PrincipalPayment](C10PrincipalPayment.lean) adds a single-use debit
ticket to the signed cover retry. Its kernel proofs recover the closing
balance, the consumed ticket and the reserved native stamp. They also
show rejection when the balance and ticket are restored but the stamp
remains, when the ticket is missing, or when its amount is one unit
short. A separate executable regression exercises the combined
[settlement checker](PRINCIPAL_LIMITS.md) with synthetic credentials,
destination fields and codecs. The `certified` theorem assumes that
this checker returns success. It specializes the general proof to the
generated table and the two attempted calls.

[PrincipalRelease](C10PrincipalRelease.lean) combines the serial
release with the same ticket accounting and request privacy checks.
[PrincipalEvent](C10PrincipalEvent.lean) proves the connection at
each native principal event and each submitted operation, under the
consecutive trace assumption. It also connects protected request
fields to the screened response across pages. The
[denied attempt](C10PrincipalDenial.lean) exercises the release with
no committed payment. See [scope and assumptions](PRINCIPAL_LIMITS.md#native-events-and-responses).

[ProfileEvent](C10ProfileEvent.lean) adds an optional server registry
to this offline audit. The check requires the selected signing key
and optional private Basic input to match the environment. Every
registered login pair must pass the [login rules](SoraSwap/ProfileLogin.lean).
[ProfileOutputs](C10ProfileOutputs.lean) screens the aggregate request
fields, seven observable output streams and each stream appended to the
requests for all profiles and the principal's protected data.
`applyReview` preserves the input checkpoint and withholds the reply
on rejection. `collision` proves this for a nonempty registered password
in any checked concatenation. The same refusal follows for a covered
confidential string or signing key in a supported reading, including
a raw seed split across a boundary. The `privateKey` theorem also
covers a key used during the interval or listed as idle when the
private Basic input would disclose it. These refusal proofs use the
review decisions directly, without assuming consecutive native events
or correct source mapping. An approved empty reply still yields
`some []`. This result concerns the offline review and cannot reverse
posted payments. `atOperation` and `atEvent` keep the
same principal receipt and identify an earlier browser send of the
exact captured body. The registry, event classification and complete
capture remain inputs. See the [server profile proof](PRIVACY.md#server-profiles).

[ProfileFixture](C10ProfileFixture.lean) runs the signed cover retry
with an idle key and a read-only login. Removing the active binding,
using the reduced ticket or reusing the final checkpoint fails.
The kernel proof `blocked` shows that an unrelated profile with the
password `contracts` blocks the literal URL path `/v1/contracts/call`.
The positive `paid` theorem assumes the executable check succeeds.
The separate `denied` theorem preserves the checkpoint for an untagged
failed attempt with an empty registry. The `repeated` and `split` proofs
show how the single byte `A` can form the protected password `AA` in
a repeated output order or across the request and reply.

[ProfilePair](C10ProfilePair.lean) adds a second browser send to the
synthetic cover retry. The two environments share a signing key and
use distinct Basic pairs. The kernel verifies the native checkpoint,
one consumed ticket and source replay. It also proves that the login
bytes and headers select the expected pair for each send, that any
different valid local pair fails and that every single-pair policy
rejects this history. The executable check
accepts the matching pairs. Its positive `paid` theorem assumes that
check succeeds. This example concerns `ProfileSettlement` with synthetic
environment names and does not contact a network.

## Committed transaction membership

A payment receipt and an entry in a block answer different questions.
For example, consider a signed call that fails on its second transfer.
The principal ledger rolls both transfers back. Whether that transaction
can appear in a later block depends on inclusion.

| Evidence for this attempt | Principal receipt | Record the transaction ID |
| --- | --- | --- |
| Failed or empty call outside the block | None | No |
| Included failure or empty call | None | Yes |
| Included nonempty successful call | One per batch | Yes |
| Claimed successful posting outside the block | Refuse the evidence | No update |

### Identity and order

[CarrierIdentity](SoraSwap/CarrierIdentity.lean) recovers the payload
from a verified request body. The signing message covers the bare payload.
The external transaction ID covers the four zero tag bytes followed by
the compact length and payload. Changing the HTTP signature or the
delivery metadata while keeping the payload fixed leaves the ID unchanged.
The proof needs no assumption that distinct messages have distinct hashes.
The submitted transaction and entrypoint references in a checked browser
response agree with this ID under the payload linkage hypotheses.
Acknowledging an exact envelope already held in the queue or the block
history provides no evidence of another principal payment.

[CarrierCalls](SoraSwap/CarrierCalls.lean) computes every invocation's
opening balance state, result and earlier events. A private list marks
each invocation as absent or supplies its exact browser capture.
[CarrierAttempts](C10CarrierAttempts.lean) requires an earlier matching
send, public verification and agreement on the concrete signing digest
for every included call. Its ordered payloads and results must match
the tracked entries in an independently supplied ordinary block.
[Other entries](SoraSwap/CarrierSources.lean) occupy real positions
and count toward duplicate checks. They must be supplied with their
authentic IDs. The checker cannot discover a missing or mislabeled source.

[CarrierGate](C10CarrierGate.lean) requires all paid payloads in receipt
order and checks the serial payment and disclosure policy for the same
pages. Given consecutive linked native evidence, the proofs
[atOperation and atEvent](C10CarrierOperation.lean) connect each principal
operation in either direction to a verified receipt, an unused payment
reservation and a unique external source slot. Several operations can
share one slot. [CarrierRejection](C10CarrierRejection.lean) connects an
included ledger failure to its first rejected operation, rollback and
retained ID. No payment receipt in that block can have the same ID.
This classification concerns principal operations. Fees and unrelated
effects are outside that ledger.

### Later blocks and competing checkpoints

[CarrierIndex](SoraSwap/CarrierIndex.lean) models the strict earlier-height
test for signed transactions and uniqueness within the candidate. A
stored height equal to the candidate height does not satisfy the strict
test. Publication here is restricted to a direct child of the retained
tip. With positive stored heights bounded by that tip, every accepted
ID is new. [CarrierHistory](SoraSwap/CarrierHistory.lean) proves that
the first height is preserved through an arbitrary suffix of accepted
blocks. [CarrierSequence](C10CarrierSequence.lean) composes the balance
and receipt journals over the same sequence. Even a block with zero
payments advances the tip.

[CarrierRace](C10CarrierRace.lean) models an atomic comparison and write
of the complete checkpoint. The worker snapshot must be an ancestor on
one history. Equal tips along that history imply equal states. After
one writer advances the tip, any result prepared at the old tip is
discarded without releasing bytes. Every modeled schedule of successful,
refused, stale and interrupted installations has a serial history with
the same final state. A lost acknowledgment after installation cannot
enable another charge for a recorded ID. The [disclosure proof](PRIVACY.md#private-block-evidence)
identifies what a successful installation can return.
[CarrierArchive](C10CarrierArchive.lean) additionally checks the
[combined disclosure across blocks](PRIVACY.md#checking-several-blocks-before-release)
when the caller withholds all intermediate results.

These are conditional offline proofs. They assume authentic and complete
ordered evidence, a current starting checkpoint, atomic durable publication
and no height wrap or rollback. They do not establish consensus, chain
selection, same-height replacement, sealed reveal aliases, ballot inputs,
the native store's atomicity or the correctness of every Rust execution.
The model does not install a worker or change live validation.
[The source comparison](../scripts/check_carrier_admission.py) detects
changes in reviewed Rust definitions for ordinary external identity,
queue and retry handling, candidate checks, execution order, staging
and publication. Source matching alone cannot prove refinement.

### Comparing the transaction IDs

[The examples](C10CarrierExamples.lean) use the synthetic signed cover
call. They compare a committed rejection with an omitted attempt followed
by payment. [The combined fixture](C10CarrierFixture.lean) tests two
omitted attempts, a stale worker, lost output and recorded key exposure.

The [comparison](../scripts/compare_carrier_ids.py) runs three checked
examples and two unsigned inputs per writer through Lean. It constructs
the arguments, fee, metadata, payload, signing digest and external ID.
The [boundary profile](SoraSwap/CarrierSamples.lean) also allows exactly
the two 63-character labels in the largest token sale fixture. The optional
[Rust oracle](../scripts/carrier_id_oracle.rs) parses both qualified domain
examples, decodes and rebuilds each payload and checks the two hashes.
All examples use synthetic inputs and images. These comparisons do not
exercise live signing, admission or the economic outcome of those calls.

From the repository root, use the Iroha checkout and a single matching
build of the debug libraries. Set `deps` to its `debug/deps` directory
and `model`, `base` and `norito` to the full rlib paths from that build.

```bash
(cd formal && lake build SoraSwap.CarrierSamples)
python3 -B scripts/check_carrier_admission.py ../iroha
python3 -B scripts/compare_carrier_ids.py
mkdir -p tmp
work=$(mktemp -d "$PWD/tmp/carrier-ids.XXXXXXXX")
compiler=$(cd ../iroha && rustup which rustc)
"$compiler" --edition 2024 -Dwarnings -L "dependency=$deps" \
  --extern "iroha_data_model=$model" --extern "iroha_model_base=$base" \
  --extern "norito=$norito" scripts/carrier_id_oracle.rs -o "$work/oracle"
python3 -B scripts/compare_carrier_ids.py --oracle "$work/oracle"
```

## DLMM balances between transfers

[DlmmLegRelease.analyzed](C10DlmmLegRelease.lean) applies that
accounting to a nonempty [checked book history](#committed-dlmm-pool-accounting).
It links each native split to one batch, its receipt, the observed
state, the signed terms and the number of transfers already posted.
At a shared boundary [locate](SoraSwap/DlmmLegCut.lean) chooses the next
batch at offset zero. At the end it chooses the last completed batch.
Auxiliary events leave the principal index unchanged.

For each wallet outside the active forwarding role, [a paid call](SoraSwap/DlmmLegs.lean)
touches each coin at most once. [The principal balance](SoraSwap/DlmmLegBalances.lean)
is the opening amount until that transfer and the closing amount
afterwards. This gives the trader's signed cap throughout the call
and the applicable floor when the transfer has posted. For the vault,
[the backing proof](SoraSwap/DlmmLegBacking.lean) chooses the authenticated
book independently per coin. It covers opening funds, reserves, fee pots,
scaled accrued claims and claims rounded to any positive tick. This is
a per-coin accounting rule and requires no intermediate storage commit.

For [routed swaps](SoraSwap/DlmmForwarding.lean) the router needs no
opening principal to fund the route. Its principal balances exceed
the opening balances by the following amounts, including when the
signed minimum is lower than the actual fill.

| Most recent principal transfer | Input held | Output held |
|---|---:|---:|
| None | 0 | 0 |
| Trader to router | Signed input | 0 |
| Router to vault | 0 | 0 |
| Vault to router | 0 | Actual fill |
| Router to trader | 0 | 0 |

The additional Lean checker `DlmmLegRelease.release` returns the
same bytes only for a nonempty history passing [NativeCushion.check](C10NativeCushion.lean)
on both coins for both the vault and router. For a linked execution,
`physical` proves this extra balance condition equivalent to having
at least the principal amount at every native prefix. The check compares
cumulative auxiliary debits and credits separately for each key.
`secured` combines that lower bound with the book, outstanding router
amounts and [output checks](PRIVACY.md#privacy-between-dlmm-transfers).
Exact equality on the wider scope requires agreement at the chosen prefix.
The four wallet checks leave supply to the separate burn equation.

[The native example](C10DlmmLegExamples.lean) replays 1.25 base for
2 quote through all five stages. Moving a unit out of the router after
the first transfer and then refunding it passes the closing comparison
and fails the prefix test. Receiving the unit before returning it
passes the prefix test. [Other examples](SoraSwap/DlmmLegExamples.lean)
include a seed, swap and withdrawal with a rejected attempt.

These results depend on the writer and committed book assumptions.
The extra checker runs on supplied evidence. The examples exercise
the ledger and book components separately. They do not supply a live
signed history or establish deployment enforcement.

## Committed vault payments

[VaultReleaseCheck.captured](C10VaultRelease.lean) combines the native
writer and funding proofs with a chronological [vault replay](C10VaultHistory.lean)
and [output policy](PRIVACY.md#writer-channels-and-vault-records).
Use `receipt` for a response with public ledger amounts. Keys, passwords
and configured private text are checked on every selected output. Signed
arguments, metadata and vault proof records are screened in the response.
`indexed` applies to any list of outputs satisfying those extra checks,
including the response alone.

The separate `release` check requires signed quantities to stay hidden
even in the ledger frames. `WriterChannels.frameAmount` proves that
each mint or burn frame carries its canonical quantity. For histories
containing a deposit or redemption request, `unavailable` proves that
this stricter check always refuses. The accounting and instruction
results below follow from an audited replay independent of this check.

The input is a linked history of VaultManager payments, an initially
valid directory sharing its ledger and one evidence frame per call.
The checker rejects unequal list lengths. It reads the row's policy,
requires the vault image owner and a matching entrypoint, reauthorizes
the call and checks the exact ordered postings. Each frame opens the
previous commitment and the next one. The latter becomes the starting
commitment for the following payment.

| Approved action | Verified effect |
|---|---|
| Deposit | Transfer underlying into custody and then issue the same number of shares to the caller. Assets and shares increase together. |
| Request redemption | Burn the caller's shares, reduce active assets and shares equally, increase pending assets and append the new owner, vault, amount and due slot under an unused global request ID. |
| Claim | Resolve the vault through the saved request, check the owner and deadline, retire that pending amount and pay the recorded quantity. The request stays paid and its index stays occupied. |

[VaultAmounts](SoraSwap/VaultAmounts.lean) gives the balance, supply,
precision and backing equations and identifies the balances that cannot
change. Custody can itself hold shares received by transfer. A claim
payable to custody retires the obligation with unchanged balances.
The single-vault `outside` lemma gives a distinct recipient and stable
surplus if custody holds no shares and has no outstanding request.
[VaultBatch](SoraSwap/VaultBatch.lean) checks the restrictions on shared
assets and custody needed to preserve backing in the other vaults.
These restrictions can exclude configurations accepted by the contract.

[VaultReleaseCheck.occurrence](C10VaultRelease.lean) locates each leg
by summing the lengths of earlier payment lists and adding its local
offset. It gives the corresponding selected native event, its effect
on the ledger and its native explanation even for identical postings.
`VaultHistory.finality` excludes another payment or a fresh request
under the paid ID in the remaining history. [The single-step proof](SoraSwap/CodeC10VaultAudit.lean)
also preserves paid status across modeled future directory transitions.

`VaultHistory.provenance` traces each payout to an unpaid opening
request or to a unique earlier share burn. Both have the same vault,
beneficiary, amount and due slot as the paid record. If the request ID
was vacant at the start, `fundedClaim` gives the earlier burn, its
signed request name and its exact batch position. `redemptionOrder`
proves that burn precedes the payout in the native posting list and
gives both ledger effects. `depositOrder` proves that the deposit
transfer and share issue occupy consecutive native positions.

`WriterChannels.traced` aligns a linked batch with the recorded C10
asset events in its row. Each local posting has a unique source card
at its writer and ordinal, and each recorded event has a posting at
that index. The interpreted frame agrees with the operation under the
row's resolver. This part applies across the 87 writers, including calls
through helper functions.

For an audited vault row, `VaultHistory.physical` identifies the same
ticket and vault image in that evidence. `VaultHistory.scheduled` proves
the entire list of C10 asset services in order. Word indices refer to
the current reviewed image and exclude unrelated host instructions.

| Call | C10 word index and service |
|---|---|
| `deposit` | 943 transfer, 959 mint |
| `request_redeem` | 2383 burn |
| `claim_redeem` | 390 transfer |

For any vault and any prefix of the history, `prefixBudget` proves the
following two accounting identities. Each sum uses only receipts from
that vault. Every prefix ends with enough custody to cover active assets
and pending requests.

* Closing share supply plus burns equals opening supply plus deposits.
* Closing pending assets plus settled claims equals opening pending
  assets plus burns.

[The storage checker](SoraSwap/CodeC10VaultBook.lean) reads the declared
vaults, share reverse mappings, underlying counts, accounting totals,
delay settings, all declared request names including absent and paid
rows, the counter and the index through the next vacant slot. It checks
typed paths, order, distinctness and point proofs at each endpoint.
[The executable example](C10VaultExamples.lean) uses two vaults with
a shared underlying, four stores and 122 point openings. Its rejection
cases include valid openings for stores with incorrect business data.

This result assumes a complete finite registry, faithful names, codecs,
block heights and stores, the ordinary ledger model, the point proof size
bound and absence of a commitment conflict at the checked paths. The
replay covers consecutive payment calls with no unmodeled updates between
them. It does not independently authenticate the heights, connect those
stores to consensus or prove live balances. The [compiled vault model](CODE_VAULT.md)
uses a separate image. Its instruction offsets are specific to that image.
The general C10 implementation assumptions below still apply.

## DLMM payment histories

The generated `dlmmWriters` theorem checks that the signed DLMM writer set
consists of five liquidity operations and six swaps. The inventory proof
`DlmmRules.writers` checks the actual list, distinctness and routing.
`DlmmPayment.bill` runs the posted operation, finds the same approval and
recomputes the actor, terms and result. Acceptance from a ready opening
state gives a unique notice for this call and the exact ordered transfers.

| Operation | Quantity checked against the public return |
|---|---|
| Add liquidity, seed a bin or fund the launchpad position | Increase in the bin's total shares, equal to the shares minted. A signed share minimum applies where provided. The launchpad's `min_out` is the quote deposit. |
| Remove liquidity or collect fees | Sum of both asset credits at the common numeric scale. Each leg, tick and recipient is checked separately. The sum has no exchange-rate interpretation. |
| Generic exact-input pool swap | Credit of the output asset, including when only part of the input fills. |
| Two directional pool swaps and three router swaps | Credit of the output asset with full input consumption. |

`DlmmExecutionBounds.bounds` splits the used input into net deposits and
fees over 1 to 64 filled bins. Each bin rounds its fee up at the configured
rate in millionths. For `k` fills, the total exceeds a single rounded fee
by at most `k - 1` units at scale 28. The price bounds use the direction,
net deposits, executed bin prices and tick rounding. The bounds relative
to the start price require an enabled impact cap.

[PoolFeeHistory](C10FeeHistory.lean) connects the [signed fee history](README.md#exact-division-in-dlmm)
to the compiled pool certificate. The `arithmetic` theorem instantiates
the fill and net helpers with the rate reached after any projected history.
The `settlement` theorem requires the venue's live fee to agree with that
history. It links the two successful transfer legs to the same cursor,
fee records and inventory update. On the touched bins the input fee pots
grow by the sum of the ceiling charges, the output pots are unchanged and
the change in LP claims accounts for the rounding residual. Untouched
bins keep their entire inventory. The `potBound` theorem bounds the increase
by a single charge at the **initial** rate plus 63 units at scale 28.
A swap with a positive debit grows these pots by zero exactly when the
current rate is zero.

These theorems assume the recorded configuration history, venue, fee
inventory and transfer results are authentic. They use the reviewed C10
interpreters and the atomic settlement premise. They do not reconstruct
governor actions from bytecode or establish that a supplied pool history
matches a live chain.

`DlmmExposure.range` carries the entire intermediate state between calls.
For any contiguous range and either pool asset, a non-vault wallet's
gross debit is bounded by its signed caps plus routed pass-through amounts.
Credits cover its signed floors plus the same pass-through amounts.
`DlmmExposure.other` gives zero gross movement of unrelated assets.
The closing ledger is backed, supply is unchanged and vault balances
cover bin assets and fee obligations. Immediately repeating a fee claim
for the same position cannot produce another paid batch. A collection
that posts no transfers can still return zero in the standalone model.

The generated `dlmmPayments` theorem applies to a `NativeC10WriterHistory.Linked`
history, a `LiquidityPosted.Ready` opening and a successful
`NativeC10DlmmReceipt.release`. Each nonempty posted batch has its own
row and public return source. Replay compares the owner, qualified
entrypoint and decoded quantity to the recomputed notice, then advances
the pool state. A mismatch or missing or surplus reply fails the scan.
`Settlement.each` links each accepted result to its signed ticket,
native receipt and payment. The final ledger agrees with the native
history. See [position screening](PRIVACY.md#dlmm-position-identifiers)
for the additional output check.

This theorem assumes one configured manager, accurate account and asset
resolution, a reachable opening state and faithful captures, including
the public return-memory labels. It covers histories composed of these
paid operations with no intervening unmodeled changes. It does not
authenticate a chain state root, derive every position and bin from
native storage, prove success for every possible input or verify live
deployment. Permissions, governance and zero-transfer calls require
separate evidence.

`DlmmPaymentExamples` and `DlmmVerifyExamples` exercise a signed seed,
swap and withdrawal. The wallet ends where it started, with 1.25 base
and 6 quote debited and credited separately. Changing the owner,
entrypoint, swap quantity or withdrawal total invalidates the scan.

## Committed DLMM positions

`DlmmStorage.release` in `C10DlmmStorage.lean` is an additional Lean
verifier for a linked payment history. Supply the initial state root
and one frame per row. A frame carries the next root and either a pair
of point proofs or no pair. The closing root of one row is the opening
root for the next. Each paid add, seed, launchpad seed, removal or
collection requires both proofs. Swaps require an empty proof slot.
They carry the next supplied root forward without establishing that
unopened positions stayed unchanged.

1. `CodeC10DlmmSlot.load` derives the typed `Positions` path from the
   configured pool address and the name parsed from the signed edit.
   Launchpad seeding selects the reserved name. A bad path, invalid
   proof or malformed present value fails verification. An authenticated
   missing key is a distinct successful result.
2. `DlmmPosition.check` compares the seven typed fields to the two
   reverse-indexed slots. It resolves the account, checks the bin and
   identical share counts, and compares fee debts and credits in their
   original order at scale 28. Owner spellings are unique when the
   resolver is canonical. The fee proof relates the amount calculation
   to the ledger payout on a reachable book, including sub-tick credits.
3. `CodeC10DlmmHolding.tied` proves that an absent opening corresponds
   to a newly staged slot for a creating action. An existing opening
   agrees with the selected position. The closing record must exist,
   including when all shares were removed. Both paths agree and both
   resolved owners, when present, agree with the actor.
4. `DlmmStorage.secured` combines that history with the funding,
   settlement and [output checks](PRIVACY.md#dlmm-position-identifiers).
   Apply `DlmmStorage.indexed` to its settlement, `readAll` equality
   and storage history. Each index then identifies the signed receipt,
   native observation, policy, posted batch, payment and position
   evidence under the corresponding row codec. The reconstructed call
   matches the posted name, tag and operations. Its other metadata is
   outside this comparison.

The caller must supply the correct pool deployment, resolver and
ordered commitments for this execution. The soundness proof assumes
the store size bound and absence of commitment conflicts at each opened
path. It authenticates the selected records relative to those roots.
It does not establish consensus, authenticate untouched positions or
all bin and configuration fields, prove the complete storage delta, or
link the supplied roots to a running node. The reachable opening and
other payment assumptions still apply.

`CodeC10DlmmSlotChecks` uses synthetic stores. It checks an empty tree,
a different key and a seven-field position. It rejects an empty payload
and a debt encoded as a quantity even when the point proofs verify.
`DlmmPosition.lifecycle` distinguishes a retired zero-share record from
an unused slot.

## Committed DLMM pool accounting

Use [`DlmmBooks.release`](C10DlmmBooks.lean) to require pool evidence
alongside the position, payment and publication checks. Supply the four
stored names for the two assets, vault and launchpad executor, plus one
`CodeC10DlmmSequence.Bundle` per row. Each bundle contains two lists of
pool proofs (`prior`, `after`) and two lists of position proofs
(`earlier`, `later`). Swaps also require all four lists. The roots
come from the same frames as the signed edits.

1. Derive the ordered paths with `CodeC10Cells.paths` on
   `CodeC10DlmmBook.claims`. Provide one opening per distinct path in
   first-use order. A fee pot and its growth share one record. A missing
   proof fails even for a zero balance. Only a proof of absence permits
   a default. A stored zero and a defaulted zero have the same amount.
2. `CodeC10DlmmLayout` checks the initialized pool, resolves the four
   names under each row's policy and matches the decimal scales to the
   two transfer ticks. It checks fee and trade limits, the bin step,
   cursor, count and first indexed bin when nonempty. It checks cached
   prices at every tracked key and the cursor, and both links at live
   bins and the cursor. Previous links use physical bin numbers.
3. `CodeC10DlmmBook.collateral` relates the seven quantities per
   tracked bin to the modeled ledger. On either side the vault balance
   equals its initial balance plus reserves and fee pots. It covers
   principal and the sum of all modeled positions' currently payable
   fees at any common positive tick. A retired bin can still owe fees.
4. Supply one position opening per `DlmmSlots.indices` entry, in market
   key order and then oldest slot first. Empty slots outside the book
   require no proof. A zero-share slot still requires its record.
   `CodeC10DlmmRoster.authenticated` checks both directions of the
   name mapping, distinct paths and the seven stored fields for every
   listed slot. The list covers both sides without duplicates.
   `entitlements` relates each decoded position to its claim and
   `accounted` proves the share sum per bin and the bounds on accrued
   and payable fees for the full list.
5. Apply `DlmmBooks.indexed` to the settlement, read equality and audit
   returned by `DlmmBooks.secured`. The resulting entry carries the
   receipt's policy, both storage checks, payment, position relation
   and swap effects. For a swap, `entry.swaps` identifies every fill's
   physical bin and checked price, net input, output, rounded fee and
   growth. For a signed edit, `CodeC10DlmmChanges.liquidity` ties both
   stored bin records to the selected position and its receipt.
   `DlmmEdit.Changes` gives the actor and vault movements, shares,
   credit, debt and sub-tick dust. `CodeC10DlmmChanges.preserved`
   proves equality of the two decoded projections for every untouched
   position, allowing two account spellings for the same owner.
6. The [output check](PRIVACY.md#dlmm-pool-openings) applies to the
   same bytes. `DlmmBooks.protectedUsers` gives signing key and user
   position identifier protection together for every paid prefix. Calling `CodeC10DlmmSequence.verify` alone skips the
   position and publication checks.

The proof assumes a reachable initial state, the configured market and
position mapping, accurate policy resolution, and faithful execution
captures. The caller must authenticate the ordered roots for the
intended pool and execution. For each opened store assume fewer than
2^64 entries and no commitment conflict for these proofs. The supplied
market determines the tracked keys. The result does not rule out
unlisted bins or extra records outside the modeled position directory.
Native vault balances follow from ledger replay and are not opened
independently. These proofs
do not establish a complete storage delta, governance correctness,
consensus or deployment on a live network.

[`C10DlmmBookExamples.lean`](C10DlmmBookExamples.lean) constructs four
synthetic stores for a seed, swap and withdrawal and runs both storage
checks. It also checks rejection of incorrect roots, incomplete and
out-of-order openings, a missing edit or retired position, stale or
duplicate swap positions, a scale mismatch and literal path disclosure. These executable examples use model-generated
records. `CodeC10CellsChecks` contains separate kernel proofs for
shared paths, absence, type errors, values and proof counts.

## Signed captures and private values

The [physical index](SoraSwap/CodeC10Physical.lean) lists transfers,
mints, burns, registrations and nested calls by image owner and word
address. The proof checks both directions of membership at every word,
uniqueness of each address, and the service counts. For a file with
nested calls it also supplies a permitted root with a static path to
some nested call in that file. An individual site can be unreachable.

For each committed journal position [the receipt](SoraSwap/CodeC10Receipt.lean)
identifies the approved writer and ordinal. The corresponding C10 site
is unique. The [capture theorem](SoraSwap/CodeC10Capture.lean) requires a
complete ordered list of successful direct events, checked call histories,
the writer and ordinal at each position, and a faithful interpretation
of the incoming operands and host reads. It derives the operation and
quantities from the reviewed history. Replaying the public arguments
with the opening ledger and the public resolution dictionaries reconstructs
the modeled final ledger. Backing is preserved from a backed opening state.

### Signing files and C10 events

The generated [custodySites](SoraSwap/CodeC10Custody.lean) theorem
uses the same `imageCoverage` certificate as the instruction and
disclosure checks. For each committed journal position in a reviewed
history, it ties the charged browser delivery and both signing logs to
a covered instruction and every ledger field listed by
`AssetOperands.fields` under the source reader. The host supplies a
faithful session for every browser send. With coherent profiles and a
successful shared-key review, [FirstCustody](SoraSwap/FirstCustody.lean)
also fixes the signing log at the unique first release.

`custodyEvents` takes an ordered, checked C10 capture. The instruction
on that receipt must be the card of the event at the same index.
Its service frame matches the ledger operation. If all three channel
checks pass, the charged key is protected in the ordered publication,
argument frames and the combined stream of each publication followed
by its frame. The [export proof](SoraSwap/CodeC10ExportPrivacy.lean) shows that even a
different accepted spelling of the same secret suffices to rule out a
complete matching CLI export. A copy in a raw or once-decoded stream
forces rejection. The result allows field and packet boundaries within
a copy. It does not exclude disclosure of fragments shorter than the
trimmed key, timing signals or unscanned channels.

The [reserve payment](C10CoverCustody.lean) exercises both generated
theorems. For the synthetic cover transaction it checks the journal,
the byte-level event and all three streams against the fixture's
credentials. The same seed is used by an independent CLI export fixture.
The proof excludes that file and its private DER from each stream.
The exercise uses model codecs, host replies and descriptor logs.
See [file assumptions](PRIVACY.md#key-files-throughout-staging-and-cleanup).

### Opening registers and public observations

[Earlier input evidence](SoraSwap/CodeC10Upstream.lean) can discharge
the opening-register condition of that theorem. The checked site chooses
the applicable case. For 21 writes the evidence supplies a tracked
activation and a meaning for its decoded dependencies. For the 15
helpers it supplies the earlier parameter table and intervening register
writes. For numeric machine words [the expression proof](SoraSwap/CodeC10Expressions.lean)
derives the two additional operands from a successful computation and
the host interpretation of the market lookup or quantity conversion.
The four router sites use a successful router receipt and its matching
pool response. The two issuance sites use a launchpad invocation with
the registration and mint on the same history. Matching a capture to
those executions and interpreting the context and storage remain host
obligations.

[The observation theorem](SoraSwap/CodeC10Privacy.lean) compares two
runs, even with different pointer representations. With canonical
identity spelling and the same public dictionaries, the interpreted
packets, with operation tags and field boundaries, are equal exactly
when both the ordered ledger operations
and their extra fields agree. These extras include transfer scope and
registration metadata and domain. Registration publishes the asset and
domain, then supplies the additional constants in the frame. Participants, amounts,
order and balance changes can be inferred. Different packets can produce
identical concatenated UTF-8 bytes. No confidentiality
claim is made for these values.

With a common interpretation of the zero scope, SALE label, fractional
specification and single-mint flag, [the disclosure proof](SoraSwap/CodeC10Exposure.lean)
reduces the extra information to the ordered registration domains. It
rebuilds every structured packet from the operations and those domains.
Conversely, equal packets imply equal operations and domains. The two
signed histories may have different signers, credentials, opening ledgers
and machine representations. Each must satisfy the review, capture and
name assumptions above. The theorem does not establish that changing a
secret always preserves the public operations or domains.

If the observer also sees the image owner and word address of each
write, [the location theorem](SoraSwap/CodeC10Locations.lean) identifies
the additional information exactly. At each journal position these
addresses recover the approved writer and its zero-based source write
ordinal, and the same source information determines the addresses.
Two checked histories give identical addressed packets exactly when
they agree on these origins, the ordered operations and registration
domains. This assumes the same reviewed catalog and interpreters. It
does not extend to observations of the branch trace or call stack.

The content check requires coverage of every used signing credential,
the selected idle profiles and explicitly protected strings. It scans
UTF-8 fields without separators in three streams. One contains just
the published arguments, one just the final frames, and one interleaves
both in event order. A value can span fields or events. A match may
depend on which stream is observed. A pass excludes the modeled
credential encodings and nonempty raw, JSON-escaped, URL-quoted and
base64 string forms in the raw and decoded streams. Running the Lean
target proves this conditional implication without reading any user
keys. It does not collect runtime traces, certify the environment or
cover host memory, pointer bytes, timing, other events or arbitrary
encodings.

[Joining two logs](SoraSwap/CodeC10Boundary.lean) requires more than two
passing scans. For the same coverage and credential inputs, Lean proves
an exact condition for each of the three combined streams. The total
length must fit the scanner limit and no protected raw sequence may span
the join. When an escape could be incomplete the decoder carries at most
11 raw bytes into the second half. The resulting suffix must be clean,
including matches across the already decoded prefix. If decoding
distributes over the join, only the size limit and the raw and decoded
boundary checks remain. Applying this result to signed captures also
requires a review of the combined history.

[The incremental check](SoraSwap/CodeC10Scan.lean) gives the same
decision as the complete check for any partition of each captured
channel, including empty fragments and splits inside encoded characters.
The [inventory](SoraSwap/CodeC10Needles.lean) enumerates the protected
byte strings. After each accepted fragment the scanner retains the byte
count, up to 11 undecoded bytes and two [suffixes](SoraSwap/CodeC10Window.lean).
Each suffix keeps at most the longest protected length minus one byte,
with a minimum of zero. The bound covers state between calls and excludes
the inventory, the current chunk and temporary allocations. The final
check decodes the pending bytes. A partial pass cannot authorize release.
The result requires complete credential coverage and the original bytes
in order. It does not establish secure erasure or change the runtime
scanner.

[The read-status proof](SoraSwap/CodeC10Readback.lean) rejects an
interrupted read even if it returned a clean prefix or zero bytes.
The generated `protectedReadback` theorem binds this decision to the
compiled bundle and a reviewed transaction history. If all reads
succeed, the bytes must reproduce the three intended channels. Under
that assumption, approval is equivalent to every read succeeding and
the complete history passing its credential and data checks. A failed
read on any channel prevents approval even when no correspondence
holds for that channel. Detecting silent truncation reported as a
successful read still requires an independent check of the expected bytes.

[The prefix proof](SoraSwap/CodeC10Prefixes.lean) strengthens this
offline approval for readers who may stop anywhere in the publication,
service frame or combined stream. Its cursor checks the current prefix
before processing each byte and checks the last prefix at end of input.
It bounds each of the two retained windows by the longest protected word
minus one byte, and the pending escape by 11 bytes. `guard` proves
agreement with the [curl prefix check](SoraSwap/CurlPrefixes.lean)
for any partition if all reads succeed. A failed read rejects the
capture. `protectedPrefixes` applies this test to a reviewed and
faithfully captured asset history. Each approved prefix has the signer
and enrolled text exclusions for literal bytes and one decode. Signer
spelling exclusions also hold for fragments of supported quoted values.
The [examples](../tests/test_c10_boundary.py) include a clean complete
stream with a prefix that must be refused. This is an offline predicate.
The curl helper enforces its own output check. No on-chain enforcement
or protection of unenrolled data follows from either check.

## Epoch auction and signed records

[The image check](SoraSwap/CodeEpochImage.lean) binds the 6,024-word
auction program, 13 public entries, 37 callable signatures, 50 state
fields, 75 literals and error table to the loaded image. Seven calls to
`move_asset_if_needed` share one transfer instruction at word 2895.
[The interpreter](SoraSwap/CodeEpochStep.lean) follows the decoded words.
[Replay](SoraSwap/CodeEpochReplay.lean) proves that changing unqueried
answers cannot change a completed symbolic run. An unanswered query
can prevent completion. A missing storage entry is a distinct response.

The modules in the table below follow submission, cancellation, settlement
and the helpers those methods call. [Closing the epoch](#closing-the-epoch)
covers `close_epoch` and its trigger. The settlement proofs take the
stored clearing values as given.

[The setup check](SoraSwap/CodeEpochPrepare.lean) traces each argument
vector. [The history check](SoraSwap/CodeEpochWindows.lean) rules out
branches, calls and saved return addresses entering the middle of the
setup. A call event records the destination and arguments. The caller
uses a symbolic result slot for a successful private return. The caller
trace alone does not prove the callee succeeded.

| Public method | Checked C10 paths |
| --- | --- |
| [Submission](SoraSwap/CodeEpochSubmit.lean) | Bid and ask, with a recycled or new slot. The authority funds the vault and becomes the stored owner. The deposited quantity matches the stored amount. A duplicate order aborts with error 23. |
| [Cancellation](SoraSwap/CodeEpochCancel.lean) | Both asset directions, the owner comparison, status update, release of the slot, and the refund using the amount helper's result. The wrong owner and inactive order abort with errors 25 and 26. |
| [Settlement](SoraSwap/CodeEpochSettle.lean) | Errors 8, 25 and 27 for an open epoch, wrong owner or settled order. Eighteen full-refund cases cover both sides, three sources of clearing data and three reasons for skipping a fill. |
| [First crossing order](SoraSwap/CodeEpochFill.lean) | Starting at the first scanned slot, the caller compares the fill before and after the order. The trace checks the cost guard, the stored results and both transfer calls. Insufficient order funds cause error 29. |

The three clearing data sources are the current scalar fields, a current
epoch with all four archived totals, and a prior epoch with all four
archived totals. A refund follows a nonpositive tick, zero matched volume
or a noncrossing order. [Sizing](SoraSwap/CodeEpochSizing.lean) checks
seven helper traces including every partial host response, the scale
default, pricing modes and error 35 for a missing definition. The
result identifies every publication in those frames and excludes
storage and payment events there.

[Crossing and capacity](SoraSwap/CodeEpochCapacity.lean) trace the side,
limit, amount and price tests. The scan and settlement both call
`crossing_side`, which returns the side of an order that accepts the
price and zero otherwise. The proof covers all 64 combinations of its
lookups and answers. The scan compares the word with the settled side
and settlement compares it with zero. In the numeric model both answers
agree with the crossing relation. In the [projected order history](SoraSwap/CodeEpochFields.lean),
successful submissions have unique identifiers and retain their owner,
side, amount and limit across slot reuse. Faithful reads of these rows
exclude the missing-limit default. [Order isolation](SoraSwap/CodeEpochBoundary.lean)
covers the 11 Name-keyed maps in the ABI. On the enumerated paths,
changing the lookup answers for a different symbolic order identifier
leaves the result and log unchanged. Shared inputs, including epoch totals
and slot indices, must still agree. This allows explicit publications of
identifiers and account data on the checked paths, including rejections.

Assuming correct quantity and account comparisons, [the helper](SoraSwap/CodeEpochMove.lean)
skips a zero amount. A positive self-transfer aborts with error 36.
Distinct accounts and a positive amount yield one packet in the order
source, destination, asset, quantity, default scope. The host sees the
accounts during the equality test even on the abort path. The positive
transfer path publishes the asset and amount as well. These are modeled
host observations. They are not a claim of public chain visibility.

[Accounting](SoraSwap/CodeEpochAccounting.lean) proves the balance equations,
funding bound, authorization, supply and policy preservation, and isolation
of unrelated balances. If a second refund fails, atomic commit rolls back
the first leg. [Posting](SoraSwap/CodeEpochPosting.lean) identifies the
helper inputs corresponding to an accepted signed journal row and proves
the helper on those inputs matches the row and its ledger step. The link
depends on the [signed order and archive](SoraSwap/CodeEpochSigned.lean)
and [browser release](SoraSwap/CodeEpochOrigins.lean) assumptions.
[The caller proof](SoraSwap/CodeEpochPrincipal.lean) decodes each
submission or cancellation transfer from the actual symbolic argument
vector. It fixes the asset and direction using the vault, authority and
[typed order reads](SoraSwap/CodeEpochOrder.lean). The amount comes from
the signed request or the active order scaled into ledger units.
[The receipt proof](SoraSwap/CodeEpochReceipt.lean) ties this single
operation to the same signed row, its earliest browser release and
ledger transition. For settlement it retains the selected helper and
the operation's position in the batch. The caller assumes that host
responses agree with the stated path and that typed storage represents
the signed application state.

For a [skipped signed settlement](SoraSwap/CodeEpochRefund.lean), the
checked archive, ledger steps and faithful host answers imply a zero
proceeds leg and a single full refund in the paid batch.

### Crossing orders

The [opening proof](SoraSwap/CodeEpochOpening.lean) follows the public
entrypoint to the first index test, including scale and lot calls,
selection of the side total, start index, zero offset and zero capacity.
[One pass](SoraSwap/CodeEpochScan.lean) checks nine cases, including the
default for the status lookup. The loop reloads each order by index. A
missing index, a different epoch or exhaustion takes the corruption path
with error 28. A cancelled order contributes nothing.
An already settled order contributes when it has the same side and
crosses the clearing tick.

[The bounded search](SoraSwap/CodeEpochPrefix.lean) uses separate
host replies for each pass. It decodes the offset and capacity carried
across a back edge. Success requires a first hit within slots 0 through
63. Only the visited rows need answers. [The archive proof](SoraSwap/CodeEpochIndex.lean)
identifies that prefix with the rows before the signed order, using
the paid IDs at the start of the transaction.

[Scan isolation](SoraSwap/CodeEpochScanIsolation.lean) identifies the
visited offsets even on rejection, including the exhaustion check at 64.
If a second set of replies agrees on the queries made at those offsets
and on capacity values only where requested, it yields the same symbolic
log, requests and result. A request returning zero still counts. For a
live order at index `j`, the archive theorem gives exactly offsets 0
through `j`, a single hit at `j` and the same payout proposal. This is
a statement about the modeled calls, without a gas or timing bound.

[Numeric evaluation](SoraSwap/CodeEpochNumericBridge.lean) interprets
the checked helper traces for scale units, tick price, lot, capacity,
filled prefixes, whole lots and quote conversion. Prices and proportions
use natural-number ratios with explicit upward or downward rounding.
An amount must align to the asset quantum before conversion to asset
ticks. This proof assumes representable exact host operations, stable
scales and the stored order amount. A crossing calculation has a positive
tick and positive side total. The archived clearing bounds imply the
order can fund its fill.

[The continuation](SoraSwap/CodeEpochAfter.lean) checks the seven private
call sites, subtractions, funding test, writes and transfer calls. The
[payout interpreter](SoraSwap/CodeEpochPayout.lean) reads the fourth
argument of each call. [The signed theorem](SoraSwap/CodeEpochReconcile.lean)
covers both crossing and skipped orders. Given the accepted settlement
and its ledger steps, it derives the exact ordered batch around a selected
journal row and the same closing ledger. It also retains the owner and
the prohibition on reusing the settled ID. Zero legs add no ledger row.

For each [signed journal row](SoraSwap/CodeEpochRows.lean), the generated
`epochReceipt` theorem uses a single receipt for the earliest authorizing
credential, source request, selected payment and settlement batch. The
batch must reproduce the ordered rows and their ledger result. The
credential and protected-text conclusions for captured files still
require the matching scan to pass.

The opening, iterations, private calls and continuation are checked as
separate symbolic frames. Their composition uses the archive, the
interpreted live slots and the expected answers at observed queries.
In particular a comparison reply must describe the same order, tick,
side and funding calculation. The proof does not simulate the whole VM
in one uninterrupted run or establish that a live node supplies those
replies. The separate output claim requires a passing scan with the
specified credentials, profiles, strings and chunks.

### Closing the epoch

[CodeEpochClose](SoraSwap/CodeEpochClose.lean) executes the decoded words of
`close_epoch` and `native_epoch_auction_close` on storage. This includes the
search of `advance_clearing`, which the compiler placed in the close, and
every private call: `totals_at_tick`, `close_current_epoch`,
`persist_current_epoch_state` and the scale, price, lot, capacity and
crossing helpers. [The interpreter](SoraSwap/CodeEpochExec.lean) evaluates
each branch from its operands and reads storage at that moment. It takes
no answers or paths from outside.

| Theorem | Statement |
| --- | --- |
| `call_eq`, generated as `epochClose` | One call has the result, storage writes and error code of `AuctionResume.Projection.invoke`, for any stored rows, grid, place of the search, status and height. |
| `call_fails` | The complete list of error codes: 7 inactive, 8 too early, 35 missing asset definition, 28 missing row. |
| `untouched` | A call writes only the seven `EpochSweep*` fields, the six fields of the closed epoch, its status and the five archived fields of this epoch. |
| `ends`, generated as `epochEnds` | After any run of due calls, by the trigger or by anyone, the next due call succeeds. It moves the search on or stores the optimum of the book. The 65th call closes the epoch at the latest. |
| `ends_quickly`, `idle` | With at most 32 rows this is the 33rd call. An epoch without active orders closes in its first due call. |
| `stands` | Storage which satisfies the assumptions exists for every order table. |

An execution which reaches a payment has no result, so a close moves no
assets. The trigger disables itself exactly when the epoch is closed at the
end of its call. A back edge of the row loop or the price loop keeps only
the values of the live words, and the saved registers must be intact. The
interpreter stops without a result if one symbol could stand for two
different stored values.

These statements assume storage which holds the configured auction and its
order rows as described by `Auction`. The proof does not derive that
storage from the compiled `configure_epoch`, `submit_order` and
`cancel_order`. They also assume exact representable arithmetic,
nonnegative stored integers, faithful storage and atomic calls. Gas, heap,
the authority check on the trigger and a live node are outside the proof.
[AUCTION_RESUME.md](AUCTION_RESUME.md) describes the source model and the
memory test.

## Launchpad liquidity executor

The [executor proof](CODE_SEED.md) checks every word of the 992-word
C10 image and both imports against the supplied DLMM pool. Word 501
is the transfer in the private helper, 677 calls the pool to seed
liquidity and 857 requests its execution account. These offsets count
words from the start of text. The checker reads the executor's callable
and storage tables, error labels and constants from the same file.

The [kernel proof](SoraSwap/CodeC10SeedTrace.lean) covers 35 symbolic
execution paths. [Journal replay](SoraSwap/CodeC10SeedRelease.lean) checks
direct funding, sale funding and inventory top-ups. Over an accepted
[window](SoraSwap/CodeC10SeedTotals.lean) the executor retains no net
asset balance change. Public snapshots disclose the exact base, quote
and share totals and closing slot. A failed authorization can still
reveal the compared accounts to the host.

`make verify-lean-c10` runs the executor tests on the fresh build.
The proofs require consistent opening state, representable values,
faithful host replies, permission enforcement, atomic settlement and
a runtime receiver matching the supplied pool. The sale plan and DLMM
calculation remain separate models.

## Remaining obligations

The C10 proof relies on faithful extraction of the Kotodama source plans,
the reviewed Iroha ABI and host semantics, and the model of call and
return behavior. [The Python reader](../scripts/c10_header.py) additionally
checks pointer digests. Full Norito admission, live receiver selection,
runtime allocation and actual deployment identity are separate.
The two Lean interpreters now agree on frame reads, returned bytes
and the reconstructed journal under the setup conditions. The
[additional memory check](#ordinary-memory-and-output) proves that
successful runs respect the modeled VM map, store order and output
cursor. Agreement with the actual runtime's memory, return, overflow
and host comparison behavior remains a separate obligation. The
checked paths do not exhaust every possible input, mixed storage
configuration or failure.

The [older comparison](BYTECODE.md) used a different instruction
encoding. The current compiler comparison covers every public function
under the assumptions above. The additional operand and private-call
checks in `make verify-lean-bytecode` still require migration to C10.
The local results do not authenticate a deployment or establish
native SCCP settlement, or a native XOR route, against the SoraSwap
bridge vault.
