<!-- SPDX-License-Identifier: Apache-2.0 -->
# What compiled asset and contract calls send

The local bytecode gate checks how every principal operation passes
its arguments to the host. It also checks the target and word sources of every
`CALL_CONTRACT` instruction. It answers three questions.

* Which methods have a static path to this particular call?
* Which child artifact, method and storage key does the caller specify?
* Which words at the start of setup can affect the outgoing frame?

Run `make verify-lean-bytecode` from the repository root for the real
images. The [generator](../scripts/check_code_targets.py) supplies witnesses
from the same source plans and local files as the [instruction proof](CODE_FLOW.md).
Lean checks the witnesses against the raw bytes. The ordinary
`make verify-lean` run builds the general theorems and exercises synthetic
files. Neither check requires a private signing key.

## Physical inventory

The generated `physicalSites` theorem uses
[CodePhysical](SoraSwap/CodePhysical.lean) to enumerate every word,
including unreachable instructions. Each reported contract and word
position is unique. The local build has **34 scoped transfers, four
mints, three burns, one registration and 14 cross-contract calls**.
Every physical cross-contract instruction must have a checked binding.
This count says nothing about how often a site runs.

| Caller | Receiver state key | Child artifact | Sites | Public callers | Caller and site pairs |
| --- | --- | --- | ---: | ---: | ---: |
| DLMM router | `PoolContract` | DLMM pool | 4 | 5 | 8 |
| Liquidity executor | `PoolContract` | DLMM pool | 2 | 2 | 2 |
| Sale factory | `SeedExecutorContract` | Liquidity executor | 3 | 5 | 7 |
| Hook manager | `HookManagerRouterContract` | DLMM router | 5 | 2 | 5 |
| **Total** | | | **14** | **14** | **22** |

## Direct asset instructions

The generated `assetCalls` theorem ties the 42 principal sites to
[CodePrincipal](SoraSwap/CodePrincipal.lean) and
[CodePublish](SoraSwap/CodePublish.lean). Every modeled invocation of a
principal operation, including one reached through nested calls, has
both the root permission and a terminal execution containing the whole
sequence that prepares the host arguments.

| Operation | Setup length | Words published in order | Final host arguments in order |
| --- | ---: | --- | --- |
| Scoped transfer | 15 | r10, r11, r12, r13, r14 | Source, destination, asset, quantity, scope |
| Mint or burn | 9 | r10, r11, r12 | Account, asset, quantity |
| Register | 13 | r9, r23 | Asset, `SALE`, 29, 1, domain |

The first host argument is always in r10. The input registers above
refer to their values **at the start of the indicated sequence**.
The [selection proof](CODE_ORIGINS.md) checks the preceding
instructions and relates all sites to the source argument table.
The [complete inventory](CODE_ORIGINS.md#what-supplies-the-operands)
specifies the earlier computations and their interpretation assumptions.
The [launchpad executor](CODE_SEED.md) binds both calls to the same
pool digest and receiver key. Word 685 selects the liquidity method
and word 867 selects the pool execution account.

The [cover proof](CODE_COVER.md) checks all five routes to transfer
word 2055. Both claim paths use the same stored amount and recipient.
The helper uses the configured settlement asset and scope zero.

The [farm proof](CODE_FARM.md) verifies all four routes to transfer
word 1656. Each uses the treasury and the selected asset from storage.
The claim rounds accrued rewards down to a transferable amount.

The [portfolio margin proof](CODE_MARGIN.md) verifies all three routes
at word 2182. The asset and vault come from the selected market.
Withdrawals and liquidations use the market stored on the account.

The [operator registry proof](CODE_OPERATOR.md) binds the selected
service's bond or fee asset and vault to each payment. A request
changes the unbond schedule without transferring assets.

The [referral proof](CODE_REFERRAL.md) checks that the single transfer
site debits the caller for accrual and the treasury for claims. No
binding or read path emits a payment.

The [intent router proof](CODE_INTENT.md) checks opening, cancellation
and filling through the common scoped transfer, including owner fills,
zero and full fees, and denial after earlier proposed payments.

The [conditional escrow proof](CODE_ESCROW.md) follows all five payment
routes to the scoped transfer. It checks the proposed writes on a
self-transfer abort and proves that no writes commit on failure.

The [local bridge proof](CODE_BRIDGE.md) follows the shared transfer,
burn and mint instructions from all three asset methods. A local inbound
addressed to the vault consumes the ID without queuing a transfer.

The [RWA proof](CODE_RWA.md) follows the four transfer sites from
the writer entrypoints through return or rejection. Settlement takes
its market from the stored ticket, pays the owner and releases the
shares to the controller. Both legs commit together.

For the [four vault writes](CODE_VAULT.md), the proof also executes
the guards and state updates. The transfer, mint and burn operands
must reproduce the approved batch, including its order.

For all [15 private transfer helpers](CODE_MOVE.md), Lean also checks
the branches from the function entry and the full packet at the write.
It accounts for publications that precede a skip or abort.
For registration, Lean verifies literal slot
99's type, width, `SALE` bytes and marked checksum. The two immediate
words encode fractional scale 28 and one-time mintability in the
reviewed Iroha registration ABI.

For arbitrary incoming register values and a translation function
indexed by publication order, the proof gives the exact ordered input
log and final registers. If successful `INPUT_PUBLISH_TLV` calls preserve
the interpreted value of each word, each host argument retains that
value. All 34 transfer sites select zero for the scope and publication
must preserve it. The proof leaves pointer validity, earlier computations,
host acceptance and ledger changes to other checks.
See [asset coverage](ASSET_COVERAGE.md) and
[queue recovery](QUEUE_TRACE.md).

[CodeIsolation.across](SoraSwap/CodeIsolation.lean) compares two
physical sites for the same operation. Their pointer representations
can differ. Assume that publication preserves interpreted values and
that registration uses the same interpreted constants. Then the final
host argument lists agree **if and only if** the interpreted inputs in
the third column agree. Unrelated incoming registers cannot change the
result. Changing the interpreted quantity, for example, is visible.
This observer sees only the host arguments after successful setup.

## From a path to a binding

[CodePassage](SoraSwap/CodePassage.lean) assigns a bit to each call site
in a parent. Its edge check covers both branch arms, private calls and
return continuations. [CodeRows](SoraSwap/CodeRows.lean) requires a path
from the entrypoint to the exact PC of every marked site. It compares
the names reached with the direct imports in both directions. A path
is static evidence. The branch predicates might prevent it from running.

The certificate also proposes a distance back to the start of setup.
For a modeled run, Lean proves that the preceding 13 to 27 instructions
at these sites are consecutive in the actual execution history. A jump
to the middle or a return into the middle invalidates the certificate.
The sequence starts with a literal receiver key, a state read, a copy,
a literal address schema and a value decode. It has no further state
read or value decode before the call.

[CodeRegisters](SoraSwap/CodeRegisters.lean) evaluates the setup from
symbolic incoming registers. [CodeOperands](SoraSwap/CodeOperands.lean)
proves the following for all interpretations of the modeled primitives.

| Register | Required value |
| --- | --- |
| r10 | Word at offset 8 of the decoded receiver field |
| r11 | Literal binding with marked child artifact hash and zero-based ordinal |
| r12 | Zero for no arguments, otherwise the base of the single argument allocation |
| r13 | Number of argument words |
| r14 | Frame pointer plus a multiple of eight bytes |
| r15 | Positive return width in words |

[CodeBinding](SoraSwap/CodeBinding.lean) checks directory bounds, literal
kinds, canonical field sizes, type and schema tags, the Norito CRC and
the marked digest of each relevant pointer payload.
[CodeDigest](SoraSwap/CodeDigest.lean) computes the marked BLAKE2b-256
hash of the full child file with Iroha's domain prefix. The
[checkpoint generator](../scripts/code_digest.py) proposes intermediate
states every 16 blocks. The kernel checks every block and the final
digest. The generic proof relates this calculation to
[CallArtifact.code](SoraSwap/CallArtifact.lean).

[CodeSignature](SoraSwap/CodeSignature.lean) selects the child's public
method at the decoded ordinal and checks its name, aligned PC, kind,
parameter names and schemas, and flat return schema. The two widths
must agree with the frame, including six words for `router_config` and
eight for `executor_config`. [CodeLink](SoraSwap/CodeLink.lean) joins
these results with the selected child file in the checked inventory.

## Argument integrity and privacy

[CodeTables](SoraSwap/CodeTables.lean) proves an empty call makes no
argument stores. A nonempty call writes each eight-byte slot exactly
once in increasing order. In the word-table model, replay from any
opening contents gives the ordered arguments and preserves other word
locations. The table is indexed by base and offset.

[CodeDisclosure](SoraSwap/CodeDisclosure.lean) fixes the following
sources in order. Registers are read at the start of setup. Frame
offsets are in bytes. A literal index refers to the caller's table.

| Caller | Child method | Outgoing argument words |
| --- | --- | --- |
| All four parents | `execution_account` | Empty |
| Router | `quote_exact_in` | r24, r23, r9, constant 1 |
| Router | `swap_exact_in_base`, `swap_exact_in_quote` | r24, r9 |
| Liquidity executor | `seed_launchpad_liquidity` | r24, r23 |
| Sale factory | `executor_config` | Empty |
| Sale factory | `seed_liquidity` | Frame +32, r9 |
| Hook manager | `router_config` | Empty |
| Hook manager | `quote_direct` | Frame +152, frame +160, literal 26 |
| Hook manager | `route_exact_in_base`, `route_exact_in_quote` | Frame +152, frame +216 |

The two-run theorem holds when the listed words, decoded receiver,
binding operand, argument base, result pointer and interpretation of
numbers agree. Then registers r10 through r15, the allocation log and
every store address and value agree. Other incoming register values
and unobserved memory can differ. This gives no classification of
the listed words. A secret in an allowed input can still be transmitted.
The theorem covers a fixed call site after control reaches setup.
It does not cover prior computation, whether a call happens, intermediate
reads, timing, errors, events, results or key custody. See
[the separate privacy proofs](PRIVACY.md).

## Where the proof stops

[CodeTargets.resolve](SoraSwap/CodeTargets.lean) reads r11, checks its
hash against the proposed child file, and decodes that ordinal without
consulting the source imports. The generated `callsVerified` theorem
uses [CodeExecution](SoraSwap/CodeExecution.lean) to derive direct import
membership, permission for each principal operation, read-only exclusion
and the restricted host call set across any number of such hops.

This assumes execution follows the decoded binding. Live receiver
addresses, authorization, successful allocation, nonaliasing of memory
regions, stack capacity, validity of pointers and host semantics remain
external. The calculation proves equality of specific hashes without
assuming that hashes uniquely determine files. The [image evidence
gate](IMAGE_EVIDENCE.md) separately compares actual observed files
byte for byte. Neither a static path nor a matched binding establishes
a successful transfer, rollback, settlement or deployment.

The [joint tests](../tests/test_code_targets.py) include two approved
swap targets of identical widths and word sources. Substituting the
other ordinal still passes the operand checks and fails the source
import check. Further controls cover skipped setup steps, a changed
register, stale argument data, literal corruption, altered child bytes
and false path certificates. The [publication tests](../tests/test_code_publish.py)
change individual register moves and registration literals.
