# Bridge registry and settlement proofs

The proofs cover successful calls on one initialized
[SoraSwap bridge](../contracts/bridge/sccp_bridge.ko). They connect the
registry, authority changes, settlement records and queued asset operations
across a finite sequence of calls.

The [compiled asset proof](CODE_BRIDGE.md) supplements these source
checks with execution traces, ledger rollback, nonce and replay
invariants, signed payment records and scoped receipt privacy.

## Replay

Run `make verify-lean` from the repository root with the matching Iroha
checkout. Run `make verify-lean-bytecode` to rebuild the local artifacts
and include [bytecode comparison](BYTECODE.md). Both targets include the
bridge examples and mutation checks.

The [bridge checker](../scripts/check_bridge_postconditions.py) stages a
temporary copy with 273 additional postconditions. It checks executable
tokens, roles and the complete writer inventory against the source,
matches each claim to its annotation on every successful exit and checks
the exported Lean obligations. The [translator](../scripts/check_bridge_clauses.py)
must reproduce [BridgeClauses](SoraSwap/BridgeClauses.lean) exactly.

| Local replay | Result |
| --- | --- |
| Queued ledger | 525 of 525 obligations proved across the initializer, 12 public writers and three helpers |
| With bytecode | 1,524 of 1,524 proved, including the same 525 source obligations and 999 comparisons across 27 public functions |

The bytecode run also checks the reported image against the compiled bridge.
These counts overlap the ordinary contract checks.

## What follows from the clauses

- [Registry](SoraSwap/BridgeRegistry.lean) and [history](SoraSwap/BridgeHistory.lean)
  preserve registered asset identities, vault bindings and route records.
  Settlement uses the closing catalog and the controls at each call.
  A transfer ID or consumed message ID cannot be reused in its respective
  direction, even through another route.
- [Authority](SoraSwap/BridgeAuthority.lean) ties inbound calls to the latest
  owner-designated proof authority. A freeze by the owner or guardian blocks
  both settlement directions across aliases until the owner lifts it through
  a key for that asset.
- [Replay](SoraSwap/BridgeReplay.lean) projects sends and receipts onto
  [Settlement](SoraSwap/Settlement.lean) given accepted ledger effects.
  [Flow](SoraSwap/BridgeFlow.lean) bounds cumulative local releases by locks
  per key and tracks foreign supply by burns and mints per asset.
- [Payments](SoraSwap/BridgePayments.lean) and [backing](SoraSwap/BridgeBacking.lean)
  separate reserves from free balances, including when keys share a vault.
  [Batch](SoraSwap/BridgeBatch.lean) includes listing fees in order. A successful
  host run agrees on supply changes and reconciles balance changes with one
  visibility flag per event. The host backing bound for a vault and asset
  assumes that account never spends the asset on a send or listing fee in
  the trace. A rejected batch leaves the modeled host ledger unchanged.

## Examples and negative controls

The [local trace](SoraSwap/BridgeRegistryExamples.lean) locks 10 and releases
4 through a second route after an authority rotation. The
[host replay](SoraSwap/BridgeReplayExamples.lean) leaves 8 in the vault,
including a fee of 2. Only 6 remain reserved. A release addressed to the
vault reduces the reserve without a transfer.

The [foreign trace](SoraSwap/BridgeForeignExamples.lean) burns 10 and mints
4. Supply moves from 12 to 2 to 6 with zero reserve. The balance query
omits that partition. The host reconciliation gives corrections of −10
and +4. Denying the final mint rolls back the preceding fee and burn.

The [ten controls](../scripts/check_bridge_mutations.py) require a passing
baseline and exactly one targeted unproved postcondition per altered copy.
Kotodama refuted changes to guardian initialization, rotation authority and
pause lifting. It returned `unknown` for the freeze check, sender record,
nonce, both transfer quantities, inbound authority and message consumption.
An unknown result shows lost proof coverage. It supplies no counterexample.
Compilation errors and unrelated failures fail the gate.

## Reconciling native releases

[NativeBridgePayout](NativeBridgePayout.lean) starts at an observed
positive release after a native submission or retry. It recovers the
escrow, the classified recipient and the credits, including the case
where the beneficiary and fee sink coincide. The gross payout fits
the face amount, liability and current cap. A terminal record survives
intervening steps in the native reach model and excludes a later
successful attempt with the same burn ID.

The [shared record](SoraSwap/BridgeClaims.lean) retains the burn ID,
network, revision, face amount, sender, recipient, fee and gross payout.
The native amount uses nine decimal places and the local ledger uses 28.
The local retirement therefore uses the gross payout multiplied by
10¹⁹. For example, a payout of four native quanta with a fee of two
retires four times 10¹⁹ ledger units. The two net quanta alone would
leave too much reserved.

The [local review](SoraSwap/BridgeRetirement.lean) consumes a schedule
of independently approved records and a list of observed calls in
order. Every pair must agree on the payout, message, route, key, local
asset, vault and proof authority. A local inbound must consume a fresh
message and retire exactly the approved amount at the vault without a
ledger operation. The [batch proof](SoraSwap/BridgeRetirementBatch.lean)
preserves balances, supply, outbound records and nonces. It checks all
prefixes and excludes reuse of either ID even across schedules or
route changes when the final checkpoint feeds the next review.
Unmatched entries or a late failure return the opening checkpoint
and a rejection flag.

[NativeBridgeBatch](NativeBridgeBatch.lean) checks each approved
native escrow, beneficiary and effective fee destination against the
pre-release world. It checks that the route's revision table has unique
keys. This matters because replacing a key removes every old row
with that key. Under these checks each observed escrow loses exactly
the scaled gross amount and the route's backing drops by the gross
amount, including when residual backing becomes stranded.

For every local key, `reconciled` proves that the closing reserve plus
the sum of the matched native escrow debits equals the opening reserve.
The sum uses the actual before and after escrow balances at each
selected release.

This equation compares XOR reserves with native debits, so it needs every
approved route to pay the same coin. Iroha fixes one asset per network in
`sccp_route_asset_definition_id`. The Ethereum, BSC, TON and TON testnet
XOR routes pay XOR, and the TON testnet KUSD route pays KUSD. The batch
review sees only the local asset index. It would accept a KUSD release and
retire XOR reserves against it. `reconciled` therefore takes the common
coin as a premise. The registry review below checks it, and
`NativeBridgeSteps.assets` proves the premise for every accepted interval.

Native steps in gaps can change unrelated balances
or include additional releases. A complete accounting requires an
exhaustive authenticated capture. See the
[C10 retirement path](CODE_C10.md#bridge-retirement-path) for the
separate execution checks.

Run `python3 -B -m unittest discover -s tests -p 'test_bridge_retirement.py'`
for synthetic reserve, fee, alias, approval, replay and rollback cases.
The native theorems run with Iroha's own Lean version in `make verify-lean`.
A failed review cannot roll back payments already posted by a host.

## Vault coverage at every step

[NativeBridgeCertificate.certify](NativeBridgeCertificate.lean) is an
offline check for a proposed settlement against a shared vault. It takes
a finite inventory of opening lock keys, an independent registry, the
ordered mandates and one observation per modeled transition. Use the
registry's local asset index for `xor#universal`. The following checks
add to the selected-release review above.

* [Account binding](NativeBridgeLink.lean) checks the network and
  revision against the local route and the burn against the message
  ID. The local vault must resolve to the route escrow's full native
  key, including the asset its network pays and the global balance
  partition. `pays` derives from this match that the route pays the
  registry's XOR. The registry lists at least one covered network, and
  the check rejects any listed network that pays another asset even if
  there are no mandates.
* [Direct payments](NativeBridgeCredits.lean) recheck the actual
  movement plans in order, including beneficiary registration. The
  accepted plans have no extra charges or redirected partitions. For
  every balance key, closing amount plus gross debit equals opening
  amount plus net and fee credits. The credits add when their
  destinations coincide.
* [Step review](NativeBridgeSteps.lean) consumes one mandate per payment.
  Each other transition must preserve or increase every tracked vault
  balance. A positive release with a unique revision table from one of
  those vaults cannot be hidden in such a step. A later deposit cannot
  repair the failed check. Other legitimate withdrawals, including
  refunds, require separate review.
* [Reserve accounting](NativeBridgeReserve.lean) sums the locks of
  all tracked keys sharing a wallet. The checker tests opening funding,
  duplicate keys and inclusion of all positive XOR locks in the supplied
  inventory. At [every prefix](NativeBridgeWindow.lean), remaining
  obligations plus matched debits equal opening obligations. Other
  credits and debits are explicit in the balance equation.

The local retirement does not pay the recipient again. Its unchanged
ledger necessarily disagrees with the native closing balance if it
matched the opening balance. [Snapshot reconstruction](NativeBridgeSnapshot.lean)
applies the verified native debits and credits once to a separate view.
[Replay](NativeBridgeRefresh.lean) proves two precise conditions.

1. Given an opening match, replay matches at every observed boundary
   exactly when all other ticks preserve mapped specifications,
   supplies and amounts (`Quiet`). Unmapped changes are allowed.
2. Under that condition, an initially balanced view accounts for the
   full supply after replay exactly when it contains every positive
   beneficiary and fee credit. The missing amount is the sum of each
   gross payout less its represented credits.

For `NativeBridgeCertificate.prefixes`, supply a complete opening
inventory (`Listed`), authentic steps, a passing certificate, `Quiet`
and an initially matched and backed ledger. Every duplicate-free
selection of XOR locks at a wallet then fits its reconstructed balance
at every prefix. The Boolean result alone cannot establish those
external inputs. The observation source must provide every boundary.
The native model's `Moves.other` only constrains message registers.
Internal effects within a single step are outside this argument.

## Returning to signed operations

[NativeBridgeJournal.indexed](NativeBridgeJournal.lean) counts payments
only. The [shared position](SoraSwap/BridgeCheckpoint.lean) fixes the
opening and closing books of a particular payment by its execution
prefix. The [C10 check](C10KeyedState.lean) supplies the signed request
and the two contract writes under its own premises. To combine the two
results use the same registry, asset, initial book, full ordered permits
and calls, and payment index. Both Lean versions check the shared
definitions. Equivalence of external observations across the two runs
still needs evidence.

[NativeBridgeRestart.verified](NativeBridgeRestart.lean) takes an
opening book satisfying [the bridge invariants](SoraSwap/BridgeRestart.lean),
authentic steps, successful certification, an initial match and `Quiet`.
It restores those invariants with the reconstructed ledger, including
reserves for other assets. [BridgeResume](SoraSwap/BridgeResume.lean)
then allows another accepted signed history under the same manager.
Every prefix retains consumed IDs, prior outbound records and monotone
nonces. Keep the burn list alongside the cash book via `carry`. Reusing
a burn or message in a subsequent retirement rejects the whole local
review even if its registry has changed.

[BridgeResumeCustody.atRow](SoraSwap/BridgeResumeCustody.lean) adds
the signing evidence for any committed principal row after restart.
It requires a complete ABI, the accepted posting scan, coherent profiles,
shared-key and approval checks, body decoding, observed signing sessions
and an accepted settlement privacy policy. Each selected call posts
exactly one operation. The proof identifies its approval, balances,
grant, supply change and earliest browser send in the supplied history.
The pre-call and post-call states retain the retirement markers.
The send selects the exact signing session by its preceding events,
including when several profiles share a key. The policy checks the
visible fields for both keys and configured confidential strings, and
private Basic input for keys. Empty and failed calls produce no such row.

The [synthetic retry](NativeBridgeFixture.lean) starts from a pending
burn and three XOR in escrow. The [shared call](SoraSwap/BridgeVaultExample.lean)
retires one XOR from the first of two keys. The second retains its
one XOR lock. The beneficiary gets 999,999,993 native quanta and the fee
sink gets seven. [Examples](NativeBridgeExamples.lean) also reject a
swapped vault, a missing fee balance, a missing reserve key, a deficit
of one ledger unit, a hidden debit followed by replenishment, and
replay after installing the refreshed view. `kusdRefused` releases the
same burn from a route that pays KUSD. The batch review accepts it and
retires one XOR although the escrow's XOR balance did not move. The
registry review rejects it. The pending burn, authority
and account assignments are synthetic. No live signature is inferred.

A deployed adapter still needs governance and atomic enforcement.
In the matching Iroha checkout, `iroha_core` routes releases through
`smartcontracts/isi/sccp/settle.rs`. The ordinary transfer guards in
`smartcontracts/isi/asset.rs` restrict the use of SCCP escrow as a
source and destination. Matching account identifiers in a fixture
grants no authority over that escrow.

## Ordinary payments and registered escrows

An address match has a consequence for funding. At a given transaction
snapshot, every registered SCCP route reserves its escrow account.
The ordinary Iroha numeric transfer handler checks **both** endpoints.
The ordinary mint and burn handlers check the credited or debited
account. These checks use account identity, so changing the asset
definition or balance scope cannot make the same account eligible.
The membership check includes paused routes.

[NativeBridgeExclusion](NativeBridgeExclusion.lean) projects the route
table from the SCCP world to the numeric handler family. `Mirrors`
requires agreement on membership. Table order and repeated escrow
accounts do not matter. `home` proves that a local home-asset operation
using the registered vault cannot be admitted as an ordinary transfer.
In particular, the bridge can queue a request that the handler rejects.

| Attempt while the vault is a registered route escrow | Result in the model |
| --- | --- |
| User sends a home asset to the vault | The ordinary transfer to the vault fails. |
| Vault sends a home asset to an external recipient | The ordinary transfer from the vault fails. |
| Local recipient equals the vault | There is no local transfer. A retirement still needs authenticated evidence of the separate native payment. |
| SCCP pays through its settlement program | The ordinary guard does not decide this payment. The native certificate checks the release, liability and replay evidence. |

[NativeBridgeGuarded.indexed](NativeBridgeGuarded.lean) applies this
result to each paired payment in a passing certificate with authentic
ticks and a listed opening inventory. It uses the route table **before
that payment**. The result extends to every tracked key sharing the
same account. In the two-key fixture the SCCP retry pays once and the
local call retires the lock. The ordinary inbound and outbound transfers
on that account are both excluded. This says nothing about the route
table at an earlier deposit or after a governance change.

The [source check](../scripts/check_escrow_exclusion.py) pins the
registered-route predicate, account resolution, ordinary transfer
dispatch and exemptions, mint and burn checks, selected IVM queue
construction and the corresponding Iroha Lean definitions. It also pins
the asset that each network's route locks and releases. Run
`python3 -B scripts/check_escrow_exclusion.py ../iroha` from this checkout
for the sibling workspace. `make verify-lean` uses the configured Iroha
checkout. The [mutation tests](../tests/test_escrow_exclusion.py)
exercise these checks. The pins detect changes to the reviewed code.
They cannot prove that a deployed runtime executes this code or
constructs the modeled world faithfully.

A production design still needs a governed way to fund or reconcile
escrow and retire a lock atomically with exactly one settlement. The
proof does not authorize a route update, introduce an exemption or
enable the release adapter.

## Trust boundary

The checks rely on faithful compilation, obligation generation, reporting
and translation. Names have distinct, stable indices. Asset and account
indices must agree across the trace and host ledger. Callers must be
authenticated and quantities representable in units of 10⁻²⁸. Host results
depend on the chosen admission policy and atomic execution.
Queued totals can include earlier pending effects.
Executable reads use the nonnegative invocation snapshot. Network and admission
fees and triggers are external. Bytecode comparison assumes sufficient gas,
memory, stack and state capacity and existing durable scalars after initialization.

Remote finality and canonical message IDs depend on the proof authority.
The local comparison gives no evidence of deployed code. Native SCCP uses a
separate route escrow in the asset of the route's network. The registry's
native XOR definition is an input. Registration in `sccp_bridge.ko` stores
the asset definition that the registrant supplies and compares it with no
SCCP route. A governed binding ensuring a single settlement
against the SoraSwap vault remains a release blocker.
