# From signed arguments to posted balances

The generated [nativeSignedOperations](NativeSignedOperations.lean)
theorem connects each committed principal operation to the signed
request, approval line, source site and ledger states on either side of
that operation. It applies to histories accepted by the
[request audit](DIGESTS.md) with the checked entrypoint and binding
tables. Its receipts are Lean propositions. They add no fields to the
released records and export no credentials.

For the [combined state and image audit](IMAGE_EVIDENCE.md#which-signature-authorized-this-ledger-event),
the journal position also identifies a compared artifact, the signing
observation and the exact wallet movement where applicable. Each
comparison requires the additional inputs and checks described there.

## A reserve payment

In the [checked example](NativeOperationExample.lean) the
`cover.policy_manager.fund_reserve` ticket carries the string `"1"`
for `amount`. It is parameter zero of the public signature. The
argument passes through the `move_asset#0` helper call to the transfer.
The proof identifies the decoded quantity, the instruction operand and
the recorded transfer at journal position zero. All three represent
one unit, or 10²⁸ in the principal ledger. Applying that event to the
opening Iroha ledger gives the modeled closing ledger.

| Quantity | Before | After |
| --- | ---: | ---: |
| Payer balance | 10²⁸ | 0 |
| Vault balance | 0 | 10²⁸ |
| Supply | 10²⁸ | 10²⁸ |

The same result holds for all four inline spellings and both file
endings in the [signed example](NativeRequestExample.lean). The
example uses a published test key and a modeled execution. No live
payment or user credential is needed.

**A reader of the released record can see both balances.** The
`Recoverable` proof shows that the vault starts with an absent row
and the payer ends with an absent row. Both read as zero. The record's
supply table stays empty because a transfer does not read supply. The
supply values in the table above come from the modeled ledgers.

The [wallet statement](WALLET_STATEMENT.md) for the same payment
contains one debit and no opening snapshot. The local checker compares
offered rows against the approved records. The proof retains the
original event, including the signed request for each protected debit.
The statement contains only amounts.

## What identifies a payment

Equal transfers can appear twice with different opening balances.
The proof uses three positions to keep the occurrences separate.

1. **Within the call**, the number of preceding instructions picks a
   line of the retained approval and a write site on the proposed
   path. [ApprovalSites](SoraSwap/ApprovalSites.lean) checks the
   ordered helper calls and write ordinal. [NativeOperationPaths](NativeOperationPaths.lean)
   recovers the review for the interval containing this call, taking
   earlier commitments into account.
2. **In the principal journal**, the row number counts all previously
   committed operations, including earlier lines of this call.
   [PostedLeg](SoraSwap/PostedLeg.lean) proves that replay up to this
   row gives the immediate opening state and replay through the row
   gives its closing state. The remaining rows lead to the final
   ledger. Backing holds throughout if the opening ledger is backed.
3. **In the recorded events**, the same row number counts the
   [relevant events](NativePhysicalTrace.lean) strictly before this
   event. Account events and zero-quantity moves, mints and burns
   do not advance that count. Definitions, retirements and relocations
   are retained. Retirements and relocations cannot match any principal
   operation in an accepted history. [RetainedEvent](SoraSwap/RetainedEvent.lean)
   proves uniqueness of the split of the original list, even for
   repeated values.

[Report.physical and Report.journal](NativeSignedOperations.lean)
provide both directions. Every retained event has a receipt, and every
committed row has a receipt at the matching event. For fixed inputs
and index, [Receipt.unique](NativeOperation.lean) fixes the physical
prefix, event and suffix, the entrypoint and operation, and both
intermediate principal ledgers. These intermediate states need not be
observable outside an atomic call.

With common settings and a fixed starting ledger,
[NativeOperationOrder](NativeOperationOrder.lean) proves that two
accepted histories have equal retained events exactly when they have
the same ordered operations. This suffices to recover the same closing
principal ledger. Events alone do not identify the caller, approval,
invocation boundaries or private signer observations.

## Which fields came from the signed request

[InstructionMeaning.exact](SoraSwap/InstructionMeaning.lean) proves
both directions for a decoded input with distinct parameter names.
Compiling a line yields a given operation exactly when that line
describes its asset, accounts and amount for the supplied actor and
resolution functions. [ApprovalMeaning.issued](SoraSwap/ApprovalMeaning.lean)
extends this to the whole program and requires a single matching
approval in the retained list. Fixing the book, request, key and
environment fixes the approval, decoded values and ordered operations.

For every [direct reference](ASSET_ARGUMENTS.md#helper-call-bindings),
[OperandEvidence](SoraSwap/OperandEvidence.lean) identifies the unique
ABI position and typed value. Quantities agree with their canonical
signed spelling and decoded ledger amount. Accounts and assets agree
with the supplied identifier resolution. Two operand slots linked to
the same parameter in one approval must agree, even at different sites.

The generated tables cover 87 public writers and 196 parameters. The
direct-reference check covers **66 references at 58 of 168 expanded
sites in 40 writers**. These are 52 quantities, nine accounts and five
asset definitions. A local variable, calculation or storage read can
end the syntactic chain. Correct choices of fixed identifiers, quotes,
computed amounts and executed branches require their own product proofs
or trusted inputs. A valid path by itself cannot show which branch ran.

The [request authority check](ASSET_ARGUMENTS.md#request-authority)
covers 91 additional account slots, including aliases and reads in
private helpers. `NativeOperation.RootAccounts` resolves the account
spelling derived from the verified key to a ledger index. It proves
that the selected account field in the instruction has this index and
that the corresponding native event field holds the layout's key for
that asset and index. [The reserve example](NativeOperationExample.lean)
checks this for the payer of a funding transfer. The proof relies on
the supplied resolution and layout. The identity of the actor invoking
the native handler is a separate question, especially for delegated calls.

For each [account and asset slot](ASSET_ARGUMENTS.md#account-and-asset-coverage),
`NativeOperation.PrincipalKeys` supplies the typed source, the resolved
value at this instruction index and its image under the native layout.
This includes the definition in a registration, both endpoints of a
transfer and the recipient or source of a mint or burn. The definition
component of each selected key equals the event asset. A fixed index
in an approval still has to match this independently resolved value.
State observations, import resolution and the layout remain inputs.

[NativeOperation.Signed](NativeOperation.lean) connects this approval
to the earliest matching delivery, signer read, authority and
[verified transaction and HTTP messages](DIGESTS.md) for that occurrence.
It also [checks the canonical argument digest](ARGUMENT_DIGESTS.md)
and recovers the typed fields from the sorted object. For every linked
operand, its unique field position and text agree with the ticket.
For a forwarded quantity the [numeric pointer](NUMERIC_FRAMES.md)
at that position decodes to the same amount in ledger units. For an
admitted [record](IDENTIFIERS.md), Lean recovers that pointer at the
same position. Directly linked accounts and assets yield the identifier
bytes and the corresponding lookup under the supplied resolver. The
[call comparison](CALL_FRAMES.md) checks a supplied executable against
this ticket, including the target and marked local code hash.
[PayloadReceipt.exact](CALL_PAYLOAD.md) characterizes the extra browser
check that links the executable, metadata, fee and lifetime to both
observed payloads and the verified signature. Success requires the
matching artifact and observed bytes.
For a positive debit from a protected account it also identifies the
owner computed from the signing key. This last condition applies to
protected sources only.

## Which product calculated a payment

The [amount inventory](AMOUNTS.md) distinguishes signed quantities
from computed results. For histories accepted by the stronger
[`NativeRecalculation.release`](NativeRecalculation.lean) check, the
`every` field pairs the signed receipt with the committed operation's
exact index in the locally replayed product batch. Its `Calculated`
witness carries the event rank, invocation, ledger states, approval and
resolved payment together. [The calculation checks](AMOUNTS.md#checks-on-the-84-product-transfers)
compare source reads and formulas with the quantity in the physical
move, mint or burn. A registration carries no payment. The check preserves
the output records. Using the ordinary hub continuity check in isolation
can leave the economics of unrelated payments outside its scope.

## Which transitions can commit

[OperationDelta.step_iff](SoraSwap/OperationDelta.lean) characterizes
a successful principal step by the host grant, policy rules, available
funds and exact transition equations. For every balance or supply of
the selected asset these include

```text
debit ≤ before
after + debit = before + credit
```

Every other asset keeps its entire balance function, supply and policy.

| Operation | Conditions and effect |
| --- | --- |
| Register once | The asset was absent with zero supply. One mint becomes available. |
| Mint | A positive amount credits the recipient and supply. A one-use policy closes. An unlimited policy stays unlimited. |
| Transfer | A registered asset moves a positive amount between accounts. A self-transfer needs the full debit even though it leaves the state unchanged. |
| Burn | A positive amount comes out of both the account and the supply of a registered asset. |

For a failed batch, `failed_iff` and `Blocked.unique` identify the
first failing step and the state immediately before it.
The principal commit returns the opening state for any remaining suffix.
[OperationExamples](SoraSwap/OperationExamples.lean) exercises all four
operations with a synthetic schema and an always-allow host. It checks
two identical transfers at different balances, changes to the amount
or recipient, and rollback on another mint or an unfunded payment.

[Reconciled](NativeOperationAmounts.lean) applies the equations to
every mapped balance and supply at every receipt. The physical prefix
is funded from the recorded opening amount and yields the amount before
the step. The suffix is funded from the amount after it and yields the
recorded closing amount.

For each listed plan and each positive [minimum opening requirement](FUNDING.md),
`Report.funding` gives a receipt for the very debit that would first
fail with one unit less than the minimum. The actual opening amount
may be higher. This comparison keeps the operations fixed.

## What the event stream reveals

For any split of the complete recorded event stream,
[NativeOperationReplay.cut](NativeOperationReplay.lean) gives two
intermediate ledgers. One comes from replaying every native event
before the split. The other comes from replaying as many journal rows
as there were retained events in that prefix. The two agree on each
mapped balance, supply and visible asset specification. Both replays
can continue from that point to the stated closing ledgers.

[Report.states](NativeOperationStates.lean) applies that result
immediately before and after each receipt. Applying the event to the
first native ledger produces the second and preserves its account
presence flags. An account event elsewhere can still change those
flags. These are derived states in Iroha's Lean model. They require
no additional snapshots of a running node.

Consider two **successful** native replays with identical initial
specifications, supplies and balance amounts. They may have different
account flags or different storage for zero balances.
[NativeOperationView.compare](NativeOperationView.lean) proves that
equal retained event streams give equal final specifications, supplies
and amounts for every native definition and key. This also works on
successful prefixes. The comparison requires no signer credentials.

The complete native ledgers are equal exactly when two further checks
pass. Account presence must agree for all accounts. At every key with
zero closing amount, the presence of a stored balance row must agree.
For example, [a zero transfer](NativeStored.lean) can remove one zero
row and create another. Neither amount changes. The full event stream
and initial flags determine both checks. A difference in presence can
affect whether a later operation succeeds. This result describes
what ledger information is recoverable, and provides no anonymity
guarantee for the parties.

## What one released record reveals

The generated [nativeOperationReadings](NativeOperationReadings.lean)
theorem uses the same successful request audit. The proof places each
record in the full execution, then shows what a reader can compute
using only that record. The `read` function takes a record and the
number of physical events to replay. It needs neither the signing
credentials nor the full opening ledger.

* At zero the answer is the opening snapshot. At the number of events
  it is the closing snapshot on the same set of fields. Every
  intermediate position gives the corresponding readings from the
  full native replay, including positions at ignored events. Positions
  beyond the end return no answer.
* The [read set](NativeReadSet.lean) covers the entire record. It
  selects touched balance keys, specifications and supplies read by
  the event types, and recipient account flags. A field first used
  near the end can therefore appear in the answer at zero.
* For every signed row, `Readings.every` gives the record and local
  position that recover both native snapshots on this read set.
  Every balance key touched by that event is included on both sides.
  `balance` distinguishes a known absent row (`some none`) from
  an explicit zero (`some (some 0)`). An unlisted key or out-of-range
  position returns `none`.
* For two correctly recorded executions, equal groups and equal answers
  at all positions are equivalent to equality of the two records.
  The proof uses the opening answer to recover the original snapshot.

These are local Lean functions. They add no service or fields to the
existing output. The result does not authenticate a record supplied
in isolation, reconstruct an entire store, or rule out inferences
about omitted fields using other information.

## Assumptions and reproduction

The result requires a successful `NativeRequest.release`, linked and
complete signer observations, the matching credential inputs, the
reviewed body decoder, initial ledger agreement and scale safety,
and a modeled execution. It inherits the [private release assumptions](PRIVACY.md#payment-records-and-disclosure).
It relies on faithful source extraction, account mapping, host behavior
and recorded evidence. It does not establish cryptographic hardness,
the security of executing wallet software, or confidentiality of the
payment records themselves. The native SCCP settlement binding remains
outside the local bridge proof.

Run `make verify-lean` from the repository root to rebuild the generated
claims and check the native proofs against the selected Iroha checkout.
For the application modules and focused review tests, run

```sh
(cd formal && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 -m unittest discover -s tests -p 'test_asset_continuity.py'
python3 -m unittest discover -s tests -p 'test_asset_access.py'
```
