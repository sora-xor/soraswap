<!-- SPDX-License-Identifier: Apache-2.0 -->
# Operator bonds, fees and user data

The [operator registry](../contracts/operators/registry.ko) stores a
service's bond and fees in designated vaults. Four methods move assets.
Lean checks all eleven compiled entrypoints, including the calls that
decide who may collect, how much and when.

| Entry | Word | Permission | Successful effect |
| --- | ---: | --- | --- |
| `register_operator` | 1675 | Admin | Install a fresh service with a positive minimum, zero balances, maximum health and jailed status. |
| `set_unbond_delay` | 2310 | Admin | Set the delay for subsequent requests to 1 through 1,000,000 slots. |
| `bond` | 374 | AssetOps | Deposit the owner's positive amount into the bond vault. Clear jail on sufficient bond and health. |
| `request_unbond` | 1933 | AssetOps | Shift the owner's requested amount from bonded to pending. Replace the deadline for the entire pending amount. Jail an underfunded service. |
| `withdraw_bond` | 2546 | AssetOps | At or after the deadline, pay the full positive pending amount to the owner, return it and clear pending. |
| `heartbeat` | 1018 | Entry | Record a newer slot no later than the current height and an in-range score for a sufficiently bonded owner. Update jail status. |
| `accrue_fees` | 1 | AssetOps | Deposit a positive amount from the caller into the fee vault and credit that service. |
| `claim_fees` | 733 | AssetOps | Pay the full positive fee balance to the unjailed owner, return the amount and clear fees. |
| `operator_state` | 1378 | Anyone | Return presence, minimum, bonded amount, full health, last heartbeat slot, fees and jail flag. |
| `unbond_state` | 2436 | Anyone | Return pending amount, retained deadline and current delay. |
| `main` | 1305 | Anyone | Return one. |

## From image to persistent state

The generated `operatorPrograms` proof checks that the image is present,
that every matching image is checked and that each public role agrees
with the access model. [Blocks](SoraSwap/CodeOperatorBlocks.lean) pins
2,813 executable words after word zero across eleven entries and five
helpers. [ABI](SoraSwap/CodeOperatorABI.lean) and
[Image](SoraSwap/CodeOperatorImage.lean) bind the signatures, offsets,
permission masks, 14 state maps, typed literals, delay key and error data.
The only payment site is word 1363 in `move_asset`, with opcode 44 and
scope zero. An unbond request still requires AssetOps with a zero payment mask.

[Machine](SoraSwap/CodeOperatorMachine.lean),
[Services](SoraSwap/CodeOperatorServices.lean) and
[Step](SoraSwap/CodeOperatorStep.lean) interpret the relevant instructions
and model the call frame and host. [Trace](SoraSwap/CodeOperatorTrace.lean)
checks each [specified path](SoraSwap/CodeOperatorSpec.lean), including
event order, return buffers and abort codes.
[Replay](SoraSwap/CodeOperatorReplay.lean) shows that the executed
path only depends on the answers it uses.
[Selection](SoraSwap/CodeOperatorSelect.lean),
[guards](SoraSwap/CodeOperatorGuards.lean) and
[runtime](SoraSwap/CodeOperatorRuntime.lean) derive those answers
from the concrete frame. [Paths](SoraSwap/CodeOperatorPaths.lean)
constructs inputs for 68 of the 69 symbolic cases. The remaining
case would reject an amount for misalignment with the default unit
of one, which is impossible. The witnesses permit preloaded services.

[Decode](SoraSwap/CodeOperatorDecode.lean) checks the entire write list,
payment and return register. [Execution](SoraSwap/CodeOperatorExecution.lean)
and [Plan](SoraSwap/CodeOperatorPlan.lean) tie them to the requested
operation. [Commit](SoraSwap/CodeOperatorCommit.lean) checks permissions,
payment admission, rollback and agreement with
[OperatorExecution](SoraSwap/OperatorExecution.lean).
[Definitions](SoraSwap/CodeOperatorDefinitions.lean) proves the exact
lookup condition. Only a permitted request by the owner for a positive
quantity within the bonded balance reaches the asset definition.
A missing definition aborts. A present definition with no explicit
scale allows 28 decimal places. The history proof also handles partial
registries by accounting for these rejections.

[Storage](SoraSwap/CodeOperatorStorage.lean) independently evaluates the
typed store pairs against the pre-call fields.
[Writes](SoraSwap/CodeOperatorWrites.lean) compares that fold with
each successful proposal. [Persist](SoraSwap/CodeOperatorPersist.lean)
proves equality with the committed snapshot at the addressed service
and setting after any prefix from an empty book. The delay setter
addresses only the setting. The two cash counters used in accounting
are auxiliary. They do not add storage fields.
A self-withdrawal stages a clear before it aborts. The pending amount
survives under the atomic rollback assumption.

## Accounting and custody

[History](SoraSwap/CodeOperatorHistory.lean) and
[Batch](SoraSwap/CodeOperatorBatch.lean) relate mixed attempts to the
ordered journal. For each asset and wallet, closing balance plus all
debits equals opening balance plus all credits. Supply stays fixed.
Removing failed calls preserves the resulting state and payments.
A second withdrawal or claim requires a new credit to the corresponding
right. A request uses the delay in effect at that request, initially
7,200 slots. Subsequent changes to the global delay leave existing
deadlines intact. A successful withdrawal leaves its deadline stored.

[Scale](SoraSwap/CodeOperatorScale.lean) proves alignment and quantity
bounds under the scale-aware ledger policy and its capacity assumptions.
When an account also holds custody funds, its free balance excludes
outstanding obligations for that asset across services.
[Reserve](SoraSwap/CodeOperatorReserve.lean) also permits a fixed
outside allocation per asset and account. It proves the condition for
backing at each boundary when external ledger batches and operator
calls interleave. A deposit must fit the payer's free balance. An
external batch may use its own credits to cover its debits. This
requires atomic batches. Only the external operations may change supply
in that model. The optional reserve guard is a host policy. The proofs
also characterize ordinary admission without that policy.

## User data and keys

[Health](SoraSwap/CodeOperatorHealth.lean) connects the last accepted
score to the healthy flag. The threshold is 5,000 and the maximum is
10,000, both represented at scale 28. [Read](SoraSwap/CodeOperatorRead.lean)
proves the public results, including the exact score and pending
deadline. Changing only owner, vault and asset identities preserves
these public views. An absent service returns a zero state vector.
The unbond view still returns the current delay.

[Footprint](SoraSwap/CodeOperatorFootprint.lean) bounds reads, staged
writes, definition lookups and publications. [Receipt](SoraSwap/CodeOperatorReceipt.lean)
resolves publications in order even on abort. An owner comparison can
publish the stored owner and caller to the host before rejection.
[Privacy](SoraSwap/CodeOperatorPrivacy.lean) reconstructs the symbolic
trace, concrete publications, proposed payment and amount returned
from method-specific projections of the service record.

[Session](SoraSwap/CodeOperatorSession.lean) and
[Adaptive](SoraSwap/CodeOperatorAdaptive.lean) allow each next call
to depend on prior replies. With the same asset definitions, scores,
public projections and writer-accessible records, two sessions have
equal modeled replies exactly when their acceptance bits agree.
[Funds](SoraSwap/CodeOperatorFunds.lean) supplies sufficient conditions
using asset registration, balances and transfer policy agreement for
a set covering the proposed debits. It permits unrelated balances
and unobserved service identities to differ.

[Signed](SoraSwap/CodeOperatorSigned.lean) and
[Approval](SoraSwap/CodeOperatorApproval.lean) connect each signed
payment to the service, authenticated actor, canonical request, browser
preparation and execution from its own pre-state. Deposits use the
signed amount. Releases use the stored amount.
[Journal](SoraSwap/CodeOperatorJournal.lean) reproduces the posted
sequence in order with the original ledger policies. This signed scan
covers the four payment routes between changes by the other writers.
The mixed batch proof separately includes all writers.

[Release](SoraSwap/CodeOperatorRelease.lean) checks surrounding output
and the rendered receipt as a single stream. The result covers the
charged signer and the earliest matching delivery under the signed
timeline hypotheses. [Output](SoraSwap/CodeOperatorOutput.lean) proves
that related sessions with the same renderer emit the same bytes if
both pass. Both sets of exclusions apply to the shared bytes. The
release decision remains observable.

## Assumptions and checks

The proofs assume canonical complete service records, correct caller
and name resolution, authenticated roles and height, faithful host
services and storage, representable arithmetic, adequate resources
and atomic commits. The signed results require the specified body codec,
a coherent directory, a complete accepted signing timeline and the
modeled signature checks. Output exclusions require complete coverage
of rendered bytes, encodings, sensitive values and signer profiles.
They cover modeled raw and escape-decoded bytes. Unobserved logs,
memory, timing, native cryptography, the native VM and deployment
configuration remain outside the proofs.

Run `make verify-lean` for the repository suite. For these checks alone,
run `python3 -B -m unittest discover -s tests -p 'test_code_operator_*.py'`.
The tests cover [image binding](../tests/test_code_operator_image.py),
[path witnesses](../tests/test_code_operator_paths.py),
[commit and rejection](../tests/test_code_operator_commit.py),
[partial definitions](../tests/test_code_operator_definitions.py),
[history](../tests/test_code_operator_history.py),
[precision](../tests/test_code_operator_scale.py),
[batches](../tests/test_code_operator_batch.py),
[stored fields](../tests/test_code_operator_persist.py),
[shared reserves](../tests/test_code_operator_reserve.py),
[public views](../tests/test_code_operator_read.py),
[signed bodies](../tests/test_code_operator_signed.py),
[approval and journal replay](../tests/test_code_operator_approval.py),
[host publications](../tests/test_code_operator_privacy.py) and
[output streams](../tests/test_code_operator_output.py).
