<!-- SPDX-License-Identifier: Apache-2.0 -->
# Compiled farm calls, custody and user data

[CodeFarmCommit.exactCall](SoraSwap/CodeFarmCommit.lean) proves that
the compiled call model and [FarmProgram](SoraSwap/FarmProgram.lean)
agree on the first contract error or the entire successful state and
return value. The theorem covers arbitrary initial snapshots under
the representation and host assumptions below. The custody results
add premises about how the initial ledger and farm history were built.

## Contract surface

These word offsets refer to the text section of the checked
[farm contract](../contracts/farms/farm.ko). The five public views
require no owner check.

| Entry | Word | Role | Behavior |
| --- | ---: | --- | --- |
| `hajimari` | 1256 | Initializer | Install both assets, treasury and rate. Initialize both clocks at block height and zero the accounting fields. |
| `sync_slot` | 2093 | Entry | Advance the emission clock and return the emitted quantity. |
| `fund_rewards` | 1169 | AssetOps | Advance before crediting the budget. Pay the reward asset from caller to treasury and return the amount. |
| `stake` | 1790 | AssetOps | Check a positive amount, advance, verify the owner or create a position, checkpoint, transfer principal into custody and increase stake. |
| `unstake` | 2472 | AssetOps | Check the owner, amount and clock. Check stake before paying principal to the caller and reducing stake. |
| `claim` | 759 | AssetOps | Check the owner, advance, checkpoint and round down. Pay the claimant from the treasury and deduct only the payment from accrued rewards. |
| `farm_config` | 1070 | Anyone | Return the two asset identifiers, treasury and reward rate. |
| `farm_state` | 1115 | Anyone | Return current slot, last accrual slot, index and the carry share for the total stake. |
| `main` | 1392 | Anyone | Return one. |
| `mirror_position` | 1401 | Anyone | Return a presence flag, stake, accrued and claimed amounts, total stake, budget, distributed rewards and rate. |
| `position_reward_debt` | 1671 | Anyone | Return index and carry debts, or report a missing position. |

## From instruction words to effects

The generated `farmPrograms` theorem in the
[image check](../scripts/check_code_sources.py) requires a matching
farm in the bundle. [CodeFarmImage](SoraSwap/CodeFarmImage.lean)
checks every matching image, the declared entries and their registry
roles. [CodeFarmBlocks](SoraSwap/CodeFarmBlocks.lean) binds 2,684
instruction words starting at word one.
[CodeFarmABI](SoraSwap/CodeFarmABI.lean) checks callable shapes, twelve
scalar and six map fields, storage schemas, numeric constants and
the FarmError declaration and literal.

[CodeFarmMachine](SoraSwap/CodeFarmMachine.lean),
[CodeFarmStep](SoraSwap/CodeFarmStep.lean) and
[CodeFarmServices](SoraSwap/CodeFarmServices.lean) execute symbolic
frames with explicit register, stack, heap, schema and call checks.
A call records its target, argument words and result slot. The caller
can consume the result of a successful child. The
[expected transcripts](SoraSwap/CodeFarmSpec.lean) include reads,
publications, arithmetic operands and rounding modes, calls, writes,
payments, returns and aborts. [CodeFarmTrace](SoraSwap/CodeFarmTrace.lean)
checks them by kernel reduction for every symbolic path.

[CodeFarmQuestions](SoraSwap/CodeFarmQuestions.lean) classifies the
queries on those 65 paths. [CodeFarmSelect](SoraSwap/CodeFarmSelect.lean)
calculates branch conditions from frame inputs.
[CodeFarmReplay](SoraSwap/CodeFarmReplay.lean) proves that changing
unqueried answers cannot change a run.
[CodeFarmGuards.actual](SoraSwap/CodeFarmGuards.lean) recovers the
transcripts using the corresponding host replies.
[CodeFarmPaths](SoraSwap/CodeFarmPaths.lean) constructs valid frame inputs
for 59 paths. Six cases have no such inputs. A later active slot with
positive rate and budget cannot emit zero, even after capping. A zero
remainder with absent carry debt cannot trigger the fractional branch.
The witnesses establish individual frame behavior. They make no claim
that a complete history reaches every frame.

[CodeFarmDecode](SoraSwap/CodeFarmDecode.lean) recognizes the ordered
effects and result registers independently of the selected path.
[CodeFarmPrefix](SoraSwap/CodeFarmPrefix.lean) proves which calls must
come first even when later answers vary. For example, a withdrawal
checks the owner before the slot. A deposit checks the slot first.
The slot helper can stage writes before a later failure and a fresh
stake can stage registration. The caller discards these changes on
failure.

| Helper | Word | Checked result |
| --- | ---: | --- |
| `accrue_position` | 1 | [CodeFarmAccrue](SoraSwap/CodeFarmAccrue.lean) derives the debt checkpoint, including reset of the remainder when the position owns the entire stake. |
| `assert_position_owner` | 519 | [CodeFarmPayment](SoraSwap/CodeFarmPayment.lean) distinguishes missing position and owner mismatch. |
| `carry_share` | 619 | [CodeFarmCarry](SoraSwap/CodeFarmCarry.lean) decodes the zero return or the rounded share of the remainder. |
| `checked_quantity` | 700 | [CodeFarmSlot](SoraSwap/CodeFarmSlot.lean) returns the represented amount or stops on conversion failure. |
| `move_asset_if_needed` | 1602 | [CodeFarmPayment.packet](SoraSwap/CodeFarmPayment.lean) skips zero, rejects a self-transfer and otherwise derives the exact scoped transfer at word 1656. |
| `sync_slot_impl` | 2117 | [CodeFarmSlot.exactSlot](SoraSwap/CodeFarmSlot.lean) proves the clock, budget cap, index increment, basis, remainder and emitted amount. |

## Whole calls and custody

[CodeFarmResize](SoraSwap/CodeFarmResize.lean) handles funding and both
stake changes. [CodeFarmClaim](SoraSwap/CodeFarmClaim.lean) uses the
updated accrued amount and the reward asset tick. An absent definition
stops the call. An available definition without an explicit scale uses
28 decimals. The tick in mantissa units is ten raised to 28 minus the
asset scale. The host enforces transferability of top-ups at that tick.
The [scheduler](SoraSwap/CodeFarmRuntime.lean) processes the calls in
source order and retains the original snapshot if the request fails.
The history records accounting counters, grants, contributions and
payments as auxiliary proof data.

[CodeFarmRefusal](SoraSwap/CodeFarmRefusal.lean) permits a missing
reward definition or refused conversions. When the underlying scale
agrees with the venue, every returned outcome still equals the source
outcome. The committed state after any list of requests agrees with a
source execution of an ordered subsequence. An unavailable result is
distinct from a decoded contract failure.

[CodeFarmStorage](SoraSwap/CodeFarmStorage.lean) checks the ordered
initializer writes, maps named rows to storage and proves that an
unaddressed name retains its data. The host must ensure fresh
initialization. Repeated initialization is rejected by the modeled
deployment gate. The initializer body itself writes the globals on
every invocation. [CodeFarmGate](SoraSwap/CodeFarmGate.lean) checks the
registry and filters attempts through the permission function before
execution. The ledger still checks the transfer grant and balance.

[CodeFarmHistory](SoraSwap/CodeFarmHistory.lean) connects replay to
[FarmRefinement](SoraSwap/FarmRefinement.lean). From a traced snapshot,
an existing position keeps its owner and a different caller cannot
successfully stake, unstake or claim on it. For an approved registry
with the four transfer roots, Lean reconciles the admitted journal,
user wallets, treasury and per-asset supply. The formulas allow the
same asset on both sides of the farm. Treasury coverage at every
prefix is equivalent to a nonnegative [reserve monitor](FARM.md#exact-coverage-over-a-history).
The gate theorem includes prefixes containing permission denials.
No unconditional multi-position solvency claim follows.

## User data and keys

[CodeFarmSigned](SoraSwap/CodeFarmSigned.lean) checks the address,
actor, method and exact arguments decoded from the accepted request.
A claimant signs a position name. The amount depends on execution
height and the current book. [CodeFarmOrigins](SoraSwap/CodeFarmOrigins.lean)
ties the signed bytes, creation time and transaction lifetime to the
earliest relevant browser delivery. Its cutoff theorem accounts for
shared signing keys. [CodeFarmRelease.atRow](SoraSwap/CodeFarmRelease.lean)
replays a paid row against each checked farm image. It reconstructs
the actor, grant, operation and subsequent state. The posted checker
matches a registry name. Recovering the entire recorded entry,
including its plan, also requires membership in the checked registry.

[CodeFarmViews](SoraSwap/CodeFarmViews.lean) decodes all five public
reads and excludes writes and payments. [CodeFarmRead](SoraSwap/CodeFarmRead.lean)
characterizes equality of the returned data. A reader can learn
position balances and debts. Changing only owners does not change
view replies. The storage trace can distinguish an absent carry cell
from an explicit zero even when their return values agree.

[CodeFarmDisclosure](SoraSwap/CodeFarmDisclosure.lean) classifies the
ordered host input publications on every path. The owner comparison
publishes the stored owner and the caller to the host even when they
differ. An observer of those inputs can distinguish owners who give
identical view replies. The move helper also publishes the proposed
payment arguments before ledger admission. These are VM host inputs,
with a different audience from the public view results.

For mixed sessions, [CodeFarmScope](SoraSwap/CodeFarmScope.lean)
specifies the names and possible payers used by a plan. It does not
restrict public access. Two executions must agree on the addressed
records including their owners, farm state, total stake and distributed
rewards. [CodeFarmFunds](SoraSwap/CodeFarmFunds.lean) requires the same
asset availability, possible debit balances and applicable transfer
decisions. [CodeFarmCoupling](SoraSwap/CodeFarmCoupling.lean) and
[CodeFarmSession](SoraSwap/CodeFarmSession.lean) preserve that agreement
through successes and failures. [CodeFarmAdaptive](SoraSwap/CodeFarmAdaptive.lean)
proves equality of reply streams for plans choosing the next call from
prior replies. The observation includes views, failures, return values
and newly committed transfers. Other rows, contributions by payer,
earlier payment logs and unrelated balances can vary.

[CodeFarmOutput](SoraSwap/CodeFarmOutput.lean) scans an entire rendered
stream, including preceding and following chunks. For a fixed renderer
and related inputs, successful releases have equal bytes and satisfy
both exclusion checks. The decision to refuse publication can itself
differ. Coverage depends on supplying all relevant signer profiles,
events, credentials, private texts, encodings and emitted bytes to the
[privacy checks](PRIVACY.md).

## Assumptions and verification

The interpreter is a model of the checked instruction slices. It
relies on faithful host services, canonical typed storage, consistent
snapshots, valid quantities and indices, representable intermediate
arithmetic, stable asset scales, authenticated roles and callers,
isolated frames, sufficient resources and atomic rollback. Slot and
last accrual slot agree at committed snapshots. Stored zero carry may
be omitted. The signed results assume the modeled signing boundary,
coherent directory, correct codecs, accepted history and complete
posting scan. The proof does not verify native VM equivalence,
cryptographic hardness, physical key custody, gas, timing, host
publications outside the observation or a deployed network.

Run `make verify-lean` for the full repository suite. The focused command
is `python3 -B -m unittest discover -s tests -p 'test_code_farm_*.py'`.
The regressions cover [image binding](../tests/test_code_farm_image.py),
[frame witnesses](../tests/test_code_farm_paths.py),
[call order](../tests/test_code_farm_prefix.py),
[commit and rollback](../tests/test_code_farm_commit.py),
[host refusal](../tests/test_code_farm_refusal.py),
[permission filtering](../tests/test_code_farm_gate.py),
[reads](../tests/test_code_farm_views.py),
[host publications](../tests/test_code_farm_disclosure.py),
[storage](../tests/test_code_farm_storage.py),
[signed fields](../tests/test_code_farm_signed.py),
[signer provenance](../tests/test_code_farm_origins.py),
[posted payments](../tests/test_code_farm_release.py) and
[rendered data](../tests/test_code_farm_output.py).
