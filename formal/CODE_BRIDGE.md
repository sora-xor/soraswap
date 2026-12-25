<!-- SPDX-License-Identifier: Apache-2.0 -->
# Local bridge payments and receipts

The three asset methods in [SccpBridge](../contracts/bridge/sccp_bridge.ko)
can transfer, mint or burn funds. The proofs connect their compiled
instructions to the local [settlement](SoraSwap/Settlement.lean) and
[listing](SoraSwap/BridgeCustody.lean) models.

| Method | Entry word | Successful effect |
| --- | ---: | --- |
| `register_bridge_asset` | 3560 | Register a fresh asset key with the caller as registrant. Transfer a positive fee to the treasury unless it is the caller. Record the configured fee in every case. |
| `lock_to_remote` | 2263 | For a local asset, transfer to the route vault and increase the key's reserve. For a foreign asset, burn the sender's units. Record the outbound ID and return the route's previous nonce. |
| `finalize_inbound` | 1676 | Require the proof authority and an unused message. Release available local reserves or mint the foreign representation. A local release to the vault retires the lock without a ledger payment. Mark the message consumed. |

All three check their guards before committing. Listing requires an
enabled registry, a nonnegative home domain and decimals from 0 to 28.
A settlement needs an enabled, registered route, an unpaused asset and
a positive quantity. A failed guard or rejected ledger operation leaves
the original state intact. An incoming message ID and an outgoing
transfer ID occupy separate namespaces.

## From words to effects

1. [The generator](../scripts/check_code_sources.py) emits `bridgePrograms`
   for the local compiled subject. [CodeBridgeImage](SoraSwap/CodeBridgeImage.lean)
   requires at least one bridge, checks every matching image and binds
   the three public methods to their entry addresses, masks and AssetOps
   grants. [CodeBridgeBlocks](SoraSwap/CodeBridgeBlocks.lean) checks
   1,661 words, including helper calls and the trap. The principal
   sites are word 3263 for transfer, 2013 for mint and 2694 for burn.
   [CodeBridgeABI](SoraSwap/CodeBridgeABI.lean) checks 14 callable
   shapes, 25 state fields, numeric literals and the 30 error declarations.
2. [CodeBridgeMachine](SoraSwap/CodeBridgeMachine.lean),
   [CodeBridgeServices](SoraSwap/CodeBridgeServices.lean) and
   [CodeBridgeStep](SoraSwap/CodeBridgeStep.lean) interpret the relevant
   instruction subset with symbolic input cells, stack slots, return
   addresses and host operations. [CodeBridgeTrace](SoraSwap/CodeBridgeTrace.lean)
   proves the ordered [CodeBridgeSpec](SoraSwap/CodeBridgeSpec.lean)
   trace for each of 91 paths, with a bound of 1,200 interpreter steps.
   This bound is independent of network gas costs.
3. [CodeBridgeSelect](SoraSwap/CodeBridgeSelect.lean) chooses a path.
   [CodeBridgeGuards](SoraSwap/CodeBridgeGuards.lean) computes the
   individual lookup and comparison replies from typed inputs.
   [CodeBridgeDeterminism](SoraSwap/CodeBridgeDeterminism.lean) proves
   that two different paths for a method disagree on a reply along
   their common prefix. The selected path answers every reached query.
   Optional maps may store their default explicitly or omit it.
4. [CodeBridgeDecode](SoraSwap/CodeBridgeDecode.lean) resolves the
   operation, arguments and transfer scope. [CodeBridgeStore](SoraSwap/CodeBridgeStore.lean)
   decodes the ordered writes and return value.
   [CodeBridgePost](SoraSwap/CodeBridgePost.lean) and
   [CodeBridgePlan](SoraSwap/CodeBridgePlan.lean) relate them to
   the proposed state update. [CodeBridgeListing](SoraSwap/CodeBridgeListing.lean)
   and [CodeBridgeCommit](SoraSwap/CodeBridgeCommit.lean) apply ledger
   admission and prove equality with the local models on success and failure.

## Histories and custody

[CodeBridgeBatch](SoraSwap/CodeBridgeBatch.lean) runs a list of attempts
on the checked image. [CodeBridgeHistory](SoraSwap/CodeBridgeHistory.lean)
identifies the original attempt for each success, including its controls
and admission policy. With fixed route bindings, successful sends are
numbered consecutively on each route. A later attempt with the same ID
and direction fails even after a route change or proof authority rotation.

For a backed initial ledger the balance of every account plus its debits
equals its opening balance plus credits. For each asset the ending supply
plus burns equals opening supply plus mints. For each key the ending
reserve plus local releases equals opening reserve plus local locks.
Every prefix leading to a local release has enough recorded custody.

The shared-vault equation requires a complete group of distinct local
keys for that asset and vault, with no outbound spend of that asset by
the vault itself. It counts inbound credits to the vault, including
retirements that reduce the allocation without moving the balance.
[CodeBridgeScale](SoraSwap/CodeBridgeScale.lean) characterizes checked
ledger acceptance given safe initial quantities. It verifies the scale
of the actual payment and preservation of ledger limits. Packet-free
retirements still require representable storage arithmetic.

## User data and keys

[CodeBridgeApproval](SoraSwap/CodeBridgeApproval.lean) replays each
nonempty approved batch in a checked [journal](SoraSwap/BridgePosted.lean).
[CodeBridgeSigned](SoraSwap/CodeBridgeSigned.lean) recovers the actor,
method and arguments from the signed body and the browser preparation.
It relates the amount to the unique posted operation and tracks the
resulting listing, transfer or consumed message through the remaining
history. This requires the checked directory, body codec, approvals,
fixed resolution and journal scan. Outside the checked trace, equality
of signed messages leaves a possible body hash collision. A fee exemption
or retirement produces no paid journal row.

[CodeBridgeFootprint](SoraSwap/CodeBridgeFootprint.lean) bounds storage
keys and published cells and checks the exact order of successful writes.
An abort emits neither payment nor write.
[CodeBridgeReceipt](SoraSwap/CodeBridgeReceipt.lean) observes the symbolic
trace, concrete publications including error table references, proposed
payment and return value. The admission bit is observed separately.

[CodeBridgePrivacy](SoraSwap/CodeBridgePrivacy.lean) proves that reproducing
the receipt needs only the relevant storage projection along with the
same public configuration, input and representation of defaults. For a
prior listing or outbound ID, only occupancy matters.
[CodeBridgeSession](SoraSwap/CodeBridgeSession.lean) preserves agreement
on the permitted storage rows when the admission decisions agree.
[CodeBridgeAdaptive](SoraSwap/CodeBridgeAdaptive.lean) extends this to
finite callers that choose the next request from the previous receipt.
Two such runs have equal transcripts exactly when their admission bits
agree. The ledger, admission policy and out-of-scope rows may differ.
This result concerns these calls and observations. Public queries,
on-chain records, timing and unmodeled logs may disclose other values.

[CodeBridgeRelease](SoraSwap/CodeBridgeRelease.lean) checks the complete
rendered output, including adjacent bytes, before release. The signer
and earliest browser profile can differ. The proof uses credential
coverage for active and declared idle profiles, the specified codecs
and complete sensitive text inputs. It covers modeled key forms and
raw and escape-decoded output under the signing and file assumptions.
It cannot establish that an external renderer supplied every stream,
or that keys are secure in process memory or on a device.

## Native settlement boundary

[BridgeReconciliation](SoraSwap/BridgeReconciliation.lean) builds under
both pinned Lean versions. For an authenticated positive native release
and a successful local XOR inbound for the same burn,
[NativeSettlement.reconciled](NativeSettlement.lean) equates the test
with a single payer **and** an exact amount match in ledger units, including
the native fee component. It assumes that the burn's native route pays XOR.
The test compares numbers and does not see the native asset, and Iroha's
KUSD route uses the same path. [CodeBridgeReconcile](SoraSwap/CodeBridgeReconcile.lean)
runs the comparison on the decoded proposal and committed local state.
It also requires the supplied message and asset IDs to match. Those IDs are
the contract's own. The [registry review](BRIDGE_REGISTRY.md#vault-coverage-at-every-step)
compares them with the native asset. A passing
comparison leaves the ledger unchanged, consumes the ID and retires
exactly the supplied units. A paid local journal row cannot pass.

[CodeBridgeRetirement](SoraSwap/CodeBridgeRetirement.lean) lifts the
comparison to an ordered batch and every prefix. The generated
`bridgeRetirements` theorem requires the full comparison's
`CodeBridgeImage.Bundle` certificate. The current
[C10 control and ticket proofs](CODE_C10.md#bridge-retirement-path)
use the C10 decoder separately. A successful C10 check does not supply
the full comparison's V1 image certificate.

The [vault review](BRIDGE_REGISTRY.md#vault-coverage-at-every-step)
checks the entire sequence of supplied transition boundaries. It rejects
a route that does not pay the registry's XOR. It relates the gross debit
of the exact escrow key to the reserve decrease, then
reconstructs a ledger for subsequent signed operations. Its indexed
C10 counterpart requires the same initial book and ordered batch.

This is an evidence check. Native SCCP still pays from its own route
escrow. A governed association of the burn, asset and message and atomic
enforcement across both payers remain release blockers.

## Reproduction and limits

Run `make verify-lean` for the models and tests, and
`make verify-lean-bytecode` to rebuild the local image evidence. The
[registry proofs](BRIDGE_REGISTRY.md) cover the separate control plane.
The compiled asset proofs assume complete registered route, asset, owner
and vault bindings, authenticated controls and callers, canonical names,
representable quantities and nonces, sufficient resources, faithful host
services and atomic ledger and storage commits. The proof authority
remains responsible for remote facts and canonical message IDs.

The regression suites cover [image mutations](../tests/test_code_bridge_image.py),
[host replies](../tests/test_code_bridge_guards.py),
[execution and rollback](../tests/test_code_bridge_commit.py),
[histories](../tests/test_code_bridge_history.py),
[signed fields](../tests/test_code_bridge_signed.py),
[reconciliation and output](../tests/test_code_bridge_release.py) and
[adaptive calls](../tests/test_code_bridge_adaptive.py).
The [continuity gate](../scripts/check_asset_continuity.py) pins the
reviewed definitions and theorem statements.
