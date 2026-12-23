<!-- SPDX-License-Identifier: Apache-2.0 -->
# VaultManager from compiled calls to settlement

> These proofs concern a retired image. It was compiled from [manager.ko](baseline/manager.ko), not from
> the [current contract](../contracts/vaults/manager.ko). See [the retained sources](baseline/README.md).

[CodeVaultCommit.posted](SoraSwap/CodeVaultCommit.lean) proves equality
of the result of a compiled vault call and the indexed
[execution model](SoraSwap/CodeVaultIndex.lean). The result includes
the event, complete modeled vault state, ledger and request directory.
Failure leaves the original state in place. This covers the three asset
entrypoints of [VaultManager](baseline/manager.ko).

| Public call | Entry word | Principal instructions | Successful writes |
| --- | ---: | --- | --- |
| `deposit` | 765 | Transfer at 951, mint at 967 | Increase assets and shares by the deposit |
| `request_redeem` | 2197 | Burn at 2419 | Reduce assets and shares, increase pending, store the owner, vault, amount, due height and waiting status, advance the counter and bind the old position |
| `claim_redeem` | 42 | Transfer at 434 | Reduce pending and mark the request paid |

## Image and host model

The generated `vaultPrograms` theorem in the
[image check](../scripts/check_code_sources.py) requires a manager in the
compiled bundle. [CodeVaultImage](SoraSwap/CodeVaultImage.lean) checks every
matching file against the public directory, operation masks and AssetOps
roles. [CodeVaultABI](SoraSwap/CodeVaultABI.lean) checks five callable
shapes, 16 state fields, the KSV1 descriptors, numeric and scalar literals,
and the 22 variants in both the error literal and metadata.

[CodeVaultBlocks](SoraSwap/CodeVaultBlocks.lean) contains 1,681 words.
The six ranges are 1–35 for the existence check, 36–41 for the abort
handler, 42–627 for claim, 765–1140 for deposit, 1607–1716 for the
delay calculation and 2197–2764 for redemption request. The ranges
include cold continuations. Every successful fetch in this program
equals the word at that position in the matching executable.

[CodeVaultMachine](SoraSwap/CodeVaultMachine.lean),
[CodeVaultStep](SoraSwap/CodeVaultStep.lean) and
[CodeVaultServices](SoraSwap/CodeVaultServices.lean) model the instructions
used here. They track registers, call and return addresses, private frames,
option records, state paths, comparisons, intermediate publications, asset
packets and storage writes. A normal return requires a restored frame and
the expected return cells. An abort must supply its table, code and zero
padding. Unsupported steps and fuel exhaustion fail the calculation.

[CodeVaultTrace.exact_run](SoraSwap/CodeVaultTrace.lean) uses kernel
reduction for all 35 alternatives of the path type. It compares the
complete event sequence and exit with [CodeVaultSpec](SoraSwap/CodeVaultSpec.lean).
This includes missing configuration, synchronous and delayed requests,
explicit and default scale descriptors, waiting and ready claims, wrong
owners, duplicate requests and premature claims. Each modeled abort has
zero payment packets and zero storage writes. Some alternatives serve as
checks of error handling and cannot occur in a consistent configuration.

[CodeVaultSelect](SoraSwap/CodeVaultSelect.lean) supplies the branch
outcomes for arbitrary registered vaults from quantities, balances of
outstanding shares, configuration, authenticated account, height and request
records. The scale defaults to 28. A synchronous request is due immediately.
The implicit asynchronous delay is one block. An explicit delay is read
when the shares are burned. The underlying precision test is the floor
round trip in units of 10⁻²⁸.

## Settlement and history

[CodeVaultDecode](SoraSwap/CodeVaultDecode.lean) reads the actual ledger
operands and interprets the storage expressions, including the saved
index used after increment. [CodeVaultPost](SoraSwap/CodeVaultPost.lean)
constructs the proposed state. [CodeVaultBatch](SoraSwap/CodeVaultBatch.lean)
proves that the proposal has exactly the queue of
[VaultJournal](SoraSwap/VaultJournal.lean). Ledger admission is sequential.
The commit requires every operation to succeed, so a refused mint after
a successful transfer leaves no debit or change in the vault totals.

[CodeVaultHistory](SoraSwap/CodeVaultHistory.lean) permits intervening
attempts, ticks, monotone height advances, ordinary share transfers and
authorized delay changes. For a funded vault after a successful burn,
a claim succeeds exactly when the original owner calls, the request is
unpaid, the original deadline has arrived and the host grants that
transfer. The request can mature without a trigger. The ledger models a
payment to custody itself as a self-transfer, which permits surplus.

[CodeVaultLifecycle](SoraSwap/CodeVaultLifecycle.lean) proves which
one-based positions a due trigger visits and which waiting rows become
ready. It visits at most 16 positions, subject to the configured budget
and the end of the directory. It neither changes balances nor deletes
paid requests. [CodeVaultDirectory](SoraSwap/CodeVaultDirectory.lean)
uses one cursor and index across interleaved vaults and projects the same
scan onto each vault. [CodeVaultShared](SoraSwap/CodeVaultShared.lean)
uses the global directory for duplicate detection and looks up the
recorded vault on claim. After payment neither another claim nor reuse
of that ID for a burn can succeed at any later modeled state.

[CodeVaultRegistry](SoraSwap/CodeVaultRegistry.lean) proves uniqueness of
share definitions and absence of backing cycles from an empty registry.
For example, a new vault can hold an older vault's share. It cannot issue
a token that any earlier vault holds as backing. Each link therefore
decreases registration rank. Cross-vault accounting also requires
protection of other vaults' reserves. A sufficient condition uses separate
custody accounts for vaults with the same underlying and excludes the
other custody accounts as callers. Registration alone does not establish
those conditions. The [source check](../scripts/check_vault_execution.py)
pins initialization, registration, delay updates, trigger configuration
and the loop as well as the three asset bodies. The setup and trigger
proofs operate on source projections.

## User data and keys

[CodeVaultApproval.atRow](SoraSwap/CodeVaultApproval.lean) starts from a
row in a vault journal accepted by both the posted-state and shared-signer
checks. It links the exact ordered batch to a unique approval, caller,
decoded request, earliest releasing browser profile and the transaction
and HTTP signature evidence. It reproduces the same event and vault
state at the approved height. The row position still matters if two
payments have equal amounts.

[CodeVaultFootprint](SoraSwap/CodeVaultFootprint.lean) bounds reads,
publications and writes per method. [CodeVaultReceipt](SoraSwap/CodeVaultReceipt.lean)
resolves concrete publications, preserving the symbolic trace and the
proposed payments on refusal. For example, an owner mismatch exposes
both compared accounts to the host even though no payment occurs.
[CodeVaultPrivacy](SoraSwap/CodeVaultPrivacy.lean) proves receipt equality
when the public inputs and encoding agree and the following state agrees.

| Call | State retained for the receipt |
| --- | --- |
| Deposit | None beyond public configuration |
| Request | Total shares and occupancy of that request ID |
| Claim | The selected request, its status and current height |

Changing the signing secret, other customers' records, initial ledger
balances or index order cannot change this receipt under those conditions.
The separate admission bit can reveal whether the ledger accepted the
operation. The receipt contains symbolic storage expressions. Actual
on-chain values, wallet addresses and amounts can be public.

[CodeVaultRelease](SoraSwap/CodeVaultRelease.lean) checks the combined
rendering, including preceding and following chunks. For a passing scan it
proves the existing seed, encoded text and selected sensitive-token
exclusions for covered signers, including both the charged and releasing
profiles. Stable key-file selection and publication premises add the
exported-key and DER exclusions. Coverage of the actual files, sensitive
text list and codecs is required.

## Limits and reproduction

The comparison assumes a consistent snapshot with initialized totals
and complete registered requests, authenticated role checks, accurate
configuration and scale data, valid pointers, faithful host services,
representable arithmetic and atomic effects. It uses the modeled
comparisons, publication semantics and ledger. It does not establish
full IVM equivalence, arbitrary corrupt-storage behavior, scheduling
fairness, cryptographic hardness, OS isolation, side-channel resistance
or protection of omitted outputs. The proofs do not certify a deployment.

Run `make verify-lean` for the library, axiom audit and regressions.
Run `make verify-lean-bytecode` for locally compiled images.
Focused checks cover [image binding](../tests/test_code_vault_image.py),
[mutated words and guards](../tests/test_code_vault_execution.py),
[registry, index and scheduling](../tests/test_code_vault_index.py),
[commit and replay](../tests/test_code_vault_commit.py),
[disclosure](../tests/test_code_vault_release.py),
[source correspondence](../tests/test_vault_execution.py) and
[statement mutations](../tests/test_asset_continuity.py).
