<!-- SPDX-License-Identifier: Apache-2.0 -->
# Cover payments, live policies and user data

> These proofs concern a retired image. It was compiled from [policy_manager.ko](baseline/policy_manager.ko), not from
> the [current contract](../contracts/cover/policy_manager.ko). See [the retained sources](baseline/README.md).

[CodeCoverCommit.exactCall](SoraSwap/CodeCoverCommit.lean) proves
equality of the instruction-derived receipt and the expected receipt
for every call on the five asset routes of the
[policy manager](baseline/policy_manager.ko). A successful
receipt contains the new accounting state, both live indexes, a
single ledger instruction and a typed return value. Rejection yields
no receipt. The theorem assumes a coherent table and an accurate
asset definition. The reserve guarantees also require a sound initial
ledger and policy book.

## Payment routes

The offsets below count words from the start of the text section.
All five methods require `AssetOps`. Word 2055 in the helper at 2002
proposes a scope-zero transfer of the configured settlement asset.
The source and destination must differ.

| Entry | Word | Movement | Successful reply |
| --- | ---: | --- | --- |
| `fund_reserve` | 1252 | Caller to vault, positive amount | Unit |
| `withdraw_surplus` | 7185 | Vault to recipient, owner only, preserving reserved funds | Unit |
| `register_policy` | 5507 | Caller to vault, admitted premium | New policy ID |
| `route_claim` | 6761 | Vault to stored policy owner, on the owner's request | Stored payout |
| `push_claim` | 4271 | Vault to the same owner, at least 7,200 slots after readiness | Stored payout |

[CodeCoverBlocks](SoraSwap/CodeCoverBlocks.lean) and
[CodeCoverABI](SoraSwap/CodeCoverABI.lean) describe 7,265 words, 29
entries, eight internal helpers, 57 state fields, numeric literals
and 45 errors. The shared [source check](../scripts/check_code_sources.py)
constructs `coverPrograms` using [CodeCoverImage](SoraSwap/CodeCoverImage.lean).
The certificate binds those sections to the input bytes and checks
the entry directory, call signatures, state schemas and access roles.
The rest of this proof uses a certified file. The image check covers
more code than the execution theorems.

## From words to receipts

[CodeCoverMachine](SoraSwap/CodeCoverMachine.lean),
[CodeCoverServices](SoraSwap/CodeCoverServices.lean) and
[CodeCoverStep](SoraSwap/CodeCoverStep.lean) execute one symbolic
frame at a time. A call records the target, arguments and return
slot, leaving the callee to be checked separately. The machine checks
frame restoration, valid memory regions, typed reads and writes,
argument counts, host requests and error exits.
[CodeCoverTrace](SoraSwap/CodeCoverTrace.lean) checks all 65 payment
frame paths in [CodeCoverSpec](SoraSwap/CodeCoverSpec.lean) by
kernel reduction. They include rejection branches, explicit precision
and the scale-28 fallback, and both ways of deleting a live policy.

[CodeCoverQuestions](SoraSwap/CodeCoverQuestions.lean) checks that
every recorded branch question is accounted for on each path.
[CodeCoverSelect](SoraSwap/CodeCoverSelect.lean),
[CodeCoverReplay](SoraSwap/CodeCoverReplay.lean) and
[CodeCoverGuards](SoraSwap/CodeCoverGuards.lean) prove that replay
from the actual predicates gives the same transcript. Changes to
unqueried replies cannot change that run.
[CodeCoverDecode](SoraSwap/CodeCoverDecode.lean) checks the entire
successful transcript and an independent projection of its effects.
[CodeCoverInputs](SoraSwap/CodeCoverInputs.lean) and
[CodeCoverRules](SoraSwap/CodeCoverRules.lean) instantiate the
predicates from the caller, policy, configuration, table and balances.

The [runtime](SoraSwap/CodeCoverRuntime.lean) composes successful
frames and applies ledger admission. The accounting refinement
compares the complete optional outcome. It does not assign a single
transaction-level error priority to competing faults. A proposed
payment can precede a failing close, and registration stages the
next ID before proposing payment. Both depend on atomic rollback.
[CodeCoverGate](SoraSwap/CodeCoverGate.lean) separately checks the
route, registry entry and host role decision.

## Reserves and policy history

The registration theorem includes the risk switches, stale window,
range width, term and observation bounds, minimum payout and premium,
payout precision, 64-policy limit and backing before and after the
sale. Both claims require a ready, unpaid policy with positive payout.
They mark the record paid, release the reservation and increment
settled payouts. The delayed caller cannot redirect the funds.

[CodeCoverLive](SoraSwap/CodeCoverLive.lean) proves that the
one-based forward and reverse indexes stay consistent with the book.
A slot below the last position is filled from the tail. In either case the tail
and the removed reverse entry are cleared. The same table supports
[expiry scans](SoraSwap/CoverScan.lean).
[CodeCoverSession](SoraSwap/CodeCoverSession.lean) handles any finite
sequence of attempted payments with changing controls, callers,
heights and permissions. Between payments, observation and expiry use
[CoverExecution](SoraSwap/CoverExecution.lean). From an empty book
and backed balances, reachable states preserve supply, reconcile
live count, outstanding payouts, collected premiums and paid claims,
and cover the outstanding reserve. Paid policies stay terminal.
The origin theorem traces each such payout to a qualifying observation
history under those modeled controls.

## User data and keys

[CodeCoverViews](SoraSwap/CodeCoverViews.lean) checks all twelve
public views across 18 branches, including helper aborts.
[CodeCoverViewsRead](SoraSwap/CodeCoverViewsRead.lean) states exactly
which data determine each reply, even for a reader choosing subsequent
queries from earlier replies. Configuration, reserves, policy terms,
status, observation and scheduling fields are observable. Changing
only the owner identities and unrelated balances leaves these replies
unchanged when the vault balance is fixed.

The storage service can distinguish owners. The direct claim check
publishes the stored policy owner and caller to the VM host, even if
they differ. The withdrawal check similarly exposes the configured
owner and caller. Errors can reveal which condition failed.
[CodeCoverDisclosure](SoraSwap/CodeCoverDisclosure.lean) classifies
frame publications, lookups, service requests and return values.
These properties do not imply anonymity of on-chain payments.

[CodeCoverHistory](SoraSwap/CodeCoverHistory.lean) proves equivalence
of the compiled and accounting scans over posted payment batches.
[CodeCoverSigned](SoraSwap/CodeCoverSigned.lean) ties the submitted
payload to the caller, address and exact arguments. A claim supplies
only the ID. The beneficiary and amount come from the book.
[CodeCoverOrigins](SoraSwap/CodeCoverOrigins.lean) recovers browser
delivery and the earliest availability of the signing message.
[CodeCoverRelease.atRow](SoraSwap/CodeCoverRelease.lean) joins that
evidence to the exact prefix, compiled payment and suffix of the
journal. Restoring the request and replaying with the original ledger
admission returns that receipt if the role is granted. Denying the role
produces no receipt. The host supplies execution height independently
of the signed HTTP timestamp.

The key and password conclusions concern the modeled observer.
For the supplied output chunks, a successful [privacy scan](PRIVACY.md)
also checks the covered signer profiles, listed idle profiles, encodings
and sensitive texts. The stream must include all emitted bytes and the
scan must receive the complete relevant credentials and history.

## Assumptions and checks

The interpreter assumes faithful host operations, isolated frames,
consistent initialized storage, complete rows for existing policies,
accurate account and asset resolution, stable scale, representable
arithmetic, sufficient resources and atomic execution. The mixed history
uses an independent model for oracle reports and expiry. The signed
payment scan needs a consistent starting book and a complete window
without omitted state changes. A claim in that scan must already be
ready in the opening book. The signing proof assumes a coherent
directory, codecs, browser boundary and accepted event log.

These results leave native VM equivalence, scheduler and administrative
execution, oracle truth, cryptographic hardness, physical key custody,
side channels and deployed network behavior outside the proof.

Run `make verify-lean` for the full repository suite. For the focused
checks run `python3 -B -m unittest discover -s tests -p 'test_code_cover_*.py'`.
The regressions cover [image binding](../tests/test_code_cover_image.py),
[transcripts](../tests/test_code_cover_trace.py),
[receipts](../tests/test_code_cover_commit.py),
[live indexes](../tests/test_code_cover_live.py),
[mixed sessions](../tests/test_code_cover_session.py),
[public views](../tests/test_code_cover_views.py),
[host disclosure](../tests/test_code_cover_disclosure.py),
[signed fields](../tests/test_code_cover_signed.py),
[browser origins](../tests/test_code_cover_origins.py) and
[submitted payments](../tests/test_code_cover_release.py).
