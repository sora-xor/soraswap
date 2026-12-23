# Checking one signer without publishing the history

[SignerAudit.lean](SoraSwap/SignerAudit.lean) defines a finite checker for
the routing and signature timing premise of [MultiSigner](MULTI_SIGNER.md).
The input is a modeled history supplied to Lean. No production data is
collected or logged.

## Decisions

`accept users xs` returns one Boolean. It enumerates the distinct keys on
invocation tags in the history. For each tagged attempt, including refused
batches, it checks the following facts.

* The request uses the contract call path and has a signature field.
* The authority matches the key's configured account. Resolving the
  contract address and appending the method gives the invoked root.
* Before that attempt, the ideal observer has seen a matching HTTP signing
  message under the same key or has learned that key. An earlier release
  may be reused. Later exposure cannot justify an earlier attempt.

`accept_iff` proves exact equivalence with the quantified condition over
all splits of the history. The proof uses the [signer timeline](SIGNER_TIMELINE.md)
to exclude detached transaction signatures as a source for a framed HTTP
message. `scripts/check_asset_access.py` applies `SignerAudit.checked` to the
generated asset plan. Success plus the call mapping gives the original
instruction-level evidence and the [joint charge bound](JOINT_BUDGET.md).

**Acceptance does not establish consent.** A leaked key can make a check
succeed. Reuse, exposure, collisions and other signing routes remain explicit
in the spending theorem. An untagged invocation has no routing condition.
An empty history or a history with no tags passes this check. The checker
assumes faithful tags, key identities, field decoders, hashing and complete
ordering. It does not parse a wire request, validate a cryptographic
signature, check HTTP method policy, enforce a nonce, infer ownership or
interpret authorized amounts.

## Disclosure

`filter_replay` preserves the replay decision when the host filters out
releases and exposure notices for keys unused by any invocation in the
complete input. Every invocation remains, including failed attempts.
[Compact ledger replay](PRIVACY.md#compact-ledger-replay) extends the
result through permit checks and ledger reconstruction.

`report users k xs` gives a list of Boolean results. It reveals how many
tagged attempts that credential made, their order and which passed.
`length` proves the exact count. `independent` proves that changing
foreign releases, foreign exposures, passwords, detached signatures and
untagged or other-key calls cannot affect a key's report when its own HTTP
releases, key exposures and tagged invocations remain the same in order.
This covers both accepted and rejected histories.

For accepted histories, `same_accepted` permits even the population,
keys, request bodies, accounts, ledger sizes and signing events to vary.
Equal attempt counts suffice for equal reports. The checker's private
intermediate values include signing messages. The theorems concern return
values only. They do not cover side channels, retained process memory or
disclosures by other software.

Run `python3 -m unittest discover -s tests -p test_signer_audit.py`.
The fixture verifies one mixed history, failed routing, omitted signatures,
wrong call paths and exposures on either side of a retry.
