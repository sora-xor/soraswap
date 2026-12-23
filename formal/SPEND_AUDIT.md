# Auditing gross spending from private records

[SpendAudit.lean](SoraSwap/SpendAudit.lean) checks one account and one
asset over a finite history. The auditor chooses a list of credentials,
an independent book of permitted HTTP requests for each credential, and
a maximum principal debit per request in ledger units. The history must
include every relevant invocation, signing release and key exposure.

## Decision

The [routing audit](SIGNER_AUDIT.md) must pass for every tagged attempt,
including attempts that failed. The spending audit applies these further
conditions.

* The selected IDs are distinct. A selected key cannot be exposed anywhere
  in the history, even after its last use. A password exposure alone does
  not count as a key exposure in the symbolic signature model.
* Every outgoing principal movement from this account in this asset has
  a selected tag. An empty selection therefore allows no such debits.
* A committed invocation consumes one permit if its total outgoing
  movement is positive. The charge includes every outgoing transfer and
  burn. Self-transfers contribute zero. Incoming amounts and subsequent
  refunds do not reduce the charge. A refused invocation consumes nothing.
* Each charge must match a permitted request in full and fit its limit.
  For a given credential, signing messages are unique within the permit
  book and within the charge list. Two successful positive charges cannot
  use the same message even when both would individually fit the cap.
* Every release of that signing message for that credential must come
  from a browser delivery of the exact request. Another route or a
  different request with the same signing message fails the check.

For example, one permitted call that pays twice can pass if the sum fits
its limit. Splitting those identical ledger rows between two calls using
the same signed message fails. The audit needs the invocation boundaries
and their order, in addition to the final journal.

## Checked conclusions

`sound` proves an exact balance identity and the following inequality.

```text
opening balance + all incoming value ≤ closing balance + sum of permit limits
```

Each selected credential has its own bound. At every observation cutoff
the modeled observer lacks that key and cannot sign arbitrary messages
under it. For each charged occurrence, `Origin` locates the earliest
release of the signing message within the preceding events, including
the browser submission evidence and the observer's knowledge boundary.
`accept_prefix` proves the same audit passes at every earlier cutoff
using the same permits and limits.

The [asset access checker](../scripts/check_asset_access.py) instantiates
`spendAudit` with the checked contract plan. On mapped histories the
theorem combines these conclusions for every prefix with the committed
instruction evidence from [MultiSigner](MULTI_SIGNER.md).

## What replay needs

`SignerAudit.inputs` keeps the ordered HTTP requests, credential IDs,
browser route flags, key exposure notices and invocations. It omits
password events, detached signing exchanges and browser signing contexts.
`SpendAudit.replay` takes those inputs, the hash functions, field decoders,
directory, opening ledger and permit policy. It has no seed or private
key parameter. `replay_eq` proves equality with the full decision.
`independent` permits different populations and hidden events whenever
these inputs agree, including when the decision is negative.

**Keep replay inputs private.** They contain request bodies, signatures,
account data and host admission functions. The decision reveals one
Boolean per evaluation. The theorem does not bound what repeated queries,
runtime behavior or retained inputs disclose.

The model trusts the completeness of the history, browser labels, tags,
hash and field functions, key identities, resolver, grants, ledger and
the meaning of each permit. It does not authenticate the log, check wire
signatures, derive a spending limit from a payload, enforce a particular
recipient or prevent replay in production. A check for one account and
asset does not cover other pairs, fees or unmodeled effects.

Run `python3 -m unittest discover -s tests -p test_spend_audit.py` for
the synthetic controls. Lean checks the proofs during `make verify-lean`.
