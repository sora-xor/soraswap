# Checking every wallet and asset in a signed history

[PrincipalSettlement.advance](SoraSwap/PrincipalSettlement.lean) is an offline Lean check. It takes one starting checkpoint, the ordered history of observations and invocations, and one capture for each successful nonempty invocation. It also takes the network, source model, local signer inputs and confidential values to protect. Success returns the closing ledger, the updated list of used transaction stamps and the unused approval tickets. Any failed check returns `none`.

## What one approval buys

[PrincipalLimits](SoraSwap/PrincipalLimits.lean) identifies a ticket by verification key and the entire canonical request. A second profile sharing the key cannot spend the same ticket. A missing limit is zero. Duplicate tickets and duplicate limits within a ticket fail validation, including unused entries. Amounts are natural numbers in the ledger's units.

| Operation | Limits charged per asset |
| --- | --- |
| Transfer | Full quantity against the source account, including a transfer to itself |
| Burn | Full quantity against both the source account and the burn limit |
| Mint | Full quantity against the mint limit |
| Registration | One unit against the registration limit |

The check sums repeated charges before comparing them to the limit. A transfer of seven followed by a refund of seven requires seven units of debit allowance on **each** source. Incoming credits do not restore spending authority. A successful batch consumes the entire ticket. A failed or empty invocation contributes no batch, ticket use or transaction stamp. The audit still checks observed sends and exposures.

[TicketLedger.exactRun](SoraSwap/TicketLedger.lean) characterizes success by a complete assignment of tickets to the ordered committed batches. The unused tickets are exactly the original entries with unmatched identities, in their original order. [PrincipalTotals](SoraSwap/PrincipalTotals.lean) proves the following equality separately for every limit, including combinations of accounts and assets absent from the book.

```text
opening allowance = actual gross charges
                  + unused portion of consumed tickets
                  + remaining allowance
```

The wallet, supply and registration theorems use the actual committed journal. An account with no debit allowance for an asset closes with its opening balance plus all incoming credits for that asset. These bounds alone cannot determine the intended recipient or order of operations.

## Tracing each payment

The generated `principalAudit` theorem uses the exact ordered list returned by a supplied permit function. [PrincipalAudit](SoraSwap/PrincipalAudit.lean) checks the earlier browser delivery and its request, the signer, every operation in the batch and the ticket that was removed. Its receipts are indexed by the call's position, so repeated equal instructions stay distinguishable.

The generated `principalSettlement` theorem instantiates the stronger check with the repository's entry inventory, source paths, ABI and helper bindings. It applies to mapped histories with the modeled body decoder. For each successful nonempty call it connects the following evidence.

* [PrincipalSource](SoraSwap/PrincipalSource.lean) recovers the typed request and checks the source rule, operation order, operands and call location. The effect policy predicts the operations from the request and source evidence. [PrincipalReplay](SoraSwap/PrincipalReplay.lean) reconstructs the closing ledger and remaining tickets from the ordered pairs of profile identifiers and complete requests, verification keys, source inputs, opening ledger and ticket book. Those requests include the full body. Store them and the tickets as sensitive records.
* [PrincipalCheckpoint](SoraSwap/PrincipalCheckpoint.lean) matches the capture at that exact committed position. It records the verification key and signed transaction digest. A replay with a different HTTP envelope still fails when the native stamp has been used.
* [PrincipalFrame](SoraSwap/PrincipalFrame.lean) matches the earlier browser event to the capture's body, network, authority, target, payload, public key, timestamp and nonce. It verifies signature evidence for the inner transaction and the outer request. It allows separate valid HTTP signatures over the same message.
* [PrincipalPrivacy](SoraSwap/PrincipalPrivacy.lean) checks the full selection of protected users and strings across signed call submissions. It checks the private Basic input separately. See the [privacy boundary](PRIVACY.md#cross-profile-checks-for-asset-payments).

Each prefix has its own verified checkpoint. Split captures at the number of posted batches in the prefix. [PrincipalCheckpoint.joined](SoraSwap/PrincipalCheckpoint.lean) proves that the two consecutive checkpoint transitions equal one combined transition. The complete history must still pass the disclosure and prior-authorization checks together. A later exposure can invalidate an earlier privacy claim.

## Native events and responses

[PrincipalRelease](C10PrincipalRelease.lean) composes the check with the serialized C10 release model for the pinned Taira network. It uses the same ordered attempts, captures, starting balances and used stamps as the serial check. It requires the selected credentials to cover the additional idle profiles and confidential strings from the supplied rows. It also checks the HTTP body digest against the Lean SHA-256 implementation, enforces the input length bounds of both digest models and uses the modeled Ed25519 public key derivation. The release returns only the original screened response bytes and the new checkpoint.

[PrincipalEvent](C10PrincipalEvent.lean) assumes a consecutive trace connecting the compiled evidence, native store and submitted calls. The `atOperation` and `atEvent` theorems relate positions in both directions, including the batch offset, native balance and supply transition, exact authorization, signature evidence, consumed ticket and reserved stamp. Each mapped native debit is bounded by the ticket's limit for that account and asset. The owner rule applies to accounts selected by the protection policy. The `exchange` theorem also covers fragments of the aggregated native reply for users enrolled on another row.

The event result covers entries tagged as principal. It does not place asset tickets on auxiliary handler events such as fees. The [denial fixture](C10PrincipalDenial.lean) proves that a denied untagged attempt can return an empty response with the prior stamp and ticket intact. It also checks refusal on a different network or duplicate ticket. The positive [cover example](C10PrincipalPayment.lean) uses a separate synthetic network. Its kernel proofs establish the native checkpoint and offline reconstruction. The combined checker is exercised with executable assertions, and the kernel theorem for its full result assumes success of that check.

## Server profiles and settlements

[ProfileHistory.review](SoraSwap/ProfileHistory.lean) permits distinct Basic pairs for different environments. For each modeled contract submission, the requested environment must select the observed signing key and the exact optional joined Basic input. The check includes the initial and rechecked payloads, the submitted body, the URL and its two decoded forms, and the Accept header. A successful review implies the original per-signer check. The `atCall` theorem ties the all-profile result to the same ticket and earlier browser delivery as the ledger receipt.

[SettlementPrivacy](SoraSwap/SettlementPrivacy.lean) keeps the principal key, file and confidential string checks common to both policies. The fixed policy is exactly the original check with a single configured login for any private Basic input. The server policy validates all registered login pairs. Each signed call must use its environment’s signing key and exact optional Basic input. Distinct environments can share a signing key and use different logins. The joined bytes and the reconstructed Basic header each identify a unique valid pair. A pair alone does not identify an environment.

[ProfileSettlement.advance](SoraSwap/ProfileSettlement.lean) combines the server policy with the source replay, tickets and checkpoint checks. The generated `profileSettlement` theorem covers every accepted prefix of the supplied history. [ProfileEvent.release](C10ProfileEvent.lean) also checks the public request fields together, the [seven output streams](C10ProfileOutputs.lean) separately and the requests followed by each stream. If this local review fails, `applyReview` keeps the starting checkpoint and returns no reply, even if only a cross-boundary password match caused the rejection. An accepted zero-length reply is a separate result.

These checks depend on the [complete server registry](PRIVACY.md#server-profiles), accurate field captures and a stable mapping throughout the audited interval. A failed local check cannot roll back a posted transfer. Applications should reconcile the transaction status before retrying.

## Assumptions and verification

Tickets must be independently authorized for the accounts they charge. The host must supply an authentic latest checkpoint and persist all three components atomically with one serialized writer. The ledger, account and asset resolution, grants, call tags, branch choices, state and quote inputs, signing observations and event order must represent the actual execution. The general settlement model uses the supplied HTTP hashing and key derivation functions. The C10 release adds the concrete checks described above. Source inventory and receipt checks do not establish the authenticity of the inputs. In particular, the proofs do not show that every possible compiled execution emits the recorded history, that a user's informed consent follows from a signature, or that a compromised device keeps secrets.

From the repository root, build with `(cd formal && lake build SoraSwap && lake env lean -DwarningAsError=true Audit.lean)`. Run `python3 -B scripts/check_asset_access.py` for the generated source specializations and `python3 -B -m unittest discover -s tests -p 'test_principal_limits.py'` for synthetic regression cases. Run `python3 -B -m unittest discover -s tests -p 'test_settlement_privacy.py'` for the shared signer and distinct login cases. The C10 examples and native event proof are checked separately by the [publication workflow](CODE_C10.md#tickets-for-native-events). No real keys or live payments are needed.
