# Signing and disclosure over time

[SignerTimeline.lean](SoraSwap/SignerTimeline.lean) constructs an observer
from one ordered list of signings and credential exposures. At cutoff
`i`, the observer has seen the first `i` events. Cutoff zero starts empty.
The observer can retain and combine earlier observations across users.

The timeline filters sends and transaction-only releases separately for
each profile index to build the [browser history](SoraSwap/BrowserSubmission.lean).
A send can be a successful estimated browser submission, another signed
call or other HTTP traffic. Record a detached transaction separately if
its signature becomes available before the HTTP request or if that
request never happens. Repeating it with the later send does not change
its first release. Key and password exposures are distinct events.

## What the observer can derive

The theorems in `SoraSwap.SignerTimeline` use the existing
[ideal multiuser model](SoraSwap/SignerIsolation.lean).

| Theorem | Result |
| --- | --- |
| `credentials` | At every cutoff a key or password is obtainable exactly when its own exposure occurs in that prefix. |
| `arbitrary` | The observer can sign every message under a key exactly when that key has been exposed. The empty message witnesses the difference because neither modeled protocol signs it. |
| `signature` | A particular signature is obtainable exactly when some event exposes its key or releases that key's signature over the message. For browser sends, [BrowserKnowledge](SoraSwap/BrowserKnowledge.lean) reconstructs the messages from public inputs. |
| `retain`, `monotone`, `future` | Knowledge persists as the observer sees more events. Changing an arbitrary suffix leaves earlier observations unchanged, including nested pairs from different users. |
| `first` | For a signature obtainable at cutoff `i`, there is an event at a zero-based position `n < i` that supplies it. At every cutoff `j`, the signature is obtainable exactly when `n < j`. |
| `request` | A valid framed HTTP signature requires exposure of its key or an HTTP event with an identical canonical signing message under that key. A detached transaction alone cannot supply it. |

## Origin at the first release

For a valid call carrying a transaction signature, `origin` applies
`BrowserSubmission.origin` to the first supplying event in isolation.
That event must expose the key, involve distinct bodies with the same
hash and canonical signing message, or be the matching call. Matching
calls supply the existing signing evidence. For an estimated browser
delivery the proof also recovers the browser checks, including the
quoted fee. A later request with the same signature cannot take the
place of that first event.

For a 32-byte transaction digest, `transaction` recovers either a key
exposure or a specific exchange from the first event. The latter case
includes account, network, key, fee, intent and pre-signing expiry checks
from [Protocol](SoraSwap/Protocol.lean). Distinct payloads with equal
signing digests remain possible.

These are statements about the earliest availability of a symbolic
signature. They do not identify which copy was later presented, who
used a leaked key, or whether a request succeeded on chain. A later
leak permits new signatures, including ones with old timestamps. The
timeline must supply the actual observation order independently of
timestamps in the signed messages.

## Profiles sharing a signing key

[SharedObserver](SoraSwap/SharedObserver.lean) keeps each profile's
context and pools keys and signatures across indices with the same
signing secret. At any cutoff, the observer knows the key and can
sign arbitrary messages exactly when that prefix contains an exposure
under one of those indices. Passwords still require their own exposure.
`distinct` recovers the original key and signature results if all uses
and exposures of that secret in the prefix have the target index.

`first_request` finds the first exposure or HTTP send supplying the
signature across those profiles. It compares signed bytes using each
profile's own hash function. For a submitted call, `origin` keeps
disagreement on the body's hash or decoded signature field as possible
explanations alongside the earlier collision and call cases.
`transaction` recovers the first contributing profile's exchange or
exposure for a 32-byte digest.

The optional [SharedCheck](SoraSwap/SharedCheck.lean) groups profiles
by public verification key. For each committed nonempty batch it requires
a tag and rejects signing key exposure at any index in the group anywhere
in the history. Every HTTP release in the group with the same signed
bytes must be a browser delivery of the exact request. Neither the request
nor the signed message may occur twice in posted batches under that key.
Failed and empty invocations consume neither. By `join`, combining two
accepted histories requires checking each side's releases and exposures
against the other's postings and ruling out repeats across the boundary.

[SharedSafety](SoraSwap/SharedSafety.lean) combines this check with
[EffectAudit](EFFECT_AUDIT.md), which still requires a timely release
at the tagged index and the exact permitted operations. The
`Coherent` condition compares profiles that appear in an HTTP release
or a key exposure anywhere in the history. Among those profiles, equal
secrets must have equal verification keys. Under that condition,
`atCall` gives the earliest matching browser delivery before the call,
possibly at another index. The key
remains unavailable at every cutoff. Equal verification keys need not
imply equal secrets, so the check can reject unrelated profiles.

A globally consistent directory implies `Coherent` for every history.
The [finite example](SoraSwap/CredentialExamples.lean) shows the reverse
need not hold. Two unused indices disagree and the active indices
still satisfy the condition. The [credential check](PRIVACY.md#checking-all-credentials)
derives the local condition by checking every actual release and
excluding key exposures. Detached signatures have their own message
domain. The stronger check verifies their profile bindings too.

### Combining interval summaries

[SharedStream](SoraSwap/SharedStream.lean) proves that combining the
summaries of consecutive intervals gives exactly the shared-key
preflight decision for their concatenation. The merge compares each
side's observations with the other side's payments and checks for
duplicate requests and duplicate signed messages. This includes a later
disclosure in an interval with no payments.

The Boolean preflight result is unchanged if the summaries arrive out
of order, provided each was computed from its correct opening ledger.
Ledger execution, the first release and the output records still depend
on chronological order. [SharedSeries](SoraSwap/SharedSeries.lean)
keeps the tagged browser delivery in the local prefix and finds the
earliest matching release across the full prefix. The [cursor](PRIVACY.md#resuming-a-private-audit)
retains sensitive evidence for these comparisons.

[LabelProjection](SoraSwap/LabelProjection.lean) assigns distinct tags
to verification keys, signed bytes and requests before numbering them.
Preserving equality separately for requests and signed bytes matters.
The [synthetic examples](SoraSwap/LabelExamples.lean) include two
different requests with the same signed bytes under a deliberately
length-only hash. [The corresponding SHA-256 example](SoraSwap/SharedCheckExamples.lean)
proves that the two selected one-byte bodies have different digests.
A constant label can produce either incorrect decision. The
[private dictionary](PRIVACY.md#what-the-numeric-cursor-reveals)
preserves the comparisons without assuming that a digest identifies a
unique request.

### Distinct sends for committed calls

[PrivateReplay](SoraSwap/PrivateReplay.lean) uses two indices. The
invocation index counts all steps. The send index counts signer
observations, including exposures and detached signatures. A release
must agree on the request, signed message and keys. Every successful
call with at least one ledger operation has a matching earlier browser
send. Two such calls cannot use the same send position. The later call
would reintroduce the earlier request under the same verification key,
which the shared-key check rules out.

[PrivateCount](SoraSwap/PrivateCount.lean) assigns distinct indices to
the successful nonempty calls. For every prefix starting at the opening
ledger, the number of these calls is at most the number of browser
sends in that prefix. Only browser sends contribute to this count.
Several operations within one call still count as one call. Starting
the count halfway through the history would miss earlier releases
that can fund later calls.

The [payment proof](EFFECT_AUDIT.md#which-signer-read-authorized-a-payment)
applies both results to a passing audit. A count alone cannot prove
authorization. Two copies of the same request increase the send count
without granting a second payment.

## Assumptions and offline example

For the original observer, record every use of one secret under one
index across accounts, applications and environments. For the shared
observer, include every profile that uses it. Both models use a single
password index for a shared password. The model fixes each signer's
context and shares the transaction hash algorithm across the population.
It assumes a complete timeline, including earlier exposures and any
additional releases. It inherits the signing and decoding assumptions
of the underlying models.

The observer knows all ordinary bytes. These results do not cover
guessing, copies in ordinary fields, side channels or the cryptographic
security of actual signature algorithms. A password disclosure does
not itself generate a signature. If it enables a new use of a signer,
that use must appear in the timeline.

[The kernel test](../tests/test_signer_timeline.py) interleaves a second
user's request, password exposure, detached signing, exposure of the
other key, the estimated browser call, a replay under another
classification, and eventual exposure of the target key. It recovers
the transaction checks at event 3 and the HTTP delivery at event 5.
The observer can combine other leaked credentials with the transaction
signature before the HTTP send. Arbitrary signing under the target key
becomes available only at event 7.

```sh
(cd formal && lake build SoraSwap.SignerTimeline SoraSwap.SharedBudgetExamples)
python3 -B -m unittest discover -s tests -p 'test_signer_timeline.py' -v
```
