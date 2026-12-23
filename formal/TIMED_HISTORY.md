# Signature availability at each asset invocation

[TimedHistory.lean](SoraSwap/TimedHistory.lean) interleaves signing
observations, credential disclosures and atomic principal invocations.
The same invocation and tag may appear repeatedly. The events preceding
each occurrence determine its own cutoff in the [signer timeline](SIGNER_TIMELINE.md).

## What the host must supply

The host supplies the actual event order and the association between a
tagged invocation and a framed, signed request. The `Timed` premise requires
[SignedHistory.Routed](SoraSwap/SignedHistory.lean) at that invocation's
cutoff. This includes availability of the ideal HTTP signature by then,
the attached transaction signature field, the authority and the resolved
contract entrypoint. It applies to every tag, including tags on failed
attempts. One application of the theorem follows one signer, account and
address resolver. Observations may concern any user. Other invocations
can remain untagged.

The theorem also assumes an approved asset plan, faithful mapping of
invocations to that plan, accurate ledger admission decisions and atomic
execution. It inherits the complete observations, credential identities
and ideal signature assumptions of the signer timeline. A ledger transfer
by itself cannot establish the identity or timing of a signer.

## What Lean proves

`TimedHistory.checked` returns the principal balance equation, a result
for every position in the committed journal, and an explanation of a
balance loss that exceeds all untagged outgoing payments.

* `occurrence` locates the invocation in the original interleaving from
  the complete journal prefix, row and suffix. `Posted` identifies the
  exact intermediate ledger state and the admitted instruction within
  that invocation. `Posted.committed` proves that its whole batch succeeded.
* `rollback` allows a rejected invocation to be removed without changing
  the final ledger or journal, even if its first instructions succeeded.
* `origin` identifies the first event that made the tagged request's
  signature obtainable. The event occurs within the invocation's own
  input prefix. The theorem gives the exact availability threshold for
  every cutoff, including cutoffs after later key disclosures.
* `Recorded` ties these results to every committed position. `Loss` finds
  one tagged operation with a strictly larger debit than credit to the
  affected account, together with its position, successful invocation,
  contract attribution and signature origin.

The proof first derives the full-history tag condition to reuse
[BrowserHistory](SoraSwap/BrowserHistory.lean) for accounting. It then
returns to each invocation's prefix and applies `SignerTimeline.origin`.
The first supplying event alone must satisfy the browser explanation
for the tagged entrypoint. The alternatives are exposure of that key, a
different request body with equal hash and identical signing message,
a matching signed call from another route, or an estimated browser
delivery with the checked authority, application payload, target and
fee evidence. A later leak cannot replace an earlier event in this result.

The earliest available signature need not be the particular copy used
by the caller. A matching request can be replayed. The theorem does
not bind a generic signed payload to a transfer amount, equate the
signer with the debited account, charge network fees or prove admission
by a live chain.

## Offline example

[The kernel test](../tests/test_timed_history.py) uses the synthetic
[cover reserve funding request](SoraSwap/BrowserFunding.lean) and a
one-entry transfer plan. The first request is refused, the retry moves
one whole unit, the key is exposed and the identical invocation repeats
without enough remaining funds. Lean checks the three corresponding
cover outcomes. The strict loss identifies the successful invocation
and recovers the original browser target, argument and quote from its
single preceding signing observation.

A negative control places both the signing observation and key disclosure
after the payment. The final channel accepts the tag, while the
invocation's own cutoff rules it out.

```sh
(cd formal && lake build SoraSwap.TimedHistory)
python3 -B -m unittest discover -s tests -p 'test_timed_history.py' -v
```
