# Several signers in one principal journal

[MultiSigner.lean](SoraSwap/MultiSigner.lean) follows a single ordered
interleaving of [signing observations](SIGNER_TIMELINE.md), credential
exposures and ledger invocations. Each invocation has either no tag or
one key ID and a framed HTTP request. A fixed directory selects the
authority string and contract address resolver for that ID. The signer
population supplies its signing context and request decoder.

## One routing check per occurrence

`Timed` requires a route for each tagged attempt, including rejected
attempts, using only observations preceding that occurrence. The check
uses the selected authority, resolver, entrypoint, attached transaction
signature field and availability of the ideal HTTP signature.
`key_source` requires a previous exposure of this key or a previous
send under this key with the same canonical signing message. Exposing
some other key or disclosing a password alone cannot justify the tag.

For key `k`, `project` removes other keys' invocation tags. It keeps
every observation and every invocation, including other users' calls.
`timed_iff` proves the single mixed check equivalent to the checks on
all these [individual histories](TIMED_HISTORY.md). The equalities
`observations`, `ordered`, `state` and `rows` preserve the observations,
call order, final ledger and journal positions for any input, including
any prefix. `forget` recovers the ordinary asset journal. `rollback`
shows that deleting a rejected batch leaves the ledger and journal
unchanged through any subsequent calls.

## Loss and attribution

`MultiSigner.checked` takes an approved asset plan. Given mapped
invocations and the mixed routing check, it returns the following.

* `Recorded` attributes every committed operation to the plan.
  For a tagged row, `Source` locates the invocation and instruction in
  the mixed history, including the actual intermediate grant and
  successful execution on either side. The journal position distinguishes
  identical rows. The first event supplying the HTTP signature and the
  exact threshold of its availability come from `TimedHistory.Origin`
  on the preserved observation sequence. A later leak cannot replace
  that event.
* Each key has a `Report` with the principal balance equation. For a
  chosen wallet and asset, `outside` sums positive outgoing amounts on
  all untagged rows and all rows tagged to other keys, subtracting each
  row's credit from its debit with a floor of zero. If the opening
  balance exceeds closing balance plus `outside`, `Loss` identifies a
  committed debit under the chosen key in the original journal.
* Add the limits of a list covering every estimated browser request for
  this key to that threshold. If loss still exceeds the bound,
  `Budget` gives the [spending alternatives](SIGNED_BUDGET.md).
  Two distinct successful positive charges in this key's projection
  reuse the same signing message, or a positive charge is located in
  the mixed input. In the latter case it exceeds its own limit or its
  first signature source was a key exposure, a different body with
  equal digest and signing message, or a matching call from another
  route. Refused attempts consume no limit.

## Assumptions

The host supplies a complete interleaving, truthful tags and directory,
faithful contract mapping and atomic admission decisions. A key has
one profile throughout this history. The same secret must retain the
same ID across uses, and different key IDs represent distinct ideal
credentials. The result concerns one execution order. It does not
establish serializability of concurrent implementations.

Wallet indices and signing authorities are independent parameters.
Relating them, decoding limits in ledger units and enforcing replay
protection remain external. The theorem preserves the ideal signature
assumptions and collision alternatives of the signer timeline. It
does not verify cryptographic implementations, network admission,
fees or activity absent from the modeled ledger.

## Offline example

[The kernel fixture](../tests/test_multi_signer.py) starts with a backed
ledger. Alice and Bob share the [body codec](BODY_CODEC.md). Lean checks
the field schema for Bob's stake and recovers the signed fields from its
UTF-8 bytes. Alice's browser payment is refused, then accepted. Bob's payment
requires the resulting vault balance and follows exposure of his key.
Alice's same request commits a second time before her key is exposed.
Lean checks the three journal rows, Bob's loss and Alice's repeated
charge. A separate ordering with only Alice's key and Bob's password
disclosed before Bob's call fails the routing premise even if Bob's
key becomes available later.

```sh
(cd formal && lake build SoraSwap.MultiSigner)
python3 -B -m unittest discover -s tests -p 'test_multi_signer.py' -v
```
