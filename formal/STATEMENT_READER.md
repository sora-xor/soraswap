# Who can read a wallet statement?

[NativeStatementReader.replies](NativeStatementReader.lean) models a local
verifier that releases the [ordered amount rows](WALLET_STATEMENT.md)
for one balance. The verifier holds the audit inputs, a book of issued
tickets and a list of spent nonces. A reader supplies a nonce and a
signature. The verifier supplies the audience, channel and current time.
This is an off-chain Lean interface. No contract, wallet endpoint or
signing command implements this protocol here.

## What a reader sees

| Decision | Reply | Effect on the nonce |
| --- | --- | --- |
| Missing, ambiguous, spent, invalid or out-of-window ticket | `none` | Unchanged |
| Valid grant followed by a failed wallet selection or audit | `none` | Consumed |
| Valid grant for an accepted wallet with no movement | `some []` | Consumed |
| Valid grant for an accepted wallet with movement | `some rows` | Consumed |

For each prefix of attempts, [StatementPermit.granted](SoraSwap/StatementPermit.lean)
characterizes a grant by freshness, exactly one ticket for that nonce
and verification of the signed claim. Even two copies of the same
ticket fail the uniqueness check. The verifier consumes a nonce at
grant time. An invalid attempt cannot consume a fresh ticket.

The caller must carry [spent](NativeStatementTicket.lean) into the next
batch, including after a withheld reply. `afterGrant` proves that no
subsequent request with that nonce can receive rows, even with another
ticket book, signer population or ledger size. A real verifier would
need serialized, durable updates before releasing any response and
protection against rollback. Lean does not implement that storage.

## Concurrent requests and restarts

[StatementCommit](SoraSwap/StatementCommit.lean) splits a read into
signature preparation and an atomic reservation. Workers can prepare
the same request against the same immutable ticket book without
reading the spent flags or the private wallet audit. Reservation
checks the nonce in the current store and the audience, channel and
time in the server context at that step. Two workers may prepare the
same ticket. Only the winner gets a grant, and the losing worker
receives no rows. The `exact` theorem proves that one reservation gives
the same grant and spent set as the serial verifier. Each flag is
indexed by the full 32-byte nonce.

[StatementRecovery](SoraSwap/StatementRecovery.lean) records each job
in reservation order. An interruption before reservation makes no
change and has no place in the serial log. An interruption afterward
can lose the reply. The following [checked examples](SoraSwap/StatementRetry.lean)
use a fresh, valid request to read an idle wallet twice.

| First attempt | Second attempt | Final nonce |
| --- | --- | --- |
| Interrupted before reservation | Returns an empty statement | Spent |
| Interrupted after reservation | Refused | Spent |
| Returns an empty statement | Interrupted after checking the nonce | Spent |

The first two schedules have different outcomes even though the
durable flags agree. This is **at most one release**. There is no
guarantee of delivery. In the model, a lost response occupies a
`none` slot, as does a withheld statement. Separate timeout or error
signals are outside the observation.

[StatementOrder](SoraSwap/StatementOrder.lean) proves the first
eligible attempt wins each initially fresh nonce. Eligibility requires
a unique matching ticket and valid authorization. An earlier invalid
attempt leaves the nonce available. A winner whose wallet audit fails
still excludes later retries. Fix the book, initial spent flags,
server contexts and private read function. Reordering the same
attempts preserves the set of spent nonces, winning tickets and the
number of denials. When all jobs finish, the multiset of replies
also stays the same, including repeated equal amounts.
The particular request that receives a reply can change. Changing
the server time may change eligibility.

For a fixed schedule, equal initial flags and equal public claim lists,
[StatementSchedule.observable](SoraSwap/StatementSchedule.lean) proves
that the final flags and replies coincide exactly when the private reads
agree at every winning job that finishes. The proof requires no such
agreement at failed reservations or lost responses. The adaptive
client theorem below concerns the serial protocol.

The generated [`retryReader`](NativeStatementRecovery.lean) theorem
connects this model to the image-backed wallet audit under `Ready`.
It gives both directions of the release condition, including the
first eligible attempt, the final spent flag and the same `Result`
as the serial reader. The serial index for a reply counts preceding
jobs that reached reservation. The `projection` theorem lets the
[`paymentRows` proof](PATH_COUNTS.md#from-a-quote-to-a-journal) use
that index. The generated `retryIdle` checks the schedules above for
any verified capture on the synthetic network. The `recheck` example also prepares
a signature successfully and refuses it on expiry or a different
channel.

These results assume an atomic check and durable insertion shared
by all workers. Recovery preserves all spent flags and discards
unfinished work. The model checks the consequences of this interface.
It does not implement a database, prove crash safety of a particular
storage engine or cover changes to the ticket book during preparation.

## What the signature covers

[StatementMessage.encode](SoraSwap/StatementMessage.lean) starts with the
UTF-8 bytes of `soraswap:wallet-statement:reader:v1` and a NUL byte.
It appends these fields in order.

1. Network byte count, network bytes and chain discriminant.
2. Opening state commitment, verifier audience, channel and nonce,
   each exactly 32 bytes.
3. Issue time, expiry, account ID, asset definition ID and scope code.
4. The 32-byte public key and 32-byte snapshot identifier.

Integers use minimal unsigned LEB128. Global scope encodes as zero and
dataspace ID `d` as `d + 1`. The IDs come from the native model.
[Ticket recovery](NativeStatementTicket.lean) and framing prove that
the bytes determine the entire base and ticket, even with trailing
bytes. The verifier compares the audience and channel with its own
context and requires `issued ≤ now < expires`.

The [authority check](SoraSwap/StatementAuthority.lean) requires a
canonical, nonidentity public point annihilated by the modeled group
order. It checks a canonical Base64 signature against the complete
claim using the [Ed25519 verification equation](SoraSwap/EdVerify.lean).
The challenge differs from both the transaction signing digest and
the canonical HTTP signing message. A statement grant confers no
permission to spend.

For each positive debit, [NativeStatementDebit](NativeStatementDebit.lean)
links the read signature, transaction signature and HTTP signature
to the same derived public key and to the corresponding operation and
spending bound. Under that derivation premise, acceptance of identical
signature text on two different messages implies a collision in the
[reduced challenges](SoraSwap/SignatureReuse.lean). The proof does
not assume that such collisions are impossible. An idle or credit-only
wallet still needs a valid read signature. It need not have signed a
debit in the reviewed interval.

## Which guarantees need execution evidence?

* **Every release.** `released` is an equivalence on arbitrary review
  inputs. A returned list requires a fresh authorized ticket, exactly
  one plan for the protected account, definition and scope, the same
  enrolled key, the modeled owner, a successful audit and precisely
  the projected rows. It also proves the converse. This statement
  concerns the supplied inputs.
* **Ledger interpretation.** The generated `readerImages` theorem
  additionally assumes `Ready`. This includes linked observations,
  credential coverage, the body decoder, opening balances and scale
  safety, a modeled execution, a matching opening commitment, the
  store size bound and consistent state proofs. Under these premises
  the release is equivalent to a `Result` with the [image, state and
  payment checks](IMAGE_EVIDENCE.md#which-signature-authorized-this-ledger-event)
  and the evidence for each positive debit. `Ready` is a proof
  obligation for the caller. The [`paymentRows` theorem](PATH_COUNTS.md#from-a-quote-to-a-journal)
  also identifies the signed operation at the offset for each credited
  or debited row, with its quoted leg for a TWAMM payment.
  It also binds each batch to the [possible payments](SITE_RECOVERY.md)
  reconstructed from the same request without selecting a source path.
* **Adaptive queries.** `disclosure` compares two reviews with equal
  public claim lists, initial spent state, client, context provider and
  step bound. The client may choose the next request from earlier
  replies. Transcripts coincide exactly when, at every grant reached
  in the first run, both reviews agree on whether to release and, on
  success, on the ordered amounts for that ticket. This also holds
  without `Ready`. [StatementAdaptive.withheld](SoraSwap/StatementAdaptive.lean)
  shows that a client whose all-refused trace never presents a valid
  authorization receives only refusals and leaves the spent list intact.

The challenge fields are public in this comparison. The response can
reveal success, the number and order of movements and every amount.
The theorem concerns only this response channel. In particular, it
does not cover timing, resource use, logs, transport or other access
to the private review. The lower-level `read` and `NativeControlAudit.wallet`
functions are private verifier operations in this model.

The operator must bind the snapshot identifier to one immutable review,
authenticate the network and opening state, issue unique nonces, and
provide a trusted clock, audience and channel binding. The identifier
is opaque and does not commit to the review by itself. The proof
establishes signature verification under supplied keys. Key enrollment,
user intent, cryptographic unforgeability, key custody and deployed
software behavior remain external.

## Reproducing the examples

* `make verify-lean` includes [nativeStatementExample](NativeStatementExample.lean).
  It applies the gate to the funded request example with file and
  inline credentials. The accepted payer sees one debit of 10²⁸
  ledger units. Early, wrong-channel, changed-scope and repeated
  attempts receive no statement. The example also checks withholding
  on missing file input and detected seed echoes. It exercises the
  request audit and wallet projection.
* `make verify-lean-bytecode` adds `readerImages` and
  [idleReader](NativeStatementIdle.lean). For a verified capture on
  the synthetic network of 32 bytes of value 171, the example proves
  `Ready` for an empty interval and gives `[some [], none]` for two
  identical attempts through the full audit. The separate `failure`
  theorem gives `[none, none]` and the same spent nonce for a failed
  capture on that network.

Both [signature](SoraSwap/StatementAuthorityExamples.lean) and
[sequence](SoraSwap/StatementPermitExamples.lean) fixtures use a public
test key. The synthetic network, handles and times carry no deployment
or live account evidence.
