# What a rejected transaction can cost

A failed contract call can still cost its signer money. Iroha discards
the business changes, resolves any governance penalties, and can open a
fresh transaction for execution fees. **The opening balance here is the
balance immediately before that fee attempt.** A rejected registration
does not repeat its SoraFS storage transfer in this step. See the
[successful path](TRANSACTION_FEES.md) for storage pricing.

## Worked example

The [kernel-checked example](SoraSwap/RejectionCases.lean) uses a single
asset. Its direct meter records 20 gas. Recording the authority controller
costs 100 gas. Seven subsequent units of callback work count toward the
block, outside the closed meter. The gas rate is two units per gas. The
Nexus schedule charges one unit plus one per byte for 512 bytes.

| Outcome | Payer | Gas recipient | Supply | Nexus receipt |
| --- | ---: | ---: | ---: | ---: |
| Opening ledger | 2,000 | 0 | 2,000 | Absent |
| Charged rejection | 1,247 | 240 | 1,487 | 513 |
| Burn denied after staging the transfer | 2,000 | 0 | 2,000 | Absent |
| Success-only exemption applied to a failed call | 1,487 | 0 | 1,487 | 513 |
| Gas alone with a zero Nexus schedule | 1,760 | 240 | 2,000 | Absent |

An absent receipt alone cannot establish that a rejection was free.
The real input identities, policy, metering and frame lengths have to
be obtained separately. This example uses synthetic values.

## Evidence for a debit

1. [Meter](SoraSwap/RejectionMeter.lean) and [source](SoraSwap/RejectionSource.lean)
   distinguish no work from a recorded zero-gas attempt. Only the latter
   can incur the base and byte charges. The closed meter ignores subsequent
   events. Block accounting and fee eligibility are separate. For example,
   an effect limit can suppress the fee while the block still counts work.
2. [Pricing](SoraSwap/RejectionPrice.lean) checks the sum of direct and
   controller gas for overflow. A success-only exemption suppresses
   the gas transfer on failure. The Nexus fee still uses the captured
   schedule. Unpayable Nexus settlement under that exemption keeps the
   original reason. Local deferral produces no final decision.
3. [Writes](SoraSwap/RejectionWrites.lean) and [settlement](SoraSwap/RejectionOverlay.lean)
   stage the pipeline transfer before the Nexus burn. Both require
   coverage by the signed components. If the second step fails, the
   provisional transfer disappears. The fee attempt checks the source
   identity, parameter version, route and absence of unrelated effects.
4. [Receipt](SoraSwap/RejectionReceipt.lean) checks version 2, source,
   payer, height, byte count, signed limit, arithmetic and burn. Changing
   just the lane and dataspace leaves that structural check unchanged.
   [Delivery](SoraSwap/RejectionDelivery.lean) separately binds a retained
   receipt to the execution route, rates, work and encoded receipt length.
   It also links the authority and fee intent to the browser or publisher
   when given the corresponding signed evidence.
5. [Output](SoraSwap/RejectionOutput.lean) requires room for the row
   before the staged ledger becomes visible. [Budget](SoraSwap/RejectionBudget.lean)
   includes earlier bytes, future reservations, the row limit, lifecycle
   rules and integer bounds. A failed reservation, missing execution witness or
   incomplete preparation cannot publish a funded result.
6. [Accounting](SoraSwap/RejectionAudit.lean) limits each payer’s loss
   per asset to the corresponding signed maxima and rules out debits to
   other owners. [Native replay](NativeFeeRejection.lean) checks account
   presence, optional balance cells and supply. Every supply decrease
   requires a positive matching receipt. Checked scale-safe steps with
   ready destination accounts suffice to construct the replay.

[Consecutive rejections](SoraSwap/RejectionSequence.lean) use one frozen
admission plan. Each step removes its input index. The native sequence
theorem sums applicable limits for each owner and sums burns per asset.
It permits different payer slots while fixing the asset and scoped owner
maps. It requires adjacent ledger snapshots with no other movements.
Distinct indices can contain the same transaction bytes. Retries in
another plan and replay protection across blocks need separate evidence.

## Matching the signed input

[RejectionBinding](SoraSwap/RejectionBinding.lean) checks direct external
transactions. The transaction, call and entrypoint identifiers must all
equal the identifier computed on the encoded entrypoint. The bytes billed
are the canonical payload frame plus the encoded authority witness. A
separate check ties the controller, authority, network, full fee intent
and selected instruction cap to that observation.

For browser calls the proof uses the approved payload bytes and shows
that the submitted and local transaction IDs agree. For publication it
uses the signed registration and accepted quote, with an explicit bare
payload encoder. Both paths require faithful frame and witness encoders.
The instruction cap depends on the observed root selection. Sealed
reveals have a distinct outer identity and are outside this check.

The [native signed sequence theorem](NativeFeeRejection.lean) pairs each
rejection with one signing record in order. Each retained receipt has
that record’s source identifier, charged length, payer and approved
Nexus limit. For a given asset the sum of that owner’s signed limits
bounds the loss across the entire sequence.

## Privacy boundary

[Controller origin](SoraSwap/RejectionOrigin.lean) ties a restored
authority record to the reservation before direct work. Given the
matching public key projection, [RejectionPrivacy](SoraSwap/RejectionPrivacy.lean)
binds that controller to the signed witness. For a publisher it also
preserves the [checked output exclusions](PRIVACY.md#manifest-signing-and-fee-limits)
for the same exported signing key.

A full row exposes its selected reason. When both full rows exceed the
budget and differ only in the two reason strings and their full encoded
length, the returned reports are identical. This requires the same
fallback length, receipt, carrier and other observations. The fact that
a row needed shortening can itself disclose information. Public metadata,
receipt contents, timing, other logs and device memory remain outside
this equality.

## Checking the assumptions

The [offline commands](../README.md#commands) include a
[source guard](../scripts/check_rejection_fees.py) over the selected
Iroha checkout. The [comparison](../scripts/check_rejection_vectors.py)
runs 164 synthetic budget cases against [Lean](RejectionVectors.lean).
With the matching Rust libraries the [native harness](../scripts/rejection_vectors.rs)
also exercises the public reservation method on 276 encoded rows across
regular and C10 carriers with and without lifecycle data. It checks
receipt preservation on retained rows. The harness supplies synthetic
receipt shapes and does not authenticate transactions.

The [queue publication proofs](FEE_QUEUE.md#from-reservations-to-payments)
cover a paid rejection when it is linked to an existing hold and the
posted components stay within the quote. They also allow retirement
of entries with no posted charge.

The projection assumes accurate observations of signed inputs, controller
bytes, resolved scopes, meter events, fee rates, preparation and admission,
including the actual terminal sizes and availability of a bounded reason.
The proofs use the authority-paid path. A healthy attempt that runs out
of output space takes a separate path. [Sponsor budgets](SPONSOR_FEES.md), unrelated penalties,
implicit-account charges, nested effects and durable publication need
separate evidence. Source checks detect drift in reviewed code. They
cannot establish that every Rust execution, compiler output or live node
implements the Lean projection.
