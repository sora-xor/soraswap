# What a successful transaction costs

For each asset, sum the signed Nexus and pipeline maxima that name that
asset. This bounds the authority's **gross execution fees** for one
successful ordinary contract call or direct manifest registration in
the model. For a public pin, **add the storage payment**. The storage
transfer is part of the instruction body. It can be positive even when
the two execution fees are exempt.

[FeeDelivery.browser](SoraSwap/FeeDelivery.lean) starts after the contract
body. [FeeDelivery.publication](SoraSwap/FeeDelivery.lean) includes the
storage transfer. Both require a successful fee trace. Neither result
places a ceiling on trades, other body movements or subsequent transactions.

[Rejected transactions](REJECTION_FEES.md) use a separate fee attempt
after business rollback. Its outcome can include a gas transfer, a
Nexus burn or both. It does not repeat the storage instruction.

## Following the payment

| Step | Lean result |
| --- | --- |
| Signed browser payload | [FeeBrowser.recover](SoraSwap/FeeBrowser.lean) recovers identical limits and gas from the local and submitted bytes under the [signed receipt](SoraSwap/PayloadReceipt.lean). Each charge has a valid UUID with the approved spelling and a canonical quantity. |
| Publisher | [FeeDelivery.guarded](SoraSwap/FeeDelivery.lean) preserves the authority binding and [diagnostic exclusions](PRIVACY.md#manifest-signing-and-fee-limits) of the matching signing record. Publication uses the signed components of that registration. The publisher has no independent user ceiling on the recommended limits. |
| Quote | [FeeDraft.confirmed](SoraSwap/FeeDraft.lean) checks the nonexempt authority path. Each candidate is metered again. A successful answer preserves the gas field, replaces the limits with exactly its computed components and passes strict evaluation on the final candidate. There is no guarantee of convergence within 32 attempts. |
| Funding | [FeeFunding.enough](SoraSwap/FeeFunding.lean) groups obligations by definition and scoped balance. The check adds both obligations when they share a balance and subtracts the custody reserve once. It checks representability of the combined requirement and available balance. |
| Assessment | [FeeAssessment.exact](SoraSwap/FeeAssessment.lean) characterizes the two charge decisions after admission. [FeeLimits.reconcile](SoraSwap/FeeLimits.lean) turns successful, separate checks into one componentwise bound. |
| Ledger | [FeeLedger.accounting](SoraSwap/FeeLedger.lean) proves each balance and supply equation. [FeeOwner.effects](SoraSwap/FeeOwner.lean) sums all scopes, includes incoming transfers to the payer, preserves backing and rules out a fee debit from any other owner. |

The quote and delivery results have separate premises. For a matching
nonexempt quote and unchanged balance snapshot,
[FeeDraft.reserve](SoraSwap/FeeDraft.lean) proves the residual reserve
for each debited fee balance. It requires the same definitions, scope
mapping and checked limits. A trade or storage payment can consume funds
before fees run. The quote by itself cannot guarantee that settlement will
succeed. The signed ceiling proof continues to apply to successful
assessments if the price or meter has changed.

## Calculation

Amounts use units of 10⁻²⁸. [FeeDecimal](SoraSwap/FeeDecimal.lean)
accounts for normalization before checking the 511-bit nonnegative
mantissa limit. It proves exact comparison for equal scales, compact
alignment and wide comparison. [FeeSchedule](SoraSwap/FeeSchedule.lean)
proves the compact and wide calculations agree whenever the compact
calculation succeeds. The wide calculation checks every term and
partial sum. A representable final value cannot excuse a failed intermediate
check.

The root amount adds the base, byte, instruction and gas terms. The
meter counts the canonical payload frame and bare authority witness.
A direct pin has one instruction and uses 200 plus the length of the
encoded manifest for direct gas, subject to saturation. An ordinary
contract call counts zero native instructions here and uses observed
direct gas. Controller record gas is added with 64-bit saturation at
each charge. A positive pipeline fee requires a zero Nexus per-gas
rate in the same original policy. Its product of two unsigned 64-bit
inputs fits in 128 bits.

The signed list orders Nexus before pipeline gas. Execution transfers
gas first, then burns Nexus. Zero charges need no debit. Each active
kind is checked once against the first signed limit for that kind,
including the exact definition. The theorem uses the two call sites
and canonical limits. It gives no cumulative guarantee across repeated
checks of the same kind.

[PinPricing](SoraSwap/PinPricing.lean) uses the decoded content length,
replication count and storage tier. Subtract the block timestamp in
whole seconds from the retention epoch and use at least the settlement
window. Both calculations require a positive requested interval and
replication count, checked replicated seconds and a representable
final amount. The billing month has 2,592,000 seconds.

* Byte billing uses at least one byte and rounds the charge upward once
  at scale nine. A positive tariff implies at least one quantum.
* GiB billing rounds the content up to at least one GiB before multiplying
  by replicas and seconds. It rounds the payment to nearest at scale nine,
  with a half quantum rounded up. Smaller positive obligations can round
  to zero.

The model records the storage and pipeline transfers and the Nexus burn
in execution order. Supply decreases by the burn alone. Zero storage
principal disappears from this accounting projection. The host can
still attempt a transfer and change native row presence.

## Native ledger replay

[NativeTransactionFees.reconcile](NativeTransactionFees.lean) uses the
same accounting definitions under Iroha's pinned Lean version. Given
matching initial balances, supplies and definition specifications, a
successful principal run and successful Iroha replay of the ordered fee
events, it proves the final values match. It also reconstructs the
optional balance cells and preserves account presence. This includes
a zero storage transfer at the front of the native replay, even though
it contributes no principal. Removing that event could give the wrong
answer for an explicitly stored zero.

For a scale-safe starting ledger, checked application steps and existing
recipient accounts, `positive` constructs a successful replay when
storage is absent or positive. The general construction `realize`
additionally needs successful replay of the initial zero transfer if
one occurs. An implicit-account admission payment or another handler
effect requires a larger event trace.

[NativeFeeDelivery](NativeFeeDelivery.lean) joins those results to the
signed browser payload and the publisher's credential record in the
combined project. The binding depends on the supplied index of account,
scope and definition identifiers matching the actual native keys.

## Evidence and assumptions

The [source guard](../scripts/check_fee_execution.py) checks reviewed
regions of the selected Iroha checkout. [Synthetic cases](SoraSwap/FeeCases.lean)
exercise a repriced draft, reserve shortfall, over-limit charges, wrong
asset, missing rate, sponsor exclusion, storage rounding and final
balances. The [offline comparison](../scripts/check_fee_vectors.py)
checks 536 cases against [Lean](FeeExecutionVectors.lean) and unbounded
Python integers. With the optional matching Iroha libraries the
[Rust harness](../scripts/fee_vectors.rs) runs the selected executor
arithmetic and limit methods with real quantities and pricing records.
It supplies the gas product and zero omission and simplifies rejection
diagnostics. See the [commands](../README.md#commands).

[The fee queue](FEE_QUEUE.md) also tracks competing holds on the same
scoped account balance. Its batch proof accounts for signed ceilings,
retired claims and the residual balance after the fee movements.

These checks concern the projected successful authority-paid path.
They assume faithful IDs, canonical quantities, configured fee assets,
routes, custody floors, recipients, resolved scopes and signers. They
also require faithful codecs, a valid selected tariff and schedule,
successful native admission, correct exemption decisions and the actual
meter readings. The abstract ledger uses natural numbers and an external
admission decision. Relating the trace to a committed node overlay,
[sponsor custody](SPONSOR_FEES.md), nested charges and network policy changes all require
separate evidence. Source comparisons and finite differential tests do
not establish Rust or compiler refinement. The key result inherits the
file, transport, scanner and signing assumptions of the original receipt.
