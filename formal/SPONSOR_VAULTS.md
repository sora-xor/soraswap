# Sponsor vault funding and withdrawal

A vault records a program’s claim on assets in a shared custody account.
The [fee proofs](SPONSOR_FEES.md) start with a funded claim. These
proofs also track how deposits and withdrawals change that claim.
They apply to a fixed global asset mapping and the principal movements
of the modeled instructions.

## A deposit, a charge and a withdrawal

[The executable example](SoraSwap/SponsorVaultCases.lean) starts with a
sponsor holding 14 units. A delegate funds the program. A fee payment
transfers 6 to the sponsor as the gas recipient and burns 3. After the
program pauses and all relevant leases expire, the sponsor withdraws
the remaining 5. The example uses a synthetic ledger at scale 28.

| After | Sponsor balance | Custody balance | Program claim | Supply | Beneficiary usage |
| --- | ---: | ---: | ---: | ---: | ---: |
| Opening | 14 | 0 | 0 | 14 | 2 |
| Funding | 0 | 14 | 14 | 14 | 2 |
| Payment | 6 | 5 | 5 | 11 | 11 |
| Withdrawal | 11 | 0 | 0 | 11 | 11 |

The claim disappears at zero. The spending counter survives. The
example supplies successive policy snapshots. It does not prove a
transition from one lifecycle state to another.

## Authority and scope

[The mandate](SoraSwap/SponsorMandate.lean) uses the authenticated
actor, the looked-up program, the configured custody slot and the
decoded permissions held directly or through roles.

* Funding moves the sponsor’s funds into custody. Closing and closed
  programs refuse funding. An ordinary delegate needs both management
  permission for the sponsor’s subject and transfer permission for the
  exact global source or asset definition. The initial genesis exception
  requires a genesis block and no prior block hashes. It leaves the
  sponsor as the source.
* Withdrawal requires the sponsor’s own account, even at genesis.
  The program must be paused or closing with no scheduled activation.
  Only the registered payout account receives the withdrawal.
  [The exclusion proof](SoraSwap/SponsorPause.lean) rules out direct
  sponsored admission for that program at the same lifecycle snapshot.
  A positive direct settlement likewise cannot use that snapshot.
* Funding explicitly requires a global asset in Iroha. The withdrawal
  handler derives scope from the current definition. The model requires
  a global definition for both directions. Applying the withdrawal
  result therefore needs evidence that the definition still resolves
  to that global scope. A changed definition or custody mapping needs
  separate reconciliation.

## How much must stay in the vault

[The lock calculation](SoraSwap/SponsorLocks.lean) decodes each allocation
in storage order. It reads usage only for the requested program and
asset through the allocation’s expiry height, inclusive. Missing usage
counts as zero. A malformed allocation, a required usage decode failure,
overspending or unrepresentable arithmetic fails the scan. Every checked
subtraction and running sum uses the decimal quantity test.
[The acceptance theorem](SoraSwap/SponsorLockLimit.lean) proves both
directions. A scan succeeds exactly when the rows are valid and every
prefix sum fits. Decimal normalization can make the final sum fit even
if a previous sum failed, so the order matters.

For each relevant allocation, subtract the larger of executed and
settled usage. Add the resulting locks across all matching rows,
including different revisions. A successful [withdrawal](SoraSwap/SponsorVault.lean)
leaves at least this sum. For example, an allocation of 10 with usage
7 and 6 locks 3. A second allocation of 6 with usage 0 and 4 locks 2.
A vault holding 14 can release 9. Releasing 10 fails. Neither the
remaining limit nor the observation implies that all expired claims
have finished relay settlement.

## Custody and histories

[Each successful operation](SoraSwap/SponsorBacking.lean) preserves
supply and issuance policy, changes only the selected claim, and
preserves all spending counters. If a physical transfer or a checked
claim update fails, the disposable transaction publishes neither change.
The storage interpretation assumes absent zero vaults and rollback of
the full instruction overlay, including a funding transfer followed by
an overflowing addition.

For a distinct list of programs including every affected program,
[the history theorem](SoraSwap/SponsorCycle.lean) reconciles deposits,
withdrawals, fee debits, burns and spending counters. To infer solvency
for the whole system, include every outstanding claim and independent
reserve. Start with physical balances covering both.

A transfer from custody to itself leaves its liquid balance unchanged.
If the sponsor uses the custody slot, the initial unassigned surplus
must cover the new deposit to preserve backing. A payout to custody
or gas retained by custody increases that surplus. The proof gives
the exact condition at the end of any trace. With distinct sponsor
and custody accounts for every deposit, backing holds after every
accepted prefix. No claim is made that a live program can select a
custody account as sponsor.

[Reconstruction](SoraSwap/SponsorTrace.lean) preserves operation order
and multiplicity. No entry mints. With a matching native state, a
scale-safe opening ledger, aligned quantities and ready destinations,
[the native proof](NativeSponsorVault.lean) constructs a successful
Iroha replay. It reconciles custody, supply, account presence, claims,
counters and the projected transfer endpoints. This uses the Iroha
Lean ledger semantics and the supplied native key mapping.

The [queue proofs](FEE_QUEUE.md) compare remaining reservations with
program claims and the shared custody balance after fee publication.

## Observation and limits

[The privacy theorem](SoraSwap/SponsorVisibility.lean) compares the
decision, resulting claim row and both endpoint balances. Unrelated
balances, other program claims, spending counters and unused usage
readings can differ. It fixes the mandate, selected claim, relevant
readings, endpoint balances, issuance policy and actual host permission
decision. The result excludes raw errors, events, timing, signing
material and the contents of persistent storage.

The [offline checks](../README.md#commands) include a
[source guard](../scripts/check_sponsor_fees.py) and a
[lock comparison](../scripts/check_sponsor_locks.py). The optional
[Rust probe](../scripts/sponsor_locks.rs) uses the reviewed lock
function with synthetic records and real quantity arithmetic.
The three implementations agree on 172 inputs, including 93 refusals,
15 zero locks and 64 positive locks. The probe uses unsigned 64-bit
usage fields and full-range allocation arithmetic. It exercises the
lock calculation only. Authentication,
decoding, role resolution, host controls, concurrent scheduling, policy
transitions, relay execution, durable storage and platform key security
remain separate obligations.
