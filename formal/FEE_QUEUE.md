# Pending fee reservations

An approved fee quote can compete with earlier transactions that have
not executed yet. The [queue store](SoraSwap/QueueStore.lean) checks
their combined demand against the current quote. It holds capacity
until publication or removal. No asset moves when a hold is created.

## Two beneficiaries, one program

[The executable cases](SoraSwap/QueueCases.lean) use a vault balance
of 15, a reserve of 2, block capacity 10, program epoch capacity 13
and individual epoch capacity 6. Two quotes use different revisions
of the same program. At height 11 they hold 6 and 4 for different
beneficiaries. Each quote combines gas and Nexus in the same asset.

| Next attempt, evaluated independently | Decision | Reason |
| --- | --- | --- |
| Third user requests 1 at height 11 | Refused | The two holds consume the whole block limit. |
| First user requests 1 at height 12 | Refused | The block changes, but the first user has used all 6 in this epoch. |
| Third user requests 3 at height 12 | Accepted | The remaining program and vault allowances are both 3. |
| First user requests 4 at height 21 | Refused | Epoch counters change. The two pending claims still compete for the same vault. |
| First user requests 3 at height 21 | Accepted | The vault retains its reserve of 2. |

These cases supply quote projections. The separate
[program proof](SPONSOR_FEES.md) checks eligibility and the active
revision. The queue examples do not simulate lifecycle transitions.

## Exact resources and limits

* An [account quote](SoraSwap/QueueAuthority.lean) combines charges
  only when they use the same asset and resolved balance slot, including
  account and scope. Spendable balance already excludes the ledger
  reserve. The [signing proof](SoraSwap/QueueSigner.lean) connects
  browser payloads and manifest registration intents to the held charge
  map. Every held account bucket belongs to the signed authority and
  is bounded by the signed components assigned to that bucket. This
  assumes a validated quote, the correct owner and a stable mapping.
  Manifest storage and business payments remain separate.
* A [sponsor quote](SoraSwap/QueueSponsor.lean) combines components
  by asset. It uses the program vault above its reserve, the block
  counter, the program epoch counter and the submitting beneficiary’s
  epoch counter. The epoch divides the saturating predecessor of the
  height by the positive epoch length. The revision selects the terms.
  It does not partition competing vault or counter keys. If a remaining
  capacity cannot be represented, it is zero for this check.
* The ordinary validated quote exports no relay spend leases. If a
  caller supplies a lease map, [the optional projection](SoraSwap/QueueLease.lean)
  requires a charge for each selected asset, consistent remaining
  capacity on a shared lease and checked sums in asset order. Supply
  the distinct, ordered selections from the map. This calculation
  does not establish relay provenance, execution or settlement.

The store takes the ordinal of each outer entrypoint hash in a stable
order. For a sealed reveal, the charging inputs may describe the inner
transaction. Removing the outer entry retires its hold. Exact identity
and the association between each quote, signed input and queued hash
must come from the host.

## Arithmetic and lifecycle

[The index](SoraSwap/QueueCache.lean) counts positive charges per
resource. The [width proof](SoraSwap/QueueDecimal.lean) shows why
the native bit-length test suffices to cache a sum. Expanding the
mantissa to scale 28 multiplies it by at most 16 for each additional
decimal place. If the bound fits, so does every partial sum and every
residual after removal.

An uncached resource replays its [live charges](SoraSwap/QueueRows.lean)
in ascending entrypoint order and adds the new charge last. Each
prefix must fit. A candidate accepted in this order can become an
earlier item in a later replay. Thus a mathematical total alone cannot
predict the next verdict. The cache proof preserves the ordered result,
including refusals on intermediate overflow.

[Lifecycle proofs](SoraSwap/QueueLifecycle.lean) cover duplicate IDs,
fresh capacity checks, failed pending-order insertion, removal, batch
publication and repeated cleanup. A refusal at the store leaves all
entries intact. Releasing a provisional hold after insertion failure
restores the previous live charges and all future admission verdicts.
The cache may have switched to ordered replay. Preparatory expiration
and accepted transaction prefixes are separate operations.

A successful admission bounds **each touched resource** against that
attempt’s available capacity. The bound applies to every prefix under
a common ceiling when the opening store and each supplied capacity
respect it. Unrelated changes to balances, active policies, underlying
terms or reservations may require a new check.

## From reservations to payments

[Account batches](SoraSwap/QueuePayers.lean) reconcile the actual
debit of each account with its original hold. Other payers’ debits
cannot consume that account’s claims. Balance changes include receipts
and supply changes include burns. If opening balances cover the holds
and an independent reserve, they still cover the remaining holds and
reserve after the modeled batch.

For [sponsored charges](SoraSwap/QueueSettlement.lean), actual
components must fit the admitted quote. A
[verified batch](SoraSwap/QueuePublication.lean) consumes each
linked transaction ID at most once. Charges plus remaining holds do
not exceed the starting holds for any resource. The result includes
paid rejections when they satisfy the same verified-row conditions.
A changing quote or meter must independently establish those conditions.

[Shared backing](SoraSwap/QueuePool.lean) sums pending vault claims
and per-program floors across distinct programs. With an opening
claim bound for each program, a backed ledger and physical custody
covering the listed vaults plus independent reserves, the closing
custody balance covers the remaining demand. To cover every liability,
include every program and other obligation. The [combined custody](#combined-custody)
proof below handles overlapping account and program payments.

[Native replay](NativeFeeQueue.lean) connects the claims to the Iroha
Lean ledger. Account reconciliation uses a witnessed replay. For a
sponsor batch, a matching scale-safe ledger, aligned amounts and ready
destinations suffice to construct one. The induction uses logical
release per row within one serialized publication. It assumes no
interleaving, stable resource identity and a faithful publication
record. An out-of-queue payment, trade body or unrelated debit needs
its own accounting.

## Combined custody

An account fee can use a slot that also backs sponsor claims in the
model. At that slot, the required balance is the sum of all three
amounts below for the same asset.

* Direct account holds on the slot
* The **full vault balance** for every program backed by the slot
* Independent reserves and obligations outside those vaults and holds

A pending program fee already draws from a vault claim. Counting it
again would overstate the requirement. Counting only the pending
program fee could leave the rest of the vault unbacked.

The [checked examples](SoraSwap/QueueOverlapCases.lean) assume both
payers may debit one slot. The direct hold is 6. The vault has a
claim of 14, including a pending payment of 9 and a floor of 5.
Both ordinary queue checks accept in all three cases.

| Opening balance | Outcome under the modeled permissions | Combined check on the direct hold |
| --- | --- | --- |
| 14 | Either payment alone succeeds. Neither order can pay both. | Refuse |
| 19 | Both payments succeed, leaving 4 against a vault claim of 5. Supply accounting still holds. | Refuse |
| 20 | Either order leaves 5 against a claim of 5. | Accept |

These examples do not establish that a native signer can spend from
the sponsor custody account. The [additional check](SoraSwap/QueueFunding.lean)
runs in Lean only. On an initially covered snapshot it accepts exactly
when the ordinary reservation succeeds, every authority slot is in
range and the result preserves combined backing. A new sponsor hold
alone adds no physical claim. Eligibility and vault and counter limits
still require the ordinary checks.

[Mixed publication](SoraSwap/QueueMixed.lean) interleaves direct and
sponsor payments against one ledger and retires each ID at most once.
The [balance identity](SoraSwap/QueueBacking.lean) accounts for every
slot at each prefix. For each asset, the surplus over the required
balance increases by the released direct allowance left unspent and
any gas credits to that slot. The identity uses addition on both sides
so it also describes an initial shortfall. It assumes distinct listed
programs, a fixed slot mapping and no unrelated movements.

The [budget proof](SoraSwap/QueueBudget.lean) bounds direct charges by
the owner's signed limits and opening holds. It preserves covered
program floors and spending windows through the same publication.
[Ledger replay](SoraSwap/QueueReplay.lean) constructs the ordered
transfers and burns using each row's authorization. Given a matching
scale-safe ledger, aligned amounts and ready destinations, the
[native proof](NativeQueueMixed.lean) constructs a corresponding
Iroha Lean replay. It also carries the combined bound from successful
offline admission through any matching replay of a verified batch.

## One allowance per signed transaction

The [signer check](SoraSwap/QueueConsent.lean) derives a statement
from a browser payload or manifest registration. The statement gives
the authority and fee intent. For a browser signature, Lean checks
the key-derived identifier and the limits on both submitted and local
payloads. For a manifest post, it checks the authority binding, the
quoted components and the protected publisher output. The accepted
statement must match the direct payment row by ID, owner and intent.
Mapping each signed wire record to its unique queue ID remains a host
assumption. A matching charge amount alone does not identify a signer.

The [owner proof](SoraSwap/QueueUsers.lean) adds each asset's balances
across all the owner's slots. With matching statements for every
direct row, gross direct fees are bounded by that owner's signed
limits. Gas and Nexus can debit different slots. Each signed limit
list is counted once per transaction. The IDs are distinct. For an
owner outside custody, the opening wallet plus received gas credits
is at most the closing wallet plus those limits. For the custody
owner the exact identity also accounts for the change in total
vault claims. [Native statements](NativeQueueMixed.lean) give the
same conclusions for a matching ledger replay. Trade payments and
manifest storage are separate.

## Privacy and verification

[Decision equality](SoraSwap/QueueVisibility.lean) fixes the candidate
ID’s presence, the projected charges for each requested resource and
its current limit. [The history result](SoraSwap/QueuePrivacy.lean)
allows changes to unrelated holds, identities, balances and individual
counters. Matching operations, retirement lists and pending insertion
outcomes give the same sequence of fee verdicts. Shared resources are
observable through acceptance. This result excludes error text, time,
telemetry, public records and memory inspection. It makes no platform
key secrecy guarantee.

The [offline commands](../README.md#commands) run the
[source guard](../scripts/check_fee_queue.py) and
[queue comparison](../scripts/check_fee_queue_vectors.py). The
[Lean runner](FeeQueueVectors.lean), Python model and optional
[Rust probe](../scripts/fee_queue_vectors.rs) agree on 800 commands,
including 494 reservation attempts and 154 refusals. The probe uses
the reviewed Rust store, real quantity arithmetic, synthetic ordinal
IDs and a block key for window cases. It checks the charge maps and
cached values after every refusal. The number of live charges must
fit the host count type.

The [publication model](QUEUE_PUBLICATION.md) derives this order for
state-bound pushes, overlapping cleanup and journaled publication.
It separates the sampled quote from a fresh quote when independent
State writes can advance the generation.

These are serialized store proofs. They assume faithful decoding,
authenticated identities, complete host checks, current observations,
and correct ordering of queue mutation and state publication. Source
checks detect drift. They do not prove concurrent execution, persistence,
recovery, compiler correctness, cryptographic primitives or relay
settlement.
