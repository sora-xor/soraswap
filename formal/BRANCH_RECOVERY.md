# Recovering committed asset operations

Given a signed audit and the **successful, nonempty** calls in commit
order, Lean checks how to reconstruct the ordered ledger operations for
all 87 public principal writers. The offline reader does not take a
proposed path, list of operation kinds, payment journal, approval list
or private signing key. The proof that the result matches an execution
does require independent evidence of the execution.

## What to supply

Start with the [source replay inputs](SOURCE_REPLAY.md#what-the-reviewer-needs)
apart from the chosen path. Keep the full canonical request and credential
index together. Fix the network, account and asset resolvers, address
bindings, relevant storage reads, source tables and quote inputs. For a
ledger replay, supply the opening ledger. A wallet report needs its
opening balance once the committed requests are known. Product checks
can themselves require ledger state.

[BranchDirect.census](SoraSwap/BranchDirect.lean) and
[BranchFrame.coverage](SoraSwap/BranchFrame.lean) check the partition
against the writer inventory. The generated `branchRecovery` theorem
links that inventory to the current source tables. The count differs
from [site recovery](SITE_RECOVERY.md) because a committed payment
excludes empty alternatives and this calculation receives no kinds.

| Writers | How the reader selects the operations |
| ---: | --- |
| 10 | The DLMM, n3x or tick quote determines the entire batch. |
| 1 | For [intent fills](SoraSwap/SiteIntent.lean), the common input, amount and fee reads force equal operations and role labels across successful alignments. |
| 58 | All positive widths agree. The width determines the kinds and the source sites determine the payments. |
| 18 | Require the corresponding product parameters and state immediately before the call. Check the product calculation against the candidate source payments. |

For the first 69 writers, pass no additional product state. The reader
requires one distinct nonempty candidate. For the other 18, a *frame*
is a typed product configuration and pre-call state. The table below
describes the dispatch and the separate proofs about payment roles.
Some role proofs additionally assume a valid opening product book,
the generated path and binding tables, or successful alignment with
reviewed sites. The dispatcher checks the posted step. Each linked
role theorem states its additional premises.

| Family | Calls | What the role proofs check |
| --- | ---: | --- |
| [Epoch auction](SoraSwap/AuctionBranches.lean) | 2 | Cancellation refunds one side. Settlement pays positive output before any positive refund. Matching pool assets and the first indexed side read tie the reviewed settlement sites to the archived order. Cancellation needs only the pool asset bindings. |
| [Local bridge](SoraSwap/BridgeBranches.lean) | 2 | Lock and finalization use a transfer for home assets or a burn or mint for representations. Kinds identify the path. A separate local lemma covers an empty vault return. |
| [DLMM liquidity](SoraSwap/PoolBranches.lean) | 5 | Add, collect, remove, seed and launch use base before quote and omit zero sides. Matching distinct pool assets in the resolver identifies the reviewed sites. |
| [Launchpad seeding](SoraSwap/SeedBranches.lean) | 3 | Four positive staging and deposit legs, a possible initial claim transfer and possible final treasury payment give widths four through six. |
| [Sale creation](SoraSwap/SaleBranches.lean) | 1 | Initial supply and two inventory quantities determine registration, mint and any treasury remainder. With a backed opening ledger, the issuance proof gives the allocation, closed policy and a permanent supply ceiling. |
| [Options](SoraSwap/OptionBranches.lean) | 2 | Outperformance and expiry use a positive capped payout. Agreement between the indexed position kind and series kind ties the reviewed close site to the product calculation. |
| [Perps](SoraSwap/MarketBranches.lean) | 3 | Margin delta and width distinguish profit, deposit and withdrawal. Both liquidation scans retain the position ID on each positive payout over at most four rounds. A native tick pays no keeper reward. |

A projected sequence of sites can be valid even when it is not the
only possible sequence. The role proofs for seeding and perps construct
admissible sequences. The reconstruction theorem concerns exact
operations, including their order, asset, accounts and quantities.
It makes no general claim of unique control flow.

## What is proved

[BranchPlan](SoraSwap/BranchPlan.lean) checks the correspondence between
each product reader and the independently defined posted transition.
This includes the intent reader even though the dispatcher can handle
intent fills directly. [BranchReplay.checked](SoraSwap/BranchReplay.lean)
threads a single product book through a checked sequence of calls and
recovers both the payment batches and the closing book.

For a mixed sequence, [BranchReceipt.decision](SoraSwap/BranchReceipt.lean)
and [BranchHistory.ledger_iff](SoraSwap/BranchHistory.lean) give both
directions. On a reviewed history the reader returns exactly the posted
batches and closing ledger **if and only if** the supplied frames satisfy
the dispatch and posted-step checks for those batches. An absent or
wrong-family frame on a required route fails. Duplicate request keys
fail. Even without the signed-audit premise, a successful replay belongs
to the source candidate histories and satisfies the ledger calculation.

Frame consistency is a check on each selected transition. It does not
authenticate the provenance of a snapshot or enforce continuity across
unrelated snapshots. Supply trusted pre-states, including updates caused
by intervening calls with no payment. A stale but internally consistent
snapshot could otherwise select a different feasible candidate. The
offline reader cannot authorize spending.

## Wallet statements and privacy

[BranchCertificate](SoraSwap/BranchCertificate.lean) specializes the
result to every prefix of one signed, reviewed interval. It assumes
consistent frames, coherent credential aliases and acceptance by the
shared signer check. It proves exact replay, gross debits, gross credits
and closing balances. Gross debits so far plus the upper bound reserved
for unused requests stay within the original source budget.

For every committed request in a prefix the proof retains the authorized
origin and [symbolic key protection](PRIVACY.md#symbolic-signature-and-key-security)
over the full interval. At every cut the modeled observer can neither
derive that key nor produce signatures for every message. This depends
on the specified event trace and the checks on all aliases.

[BranchPrivacy](SoraSwap/BranchPrivacy.lean) restricts each calculation
to the credential account and submitted target in the directory.
It retains applicable price inputs and indexed reads at possible payment
positions for every ticket matching the credential and complete request,
using each ticket's own root and address. This is a sufficient set of
inputs. The product state, common identifier
resolvers and unindexed configuration remain private inputs.
[BranchScope](SoraSwap/BranchScope.lean) proves that changing data outside
the retained fields, including frames for unlisted requests, leaves the
payments, replay and report unchanged. This includes refusal on invalid
input and allows different fallback values in each calculation.

A successful wallet statement discloses its opening balance as well as
both gross amounts. [BranchWindows](SoraSwap/BranchWindows.lean) proves
a stronger result for certified histories with cumulative reports
starting at the opening cut.
Two sequences of returned values agree exactly when the opening balances
and the ordered pairs of gross amounts for each interval agree. This
holds across different wallets, assets and histories, including empty
intervals. A zero net change still reveals the gross amounts. Multiple
transfers within an interval can yield the same totals. The calculation grants no right to read
or publish a statement.

## Recovering payments without per-call frames

[Native payment recovery](NATIVE_BRANCH_RECOVERY.md) gives the exact
condition for replay from one opening book. It also derives a private
list of choices from checked native events for every audited window,
including mixed n3x histories. The choice list can reveal the payment
history to anyone with the retained request inputs.

## Attributing a flat stream to requests

If the ordered principal events have no request separators,
[BranchPartition](SoraSwap/BranchPartition.lean) builds a row of distinct
nonempty candidate batches for each request. A compatible history picks
one batch per row and reproduces the entire stream in order. Repeated
credential and request pairs fail. Compatibility alone cannot establish
execution. Ledger replay additionally checks the operations from the
supplied opening state.

[PaymentPartition](SoraSwap/PaymentPartition.lean) works backwards,
recording whether each event suffix has zero, one or several explanations.
It keeps the witness for a unique explanation. [PaymentRanks](SoraSwap/PaymentRanks.lean)
consumes a zero-based rank only when several next batches can still
complete the stream. Candidate order comes from the row after filtering.
An empty list of ranks succeeds exactly for a unique grouping. Missing,
surplus or invalid ranks fail.

When each event identifies its operation, [BranchBalances](SoraSwap/BranchBalances.lean)
recovers all movements even with ambiguous grouping.
[PaymentBoundaries](SoraSwap/PaymentBoundaries.lean) checks both sides of
each possible cut. Under the same assumption, grouping is ambiguous
exactly when some internal request boundary admits different event
counts. For a compatible stream and a valid prefix length,
[BranchCuts](SoraSwap/BranchCuts.lean) returns a wallet statement exactly
when all groupings agree on gross debits and credits for the asset and
the opening balance plus credits covers the debits.

In the [three-request example](SoraSwap/BranchPartitionExamples.lean)
the payer transfers one base unit and then six quote units, twice.
Each projected `seed_bin` request can pay both legs or either leg alone.

| Ranks | First request | Second request | Third request |
| --- | --- | --- | --- |
| `[0]` | Both | Base | Quote |
| `[1]` | Base | Quote | Both |

After the first request, the payer has spent one base in either case.
The reader withholds the quote statement because the debit could be
zero or six. After two requests the recipient has received six quote
in either case, while the base credit remains ambiguous.

## Reproduction and limits

From the repository root, run the focused Lean examples and the
[independent enumeration tests](../tests/test_payment_partition.py).

```sh
(cd formal && lake build SoraSwap.BranchPartitionExamples)
python3 -B -m unittest discover -s tests -p 'test_payment_partition.py' -v
```

The tests compare recovery and offsets with 18,135 synthetic cases,
check rank encoding and decoding for 400 valid histories and invalid
inputs, and exercise 500-row streams.

Run `make verify-lean` for the repository proof workflow.
[The generator](../scripts/check_asset_access.py) checks `branchRecovery`
and three synthetic witnesses against the generated tables. The
[deposit example](SoraSwap/BranchExamples.lean) checks the six-unit
transfer, both wallets and rejection of missing, mismatched and repeated
inputs. The intent example debits eleven units and credits ten plus one.
The cumulative example recovers the two interval totals even though the
final balance equals the opening balance.

These proofs are about the reviewed Lean projections. They assume faithful
capture of calls, source bindings, storage and execution inputs. They do
not prove compiler or VM equivalence, remote message validity, the native
SCCP settlement binding, live credential custody, or protection against
timing and host-memory disclosure. They confer no deployment or release
status.
