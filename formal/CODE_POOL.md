# DLMM pool payments and disclosure

The [C10 pool proof](SoraSwap/CodeC10PoolSwap.lean) connects the public
swap and quote programs to a forward traversal, physical fill list,
fee posting and ledger commit. The [routed proof](SoraSwap/CodeC10RoutedSwap.lean)
uses the same pool programs to answer the router's child requests.
Both take a matching snapshot, valid index, allocated list region and,
for writes, linked inventory.

The separate journal theorem [CodePoolSettlement.each](SoraSwap/CodePoolSettlement.lean) starts with
an audited swap history. Select any successful invocation with nonempty
asset operations. The theorem recovers one signed request, its earliest
releasing profile, the pool trace, the router's per-bin quote rows and
the balances before and after settlement. It covers direct and routed
swaps, including partial fills on the asset-selected method.

The [planner proof](CODE_PLAN.md) relates the extracted control blocks,
helper calculations and list stores to the source traversal. The table below identifies the checked parts. All PCs
count instruction words in the C10 image, starting at zero.

## From the pool image to a proposal

The C10 gate generates `poolImage`.
[CodeC10Pool.Bundle](SoraSwap/CodeC10Pool.lean) requires a pool in the
compiled list and checks every file with that owner. It checks the
entry metadata and access roles against the same source bundle.
[CodePoolABI](SoraSwap/CodePoolABI.lean) compares the complete pool
error table, tags, lengths, checksum, marked payload hash and metadata.
It also distinguishes the nine nodes of the plan's return type from
the three words passed back to the caller.

| Entry or operation | PC | What Lean checks |
| --- | ---: | --- |
| `execution_account` | 2981 | Returns the contract subject supplied by the host, with no asset actions |
| `quote_exact_in` | 4932 | Accepts only direction 0 or 1, passes the full-fill flag, returns just the payout |
| `swap_exact_in` | 6971 | Selects the input asset, rejects unknown assets, allows a partial debit |
| `swap_exact_in_base` and `swap_exact_in_quote` | 7060 and 7097 | Require full input and fix the direction |
| `swap_direction` | 6758 | Invokes the plan at 6790, stages the fill list, calls the transfer helper at 6919 and 6936 |
| [Posting and fee credit](CODE_FILL.md) | 6796 through 6880 | Reads the list, stages reserves, applies fees and saves the final cursor before payment |
| `move_asset_if_needed` | 4257 | Skips zero, rejects positive self-transfers and orders the transfer arguments at 4310 |
| [`swap_plan`](CODE_PLAN.md) | 7134 through 7987 | Binds the complete body and checks the frame, traversal decisions, physical list, debit and return in separate projections |
| Per-bin calculation | 7634 through 7700 | Uses both price directions, the fee helpers at 2991 and 3025 and the minimum helper at 3731 |

[CodePoolTable](SoraSwap/CodePoolTable.lean) compares the recovered
programs and their branches. [CodePoolInverse](SoraSwap/CodePoolInverse.lean)
proves that given a gross limit, payable output, price, direction,
fee and precisions, the isolated calculation agrees with the source
offer. When the output cap binds under the alignment and positivity
conditions, every smaller tick-aligned input fails to pay that cap.
[CodePoolDebit](SoraSwap/CodePoolDebit.lean) proves the terminal
acceptance condition in both directions. Remaining input must be less
than the amount offered, a full fill must leave zero and the payout
must meet the minimum. Executable offers also require positive output.

[CodePoolWalk](SoraSwap/CodePoolWalk.lean) uses these calculations in
the [forward loop](CODE_BIN.md). [CodePoolExecution](SoraSwap/CodePoolExecution.lean)
proves equality with `SwapExecution.execute` on success and rejection for
a matching venue, caller, vault, assets and valid index. A successful
receipt stages the fill handle, debits the caller into the vault, pays
the caller from the vault and returns the amount of the second movement.
[CodePoolLedger](SoraSwap/CodePoolLedger.lean) checks the receipt shape,
handle, account bounds, paired identities and payout before staging the
ledger operations. A rejected plan or failed ledger run preserves the
opening ledger and write log.

## Direct and routed settlement

[CodeC10PoolSwap.prepared](SoraSwap/CodeC10PoolSwap.lean) feeds the
planner's actual third result to register 6. It runs the posting loop
on the resulting heap, then checks both payment operands against the
same result and the recovered rows. The direct settlement theorem gives
the trader and vault balances, input split into reserves and fees,
unchanged supplies and unchanged balances of every other asset.
A refused payment leaves the opening ledger, cursor and inventory intact.

[CodeC10RoutedSwap.bound](SoraSwap/CodeC10RoutedSwap.lean) locates a
checked destination for every router child descriptor in the compiled
dispatch table. The quote at 1198 requires a single return and no actions.
The swaps at 1539 and 1642 require the matching direction and pool
address. Under a common snapshot the quoted and executed results agree,
including rejection. For a successful write, `child` equates the two
middle movements to the actual decoded pool proposal. The outer debit
and credit come from the router receipt. On admission the trader pays the
full input, the router ends flat and the trader receives at least the
minimum. These balance conclusions require distinct trader, router and
vault accounts. A guard, pool or ledger failure restores the three
opening state components, including failure of the fourth transfer.

The child binding certifies the compiled target and method. The host
must resolve the supplied pool address to that image, preserve snapshot
consistency and persist history correctly. The signed request theorem
`priced` assumes a priced ticket and matching identities.

## Signed payments and fill memory

[CodeC10DlmmReplay.histories](SoraSwap/CodeC10DlmmReplay.lean)
recovers the opening and closing states at any index of an audited
history. Each swap selects a route, signed amount, minimum and checked
pool destination. For every valid list allocation, initial scratch
state and depth, the proposal equals the operations in that specific
invocation. Replay reconstructs the closing ledger and maps the directed
cursor and inventory back to physical bin IDs. Replaying under a policy
that refuses the batch preserves the opening state. The
[consecutive test](../tests/test_c10_dlmm_replay.py) checks a routed
trade followed by a direct trade from its updated state.


[CodePoolHistory](SoraSwap/CodePoolHistory.lean) uses the approval,
request bytes, address resolution, ordered operations and launch of the
signing request in the audited journal. [CodePoolRouter](SoraSwap/CodePoolRouter.lean)
supplies the checked quote and swap answers to the [router](CODE_ROUTER.md).
For a routed payment the two pool transfers are enclosed by the
trader-to-router debit and router-to-trader credit. Each router balance
is unchanged after settlement.

The same trace reconstructs the visited bins, reserve changes and fees
from the router's `quote_bin` replies. The trader's debit equals the
sum of reserve input and fees. The credit equals the trace output.
This is a replay of the pricing calculation. It does not require an
on-chain `quote_bin` call for each visited bin.

[CodePoolFills](SoraSwap/CodePoolFills.lean) ties a plan to the
[fill-list model](FILL_BUFFER.md) at a supplied allocated address.
Only new writes contribute to the inventory change. On a refused
payment the cursor and fee inventory stay unchanged.
[CodePoolReceipt.published](SoraSwap/CodePoolReceipt.lean) proves that
one published heap suffices for all bins. Reading from register 6
recovers the ordered writes, and the staged commit reproduces the
post-payment ledger, active bin and inventory in the signed history.
[CodeFillJournal.settled](SoraSwap/CodeFillJournal.lean) derives these
values from the interleaved reads, postings and fee calls. The
[refusal proof](SoraSwap/CodeFillStop.lean) also bounds the read
prefix for a fee that cannot be credited.

## Data and key boundary

[CodeC10PoolKeys](SoraSwap/CodeC10PoolKeys.lean) checks each admitted
pool root under the guest memory model. Changing scratch stack and
unused output bytes in a fresh frame preserves observations at every
fuel bound. A passing offline check of the returned bytes together
with the surrounding reads excludes the covered signer spellings and
listed private text forms from every prefix. Omission of a used or
declared idle credential prevents acceptance. At the posting boundary
[CodeC10Pool.independent](SoraSwap/CodeC10Pool.lean) also proves that
varying unrelated heap cells or scratch registers preserves the read
addresses and result. The first fee-bearing row with zero shares ends
the read sequence with no successful posting.

[CodeC10DlmmRelease.check](SoraSwap/CodeC10DlmmRelease.lean)
requires the verified position, market and holder records and selects
a swap by index. The method follows from its direction and fill mode.
The check adds every ticket's key ID to the required list. Even a key
used only by a different row must be covered. For every contiguous
fragment of the returned table and surrounding reads, the
[disclosure proof](SoraSwap/CodeC10DlmmDisclosure.lean) excludes private
state paths and found values from the modeled readings. It also excludes
the covered seed bytes, their modeled encodings and accepted private key
records from raw and escape-decoded bytes. Tests exercise
[secrets split at both sides of the return](../tests/test_c10_dlmm_disclosure.py).

[CodeC10DlmmOrigin.traced](SoraSwap/CodeC10DlmmOrigin.lean) additionally
requires the observations to form an ordered subsequence of a reviewed
effect history under the same policy. It derives the exact earlier
browser release and signer use for each recorded batch from that
history. With the events taken from the same history, its fragment
guarantee covers the keys behind every committed nonempty batch,
including other writers outside the selected market. Uniqueness of
qualified entry names proves the guest and the proposal use the very
same loaded pool image.

The eight-byte swap result is a pointer. The
[quantity reader](SoraSwap/CodeC10PoolRead.lean) follows that pointer
in the completed guest's memory, checks slot initialization and access,
and decodes the exact envelope with the codec at the same history index.
The envelope ends at or below the exclusive limit `0x210000`.
[CodeC10DlmmPayout.check](SoraSwap/CodeC10DlmmPayout.lean) requires
this quantity to equal the approved result. For an accepted swap, Lean
proves that the trader's output balance increases by that positive
quantity and that the quantity meets the minimum. The check screens
the previous reads, pointer, envelope and following reads as a single
byte stream. A fresh scratch frame preserves the check's result.

The payout check alone takes a guest and initial bank as inputs.
[CodeC10DlmmInvocation.check](SoraSwap/CodeC10DlmmInvocation.lean)
constructs the guest from the reviewed batch. The
[launch proof](SoraSwap/CodeC10DlmmLaunch.lean) requires every matching
send to authorize the same payload and recovers the exact earlier
browser delivery. It decodes the argument record from the initial
registers and memory and reissues the ordered ledger operations. A direct
swap uses this invocation. A routed swap also requires a
[child proof](SoraSwap/CodeC10DlmmChild.lean). At the specified live
dispatch, the parent's two captured quantities must agree with the
child's initial registers and memory and the approved amount and minimum.
Both paths use the same selected codec to read the final payout.

The [transfer check](SoraSwap/CodeC10DlmmPosting.lean) recovers the
complete list of principal writes from these same executions. It reads
registers 10 through 13 at each transfer and requires a zero scope word.
The list of decoded operations must match the posted batch in order.
Each visit needs one memory policy and origin. The checker also verifies
the opening queue, including its mark, and runs the supplied pricing
and capacity checks. With successful queue replay, a ledger refusal
leaves both the queue and ledger unchanged under the model’s commit rule.

[The journal proof](SoraSwap/CodeC10DlmmJournal.lean) uses two records
of the same payment. In the selected market, scanning prefixes of length
`i` and `i + 1` yields the precise states on either side of the swap.
In the full history, [the matched call](SoraSwap/PostedCut.lean) has
all preceding selected batches before it and all later ones after it.
The matching browser send precedes this call. The proof replays the same
requests with each ledger’s own admission function. Every account balance
and every asset supply has the same change in the two executions.
In particular the user receives the amount returned by the pool. The
proof needs no equality of starting balances and makes no uniqueness
claim for the embedding of a subsequence.

The dispatch address must be the one used to open the selected pool's
state. [CodeC10DlmmDelivery.checked](SoraSwap/CodeC10DlmmDelivery.lean)
checks the return pointer, the readable child envelope, the caller's
writable result slot and the bytes at the relocated pointer. The
router must return the same quantity envelope. The disclosure check
includes the router table and envelope immediately after the pool
table and envelope. A missing router receipt or an unexpected receipt
on a direct call causes rejection. This establishes byte equality at
these boundaries. It does not prove how the router uses the value
between them.

The [wire check](SoraSwap/CodeC10DlmmPackets.lean) screens both the original
return stream and a second stream with the ordered payment envelopes
inserted before the pool pointer. Each field is tied to the live memory
slice and its decoded value. The original stream remains the result of
the offline invocation check.

The host supplies the initial environment, signer and address bindings,
registry resolution, memory labels, allocation information, queue
origins, pricing and faithful observations of the actual call. Account
and asset comparisons use resolved ledger identifiers. Uniqueness of
their external spellings would require additional resolver guarantees. Authentic point openings, correct roots and an accurate
posted history are required. A successful check relates these inputs.
It does not authenticate the host or establish that every real call was
submitted to the checker.

[CodePoolPrivacy](SoraSwap/CodePoolPrivacy.lean) compares two checked
images, host environments and handle functions. With the same directed
pool, effective account and asset identities, amount, minimum and fill
mode, the decoded proposal is identical. Quotes agree even for invalid
signed directions. The raw handle itself can vary.

[CodePoolDisclosure.protectedOutput](SoraSwap/CodePoolDisclosure.lean)
reads the published list and staged movements. The rendering includes
physical bin IDs, both reserves, fees, transfer fields, scope and payout.
A passing scan of the concatenated bytes, including supplied bytes before
and after the receipt, covers the approving key, releasing profile,
all used profiles and declared idle profiles. It excludes the specified
nonempty private text and its modeled JSON, URL and base64 forms in the
raw and escape-decoded views. With stable key reads, a matching clock,
credential binding and the stated export, it also excludes the exported
key bytes and DER form from both views. See [the privacy assumptions](PRIVACY.md).

This guarantee requires complete credential and private-text coverage
and a passing scan. Financial amounts, accounts and trade history are
public in this model. It makes no claim about omitted outputs, host
logs, timing, memory erasure, signing hardware or cryptographic strength.

## Remaining assumptions and reproduction

- [CodePlanExecution](SoraSwap/CodePlanExecution.lean) connects
  the control decisions and physical stores to the forward traversal.
  It assumes a valid index, a stable typed snapshot and the specified
  live values at the boundaries between projections. The standalone
  [debit proof](SoraSwap/CodePoolFrame.lean) starts from the return
  frame at PC 7388.
- The [fill loop](CODE_FILL.md) checks the handoff at 6796 and
  resumption at 6881. It requires a valid isolated allocation,
  faithful typed storage and the modeled ABI. The proof combines
  the register, fee and payment interpreters at their typed
  interfaces. A whole-VM execution remains outside its scope.
- The host supplies numeric and rounding semantics, representability,
  isolation, address and role enforcement, fresh state, accurate
  records and atomic commit. A checked local image and a modeled
  journal do not authenticate deployed state or a live signer.

Use [the C10 gate](CODE_C10.md#dlmm-pool-swaps-and-private-results)
with `make verify-lean-c10`. The separate signed journal results
require their own bundle and history premises. The
[regression tests](../tests/test_c10_pool.py) cover a 300-tick offer paying 278, rejection
at a minimum of 279, a capped debit of 230 paying 215, denial of the
second or fourth transfer and preservation of the opening state. They
also initialize both directional swap descriptors from the compiled
pool, read two distinct quantities from their actual argument tables
and reject a missing field and a direction mismatch.

The [transfer tests](../tests/test_c10_dlmm_operands.py) use synthetic
guest images to check order, amounts, private marks, queue limits and
last-leg rollback. The [history test](../tests/test_c10_dlmm_journal.py)
places three equal successful payments and two refusals in an
interleaved ledger trace. The preceding and following batches force
the selected payment to the seventh invocation. This example isolates
the ledger projection from the separate signer replay check.

The [delivery test](../tests/test_c10_dlmm_delivery.py) runs two
synthetic guests, relocates a 25-unit quantity from `0x110000` to
`0x200000` and checks the router's return. Substitution of a different
amount, corruption of the host write or a private byte in the
destination prevents release. This test covers the delivery stage.
A complete authenticated swap through every stage is still untested.
