# Which operation sequences can a receipt contain?

The generated `countedPaths` theorem checks all 370 public methods
against the current [ordered source paths](ASSET_COVERAGE.md#ordered-principal-paths).
For each method the [inventory](SoraSwap/PathInventory.lean) gives the
exact set of successful instruction counts in that model. It lists
the 87 writers. The other 283 methods have exactly the empty word.
Each transfer, mint, burn or registration counts once, including
repeated identical instructions. The count measures no asset quantity.

| Method | Successful path counts | Additional restrictions |
| --- | --- | --- |
| Cover reserve funding | 1 | One transfer |
| Vault deposit | 2 | Transfer before mint |
| Launchpad token sale creation | 2 or 3 | Register before mint, then an optional transfer |
| DLMM pool swaps | 0 through 2 | A successful source prediction requires exactly 2 transfers |
| DLMM router swaps | 2 through 4 | A successful source prediction requires exactly 4 transfers |
| Native TWAMM tick | 0 or 2 through 256 | A successful source prediction requires 4 transfers per completed route |

## Why there is a gap at one

An abstract tick can return early or skip every slice. If it reaches
a swap, the router contributes at least two transfers. A single route
has up to four, and there are at most 64 iterations. A count of one
cannot come from any successful path. The maximum of 256 is attainable
in the abstract model. The earlier structural bound of 512 also counts
sites after returns. The [checked example](SoraSwap/PathCountExamples.lean)
proves the exact set, including the gap.

The [interval operations](SoraSwap/PathIntervals.lean) take unions for
branches and sums for consecutive fragments. They merge intervals only
when adjacent or overlapping. [PathSpectrum](SoraSwap/PathSpectrum.lean)
keeps separate results for normal completion, return and break. It
handles fixed loops and bounded lists. For every projected body, count
and exit, membership is equivalent to the existence of a word of that
length with that exit in the original semantics.

[PathCounts.Checked.exact](SoraSwap/PathCounts.lean) adds the seven
order policies for supply changes and registration. All remaining
methods accept only transfers. With the reviewed inventory, the new
check agrees in both directions with the path parser on **any** list
of operation kinds. This rules out approving a mint before the vault
deposit transfer merely because there were two instructions.

## From a quote to a journal

[Payment recovery](SITE_RECOVERY.md) starts with a request and the
pricing inputs. It checks which batches can produce the ordered kinds
when the source path is unknown. Kinds alone can leave several
possibilities, even for a single transfer.

The `countedPredictions` theorem applies to every accepted
[request prediction](SOURCE_REPLAY.md). For swaps and ticks,
[PathPayments](SoraSwap/PathPayments.lean) uses the calculated
instructions. It eliminates abstract alternatives such as a
three-transfer routed swap. For a tick, remove configuration probes,
quotes and unanswered routes from the child transcript. Keep completed
routes in order, including repeats. For any zero-based position `i`,
the operation is leg `i % 4` of completed route `i / 4`. Both lookups
agree even beyond the end. The number of completed routes is at most
64 and agrees with the processed count given a ready indexed state.
The [two-fill regression](../tests/test_path_counts.py) uses unequal
fills. Reversing the two groups preserves the eight transfer kinds.
The count and order check accepts that word, while the product execution
rejects the reversed payments.

For a successful call in an accepted history,
[PathJournal.Batch](SoraSwap/PathJournal.lean) gives the count and
order constraints together with balance, supply and issuance equations
for every asset. At every method outside the seven exceptional policies,
the entire supply and issuance policy functions are unchanged.

The `nativeCountedPaths` theorem uses the [native receipt check](NativePathCounts.lean).
Under the original matching ledger, scale and budget assumptions,
modeled handler chain, faithful capture, private checks and receipt
acceptance, the sum of counts equals the number of retained principal
events. Expanding the receipt recovers their ordered kinds. The
original signed witnesses and state reconstruction are preserved.
Auxiliary events are outside that count.

For each amount in a [signed wallet statement](STATEMENT_READER.md),
[`paymentRows`](NativePathPayment.lean) uses the retained event's rank
in the principal journal to locate the call and its local instruction
offset. The witness includes the first matching delivery, transaction
and HTTP signature checks, payload, operand binding and image selection.
It applies the count policy to that same call. A quoted tick payment
also identifies the completed route and leg at that offset. A wallet
row index may differ from both offsets because it omits unrelated
movements. This theorem keeps the reader grant and `Ready` premises
and does not expose these private witnesses in the reply.

## What counts disclose

For an accepted receipt, a method name and count determine the ordered
kinds except for two bridge methods. With one instruction,
`finalize_inbound` permits a transfer or mint and `lock_to_remote`
permits a transfer or burn. The [disclosure proof](SoraSwap/PathDisclosure.lean)
adds one bit distinguishing a mint or burn from a transfer. For two accepted histories
with the same checked inventory, equal sequences of these summaries
are equivalent to equal sequences of public entries and operation kinds.
This projection omits keys, account arguments and amounts. It can
still reveal which financial operations occurred.

## Which batches succeeded?

The generated `batchOutcomes` theorem uses the
[checked census](SoraSwap/PathCensus.lean) of all 370 methods. The
observer starts from a history that passed the private path audit.

| Class | Methods | Empty posted batch | Nonempty posted batch |
| --- | ---: | --- | --- |
| No reachable write | 283 | Asset batch succeeded | Impossible |
| Write required on success | 23 | Asset batch failed | Asset batch succeeded |
| Write optional on success | 64 | Either outcome | Asset batch succeeded |

Success here means that the principal ledger accepted the batch. An
empty instruction list always succeeds at that layer. A contract can
still reject a request before issuing any instructions. Consequently
the first row gives no conclusion about the contract's return value.

[PathOutcomes.accepts](SoraSwap/PathOutcomes.lean) uses only the method
name and whether anything was posted, in invocation order. Given any
candidate list of success flags, it accepts exactly the lists that can
arise in the model with the **same** opening state, receipt, full
ordered journal of instructions, state after every invocation and
closing state. The equivalence assumes at least one account index.

For every ambiguous position the construction can choose an empty
successful batch or a complete nonempty path with admission denied
at its first instruction. All choices can be made independently in
the same history. The constructed attempts satisfy the path audit.
They can change the private arguments and admission policies, so they
need not satisfy the pricing, signature or execution checks. Extra
evidence can distinguish the outcomes.

[PathReceipt](SoraSwap/PathReceipt.lean) keeps the private checks on
failed and empty attempts. A public summary alone cannot certify a
history or authorize a payment.

## Reproduction and scope

Run `python3 scripts/check_path_counts.py` to compare the reviewed
inventory with a separate enumeration of reachable counts and exits.
It shares the Kotodama path extractor with the Lean projection.
`make verify-lean` includes this check, the kernel proofs and regression
tests. `make verify-lean-bytecode` additionally checks the compiled
comparisons. Both the source and image projections instantiate the
prediction theorem.

The path model abstracts branch conditions. A witness for a count
does not establish that concrete arguments satisfy the guards.
Predictions depend on the supplied resolution and pricing evidence.
The proofs inherit the [native execution assumptions](SOURCE_REPLAY.md#native-ledger-events)
and do not establish production SCCP settlement or live key custody.
