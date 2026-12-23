# Epoch auction funding, close and settlement

[AuctionBook](SoraSwap/AuctionBook.lean) starts when the owner configures one
epoch. It derives the ordered slots and vault reserves used by
[AuctionClose](SoraSwap/AuctionClose.lean). The close proof uses
[Clearing](SoraSwap/Clearing.lean) for price selection and
[AuctionSettlement](SoraSwap/AuctionSettlement.lean) for each ledger payment.

## Before close

The book holds rows in index order and keeps a separate lookup by order ID.
It represents indices as offsets from the epoch's first index. The free
stack lists the offsets in pop order. Cancellation marks a row and pushes
its offset. Submission reuses the top offset if available, otherwise it
appends. The old name remains in the lookup after reuse.

* `safe` applies to any successful configuration followed by any sequence of
  committed submissions and cancellations. Current rows agree with the
  lookup, and every active ID points back to its own row. The free stack
  has no duplicates and contains exactly the cancelled rows' offsets.
  `unique` gives one index per current ID. `locate` places each active
  order within the 64-slot scan and identifies its prefix.
* `bounded` gives the next index as the first index plus the active count
  plus the free count. The two counts together fit the configured cap of
  at most 64.
  `empty` establishes the zero-count shortcut in the close path and
  `ready` establishes the size, amount and status requirements of the scan.
* `moved` gives both endpoints' balance changes for the deposited or
  refunded asset and rules out self-transfers. `funded` shows that at close
  the vault holds the opening balances plus the active orders' deposits.
  `settled` links this history to the reserve theorem below. `finished`
  recovers both opening vault balances after all active orders settle.

## Looking up earlier orders at settlement

[AuctionScan](SoraSwap/AuctionScan.lean) executes the lookup from the
archived first index. It tests each name before reading that row's epoch.
`exact_lookup` characterizes success for arbitrary tables. There must be a
first matching name at offset 0 through 63. Every earlier name must exist
and belong to this epoch. `existsIn` requires both an owner record and
a stored epoch for each earlier name, matching `order_epoch_value`.
A missing starting index, gap or foreign epoch
before the match rejects. Later entries have no effect. Only crossing
orders on the same side count toward capacity. Cancelled rows contribute
zero and settled rows keep their contribution.

`indexed` constructs the table from a reachable book using the current
occupant of each reused slot. `located` then derives successful lookup and
the exact accumulated capacity for an active order. `priced` also covers
the refund path, which bypasses this scan. `payment` and `history` show
that the computed payouts, proposed transfers including refusals, paid
IDs and final ledger agree with [AuctionEpoch](SoraSwap/AuctionEpoch.lean)
for any sequence of attempts. `from_book` specializes the result to the
constructed table.

The proof assumes faithful archived reads for occupied rows, stable
identities and asset scales, representable arithmetic and atomic host
execution. Slot data abstracts valid bids and asks. The theorem about
arbitrary tables covers name and epoch failure, leaving malformed amounts
and invalid side encodings outside the model. The
[source check](../scripts/check_auction_settlement.py) pins the loop
and guards. The [kernel examples](../tests/test_auction_journal.py)
include a reused offset, a foreign epoch, a missing row, the last allowed
offset and the first excluded offset.

## Closing and paying orders

* `writes`, `early` and `inactive` cover the manual and native calls. A write
  occurs exactly for an active epoch at or after the deadline. Before the
  deadline the manual call rejects and the native call leaves the trigger
  enabled. An inactive epoch rejects the manual call and the native call
  requests a disable. A successful native close also requests a disable.
* `cached` and `read_eq` show that retaining bid and ask totals on strict
  improvements and retesting the lower midpoint produces the same closed
  record as the grid selection rule. The midpoint can lose. With a bid of
  two quote ticks and an ask of four base ticks, equal asset scales and both
  orders crossing at each price, prices 0.3, 0.4 and 0.5 give volumes 4, 3
  and 4. The scanner keeps the first price.
* `optimal` derives the matched-volume bound used by settlement. Zero trade
  means every grid point has zero volume. Otherwise the chosen price
  maximizes matched volume and minimizes imbalance among ties.
* `endpoint` and `conserved` show that the two sides allocate equal aggregate
  base and quote. Including refunds, the amounts due equal the active orders'
  deposits in each asset. Cancelled slots contribute zero.
* `consume`, `reserves` and `covered` apply to any order of committed payments.
  The vault holds its initial extra balances plus the exact outstanding
  amounts. Each remaining order can be funded without spending those extras,
  even before deciding whether the host admits the next payment.
  `complete` shows that after as many successful payments as there were active
  orders, none remain active and both extras are intact. Failed calls can
  be omitted because the settlement model rolls back the ledger and slot.

## Interleaved requests and the payment journal

The access checker instantiates two theorems with the actual
`batch_amm.epoch_auction.settle_order` transfer root.

* [AuctionJournal](SoraSwap/AuctionJournal.lean) holds the epoch, prefix
  and positive order fixed. For any list of attempts, either every attempt
  fails with no payment or the first success contributes the entire
  journal of one or two transfers. An attempted payout followed by a
  refused refund contributes no committed row. A later request can succeed.
  Once the order has settled, even a new admission policy cannot pay it again.
* [AuctionEpoch](SoraSwap/AuctionEpoch.lean) uses the book reached by
  configuration, deposits and cancellations. After close, `run` selects
  orders by ID and reconstructs the current prefix from the IDs already
  paid. It keeps cancelled names in the archived lookup. A stale name
  cannot claim the new order occupying its former slot. The `position`
  proof identifies the exact live slot within the 64-entry scan and shows
  that paying it changes only its status.

For any interleaving of attempts, `journal` relates the execution to the
atomic ledger. The `Posted` relation keeps declined attempts and partitions
committed rows by successful request in order. `reconcile` proves the paid
IDs have no duplicates. Each newly paid ID has a request and a journal row.
Each row has a successful request from the owner, a receipt with the
calculated payout and refund, and the corresponding balance changes.
`protectedWallets` proves that settlement preserves supply, leaves other
assets unchanged and never reduces a non-vault balance. This last property
starts after deposits. The `auctionEpoch` theorem combines these results
with the reserve and completion bounds above.

[AuctionProgress](SoraSwap/AuctionProgress.lean) proves that the model
pays an active order when its owner makes a request with grants for
positive transfers in the pair from the vault to the owner. All other
requests can have arbitrary callers and admission policies. The proof
derives owner separation from the successful deposit. An absent asset
definition implies the vault still has its opening balance in that asset.
This invariant and the reserve lower bound establish registration and
sufficient funds whenever a positive transfer is due. The price and
affordability checks follow from close. The first transfer preserves
the second asset's balance and policy. If each active order has a
qualifying request, `complete` derives exactly one payment per active
order, no remaining live slots and restoration of both opening vault
balances.

The optional signature result assumes a complete signing history, accurate
request tags, address resolution and correct decoding of the signed order ID.
It recovers the same order ID from the [browser payload](PRIVACY.md#browser-gas-quotes-and-admission)
or identifies the possibility of key exposure, a hash collision or another
signing event. The host supplies the association between authenticated
accounts and ledger identities. The spent order status prevents a second
payout in this model. Signature freshness is a separate question.

## Boundary

The standalone close results require a legal grid and a complete ordered
slice with accurate counts, statuses and backing. The combined results
derive these facts for the modeled single epoch. They take the initial
next index, previous epoch ID and status, and all previously reserved
names as inputs. Earlier epochs must be inactive. The proof assumes
faithful storage reads and writes, including stable archived records and
agreement between the contract's absolute indices and the relative model.
The close history selects rows by position. The ID-based proof derives
those positions from the closing book for one epoch. Its application
requires faithful storage, caller authentication and epoch selection.

The distinct asset pair, scales and custody account stay fixed. Only the
modeled calls change balances during the history. The proof assumes
representable arithmetic, nonnegative time and indices, aligned deposits,
faithful host rounding and scale conversion, authenticated calls, accurate
pause and block-height inputs, successful trigger operations and atomic
ledger admission.

[Shared archive settlement](AUCTION_ARCHIVES.md) extends the single-epoch
proof to interleaved requests against several closed books. A new funded
archive may be added between payment batches. The model excludes settling
an older order while another epoch is accepting orders and cancellations.
Delivery of requests, availability of grants and compiled execution remain
separate obligations.

## Source correspondence and controls

[The book checker](../scripts/check_auction_book.py) checks storage
declarations, mutating functions, submission, cancellation and their Lean
definitions. [The book tests](../tests/test_auction_book.py) compare the
model with absolute indices and independent account balances. They also
check a Lean witness from opening through reuse to the final payment.
[The close checker](../scripts/check_auction_close.py) compares the reviewed
contract tokens, including the trigger, configuration, scan and persistence,
with fixed templates, reuses the settlement checker for archived reads and
payments, and checks the Lean definitions for drift. The correspondence
between these two representations is reviewed manually.
[The tests](../tests/test_auction_close.py) compare the executable model
against independent fraction arithmetic, check a concrete reverse payment
history in Lean and reject changes to both source and model.
[The journal tests](../tests/test_auction_journal.py) check a partial bid,
a full refund and a three-owner history from opening through native close
and ten interleaved settlement attempts. The latter checks five transfers,
three paid orders and restoration of the initial vault balances. Separate
proofs quantify over every request list containing the owner's retry and
every list containing the three qualifying requests in any order. These
proofs use the reviewed source projections. [Bytecode comparison](BYTECODE.md)
passed all 48 obligations for `settle_order` and 96 each for `close_epoch`
and `native_epoch_auction_close`, including the [private totals check](PRIVATE_CALLS.md).
