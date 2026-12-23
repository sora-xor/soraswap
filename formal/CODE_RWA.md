# RwaMarket from compiled calls to public results

> These proofs concern a retired image. It was compiled from [market.ko](baseline/market.ko), not from
> the [current contract](../contracts/rwa/market.ko). See [the retained sources](baseline/README.md).
> The current contract also takes the holder's minimum payout. Agreement with the current
> [Redemption](SoraSwap/Redemption.lean) model holds for requests with a zero minimum.

The proofs cover the twelve entrypoints of [RwaMarket](baseline/market.ko).
Six change state and six answer public queries. The three redemption
methods contain four transfer sites. Issuing a lot records outstanding
shares. It sends no mint or transfer to the ledger.

## What is bound to the image

[The source checker](../scripts/check_redemption.py) checks the guards,
permissions, transfers, map keys and public tuple order against the reviewed
contract shapes. It generates the one-market [Redemption](SoraSwap/Redemption.lean)
projection from the arithmetic and comparisons. The [image checker](../scripts/check_code_sources.py)
generates two Lean theorems over the compiled subject and access table.

* `rwaPrograms` requires a matching image and checks every match.
  [CodeRwaBlocks](SoraSwap/CodeRwaBlocks.lean) accounts for 2,408 words
  in six writers, five helpers and the abort handler.
  [CodeRwaABI](SoraSwap/CodeRwaABI.lean) and [CodeRwaImage](SoraSwap/CodeRwaImage.lean)
  require the callable encodings, entry addresses, roles, literals, 16 storage
  fields, keyed schemas and 16 error variants.
* `rwaViews` adds [CodeRwaViews](SoraSwap/CodeRwaViews.lean), including
  the six public roots with zero principal permissions, tuple signatures
  and widths, and 513 additional words. One helper is shared. Together
  the checked slices occupy words 1 through 2,921. Execution starts at
  the selected entrypoint. Word zero and external dispatch are outside
  this execution model.

[CodeRwaMachine](SoraSwap/CodeRwaMachine.lean), [CodeRwaServices](SoraSwap/CodeRwaServices.lean)
and [CodeRwaStep](SoraSwap/CodeRwaStep.lean) step through registers,
stack frames, memory, host operations, branches and private returns.
[CodeRwaTrace](SoraSwap/CodeRwaTrace.lean) compares 56 modeled paths with
the independent, ordered logs in [CodeRwaSpec](SoraSwap/CodeRwaSpec.lean).
These include incomplete configuration and missing-field failures.

[CodeRwaSelect](SoraSwap/CodeRwaSelect.lean) selects paths for complete
records. [CodeRwaGuards](SoraSwap/CodeRwaGuards.lean) evaluates each
reached comparison from its operands. [CodeRwaPresence](SoraSwap/CodeRwaPresence.lean)
checks lookups against the directory, including optional window and scale.
[CodeRwaDeterminism](SoraSwap/CodeRwaDeterminism.lean) proves pairwise
separation by the first distinguishing reply. [CodeRwaHost](SoraSwap/CodeRwaHost.lean)
proves that concrete replies choose a unique modeled path for each method.
[CodeRwaSigned](SoraSwap/CodeRwaSigned.lean) preserves the first failing
guard on signed NAV, status and window inputs. Negative inputs abort
without writes. Successful calls preserve their exact values.

## Ledger and history

| Call | Checked effect |
|---|---|
| `issue_lot` | Only a fresh market with positive price and reported shares can be created. The caller becomes controller. |
| `report_nav` | The controller can change the positive price, status from 1 through 3, and total shares down to the reserved amount. |
| `set_settlement_window` | A controller update accepts 1 through 1,000,000 slots. The default is 7,200. |
| `request_redemption` | An active market accepts a fresh global ID and positive available shares. The requester transfers those shares into custody. The ticket saves owner, shares, price, payout and deadline. |
| `settle_redemption` | Through the deadline, the recorded market controller pays the saved NAV amount to the owner. Custody sends the saved shares to the controller. The reported total and reservation both fall. |
| `cancel_redemption` | Only the recorded owner may cancel an open ticket. Custody returns the shares and releases the reservation. The reported total stays fixed. |

Using integers in units of 10⁻²⁸, let `q` be shares, `p` the original
NAV per share and `t` the NAV asset tick. A successful request saves
a positive multiple `a` of `t` satisfying
`a × 10²⁸ ≤ q × p < (a + t) × 10²⁸`. Absent scale means 28 decimals.
Prices and windows reported later cannot change the saved terms.

[CodeRwaDecode](SoraSwap/CodeRwaDecode.lean) reads the actual packets,
state writes and return cells. [CodeRwaPost](SoraSwap/CodeRwaPost.lean)
and [CodeRwaBatch](SoraSwap/CodeRwaBatch.lean) prove the proposed
state and ordered payments before admission. [CodeRwaCommit](SoraSwap/CodeRwaCommit.lean)
proves the ledger result, returned payout and rollback, including
denial of the second leg after a successful first step.
[CodeRwaScale](SoraSwap/CodeRwaScale.lean) connects the approved list
to checked ledger storage. From a safe opening ledger, checked execution
succeeds with a given result exactly when ordinary execution succeeds
with that result and every payment is tick-aligned. The request proves
alignment of its saved shares and payout using the market's NAV tick.

[CodeRwaDirectory](SoraSwap/CodeRwaDirectory.lean) keeps a global ticket
namespace and sums reservations per share asset across markets.
[CodeRwaShared](SoraSwap/CodeRwaShared.lean) routes terminal calls via
the stored market. [CodeRwaHistory](SoraSwap/CodeRwaHistory.lean) and
[CodeRwaFinality](SoraSwap/CodeRwaFinality.lean) prove immutable terms
and permanent closure through arbitrary later modeled calls. A closed
ID cannot be requested, settled or cancelled again in any market.

Aggregate coverage starts from a valid directory and backed ledger.
It assumes the requester differs from custody. The settlement payer
must differ from custody when NAV equals the share asset or when
that NAV asset backs reservations in any market. No unrelated spend
of the protected reserve is modeled. The terminal-ID and frozen-term
theorems do not need those account separation assumptions.

## User data and keys

[CodeRwaViewStep](SoraSwap/CodeRwaViewStep.lean) and [CodeRwaViewTrace](SoraSwap/CodeRwaViewTrace.lean)
prove the ordered lookup keys and return cells for all 44 combinations
of field presence. Every observed host event in these traces is a lookup.
For consistent directory rows, [CodeRwaRead](SoraSwap/CodeRwaRead.lean)
decodes the following complete public interface.

| Query | Result |
|---|---|
| `main` | 1 |
| `execution_account` | Custody account |
| `rwa_market_state` | Registration bit, current price, reported shares, status |
| `settlement_window_slots` | Effective window |
| `redemption_state` | Registration bit, shares, payout, status |
| `redemption_terms` | Original price, payout, deadline |

[CodeRwaDisclosure](SoraSwap/CodeRwaDisclosure.lean) proves both
directions. Equality of these public fields implies equality of all
typed answers, and the answers recover every public field. Changing
owners, controllers, ledger contents or bindings alone preserves the
answers. [CodeRwaPublishedTerms](SoraSwap/CodeRwaPublishedTerms.lean)
links the displayed terms to the original request and the actual
payment or refund under the model. [CodeRwaOutput](SoraSwap/CodeRwaOutput.lean)
extends the result to adaptive queries and covered output streams.

Writer observations are different. [CodeRwaFootprint](SoraSwap/CodeRwaFootprint.lean)
bounds storage access and host publications. [CodeRwaReceipt](SoraSwap/CodeRwaReceipt.lean)
and [CodeRwaPrivacy](SoraSwap/CodeRwaPrivacy.lean) separate symbolic
traces, concrete publications, proposals and the admission bit.
A duplicate request only needs the occupied bit of the existing row.
A comparison can publish accounts even when the call aborts. Ledger
payments can identify participants. The public query result alone
does not establish user anonymity.

[CodeRwaApproval](SoraSwap/CodeRwaApproval.lean) reproduces each posted
redemption row in an accepted, scanned one-market history. It binds
the approved request and earliest releasing browser profile to the
same operation sequence, including shared credentials.
[CodeRwaRelease](SoraSwap/CodeRwaRelease.lean) requires a successful
[complete scan](SoraSwap/PrivateCoverage.lean) across the actual rendering
and adjacent chunks. It covers active and declared idle signers and
supplied sensitive strings. With the stated signing-file and codec
hypotheses, the signer seed, covered text, exported key and DER checks
apply to the modeled byte streams. Both admission and scan refusal
can be observed separately.

## Limits and reproduction

Assume authenticated roles and caller identities, faithful subject and
name resolution, correctly decoded ABI and storage, successful host
services with the modeled semantics, stable NAV precision, consistent
records, representable arithmetic, and atomic admission of writes and
ledger operations. Public query noninterference concerns returned data.
The proofs do not cover timing, arbitrary side channels, cryptographic
hardness, device compromise, unknown private strings or unscanned
outputs. Off-chain ownership, valuation, controller liquidity and
deployment remain external. No release gate changes.

Run `make verify-lean-bytecode` to check the generated image theorems.
For focused tests from the repository root use
`python3 -B -m unittest discover -s tests -p 'test_code_rwa_*.py'`.
The [image](../tests/test_code_rwa_image.py) and
[view](../tests/test_code_rwa_views.py) suites include retained-artifact
comparisons when the local file exists. The other suites cover
[directory history](../tests/test_code_rwa_directory.py),
[commit](../tests/test_code_rwa_commit.py),
[guard replies](../tests/test_code_rwa_guards.py),
[signed inputs](../tests/test_code_rwa_signed.py) and
[publication](../tests/test_code_rwa_release.py).
[Source mutations](../tests/test_redemption.py) and
[statement mutations](../tests/test_asset_continuity.py) check that
reviewed behavior cannot drift silently.
